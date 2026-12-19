\begin{code}
{-# LANGUAGE GHC2024 #-}

module LazySolver where

import Data.Bifunctor (bimap)
import Data.Bool      (bool)
import Data.List      (uncons)
import Data.Maybe     (fromMaybe)

import Prelude hiding (id)

split :: forall a. a -> (a, a)
split x = (x, x)
\end{code}

On the design and implementation of the lazy solver
===================================================

The original solver was geared towards eager resolution of the entire module
tree, which is why we attempted resolution as soon as parsing was done. But the
purpose of resolving use declarations is not that of building up a module tree.

The usecase that ctest has for resolving use declarations is to allow smarter
comparison of an item's path with another item's path. Suppose some item Foo
lives under module foo, but is also imported into module bar.

  pub mod foo {
    pub struct Foo;
  }

  pub mod bar {
    pub use super::foo::*;

    pub const BAR: Foo = Foo;
  }

Within module bar, we have no item Foo. In other words, we need to check whether
some such item is brought into scope by some use declaration in module bar. One
way of going about that is to resolve the entire module tree.

In contrived cases such as the above, whole-crate resolution is feasible. No
cycles will be found, and the resolution process can be intuited total. On the
other hand, consider a case such as the following.

  pub mod foo {
    pub use super::*;

    pub struct Foo;
  }

  pub mod bar {
    pub use super::foo::*;

    pub const BAR: foo::foo::foo::Foo = Foo;
  }

The path for the type of item BAR is accepted by rustc because module foo
imports itself cyclically from the use declaration that imports all items of the
parent module. This is but one of a number of problems resolution is faced with.

But ctest specifically needs to to compare the paths of two items, and ensure
that if one of those paths is not equal but refers to the same item imported in
another module, the comparison is as if the paths referred to the same item.

More concretely, this applies when setting up a skip for items through the
TestGenerator type that ctest provides to configure test generation. Consider
the below example skip, following from the above example.

  let mut t = TestGenerator::new();
  t.skip_struct(|s| s.path() == "bar::Foo");

Currently, there is no Struct::path method upstream, but this is included in the
PR. The test generator set up here would apply to the entire crate, so its skips
would be used to filter out items from all modules.

If the user intends on skipping item foo::Foo but refers to it under the path
that it uses in module bar, then the skip is rendered useless lest we resolve
use declarations. The user-provided path does not refer to any parsed item.

(Yes, it could be that users intend on skipping an item in only one module and
not in another module where it is also imported. Test-wise, this usecase makes
no sense. The way an item is tested across modules remains exactly the same.)

Let us first briefly explain the way we generate tests for multiple modules.
After parsing, the module tree is immutable and keeps only the items that were
declared in a given module. Tests are thus only generated for "syntactic" items.

For each parsed module, both a C and a Rust test file are generated. Use
declarations are not taken into account until skips are set up through a
TestGenerator object.

When a skip is set up, we delegate the decision of filtering to whether the
predicate itself yields truth or falsehood. The solver is used to aid in using
item paths that differ from those used for the item in its declaration.

Let us first write out a minimal set of equivalent types in Haskell for the ones
that already exist on the Rust side of things.

\begin{code}
data PathKind where
  NameKind      :: PathKind
  RenameKind    :: PathKind
  GlobKind      :: PathKind
  InductiveKind :: PathKind
  deriving (Show)

type Ident = String

data Path (k :: PathKind) where
  Name      :: Ident -> Path NameKind
  Rename    :: Ident -> Ident -> Path RenameKind
  Glob      :: Path GlobKind
  Inductive :: Ident -> Path k -> Path k
deriving instance Show (Path k)
deriving instance Eq (Path k)

type NameEliminator a        = Ident -> a
type RenameEliminator a      = Ident -> Ident -> a
type GlobEliminator a        = a
type InductiveEliminator k a = Ident -> Path k -> a

path
  :: forall k a. NameEliminator a
  -> RenameEliminator a
  -> GlobEliminator a
  -> InductiveEliminator k a
  -> Path k
  -> a
path f _ _ _ (Name n)        = f n
path _ f _ _ (Rename s d)    = f s d
path _ _ f _ Glob            = f
path _ _ _ f (Inductive h t) = f h t

unconsPath :: forall k. Path k -> Maybe (Ident, Path k)
unconsPath p
  = path (const Nothing) (const . const Nothing) Nothing ((pure .) . (,)) p

data Use where
  UseName      :: Path NameKind -> Use
  UseRename    :: Path RenameKind -> Use
  UseGlob      :: Path GlobKind -> Use
  UseInductive :: Path InductiveKind -> Use
  deriving (Show)

data Items where
  Items :: {items :: [PolyItem], uses  :: [Use]} -> Items
  deriving (Show)
\end{code}

We use the same type for both "regular" paths and those of use declarations. The
former reduce to the latter through the name variant. This we express through an
indexed type family encoded as the Path GADT.

The types for items we will specify now. The goal of the lazy solver is to
compute the set of items that exist under some module. Among these items, we can
state most of them could be viewed as containing some table of information.

For most items, this table includes their paths, their unique ordinal
identifiers and some other anciliary data specific to an item's kind, like the
fields of a labeled product or the type of a constant.

For the purposes of the lazy solver, such information is mostly irrelevant. The
solver does not concern itself with any other details but the path and the
unique identifier of the item under consideration.

Notably, module items also contain a rose tree of their own that holds the child
items, which includes both modules and non-modules. To this extent, we may take
care of differentiating between non-module and module items.

\begin{code}
type ID = Integer

data PolyItem where
  NonModuleItem :: NonModule -> PolyItem
  ModuleItem    :: Module -> PolyItem
  deriving (Show, Eq)

data NonModule where
  NonModule :: {itemID :: ID, itemPath :: Path NameKind} -> NonModule
  deriving (Show)

instance Eq NonModule where
  a == b = itemID a == itemID b

data Module where
  Module :: { moduleID    :: ID
            , modulePath  :: Path NameKind
            , moduleItems :: Items
            } -> Module
  deriving (Show)

instance Eq Module where
  a == b = moduleID a == moduleID b
\end{code}

That should do it for the initial set of types. Next up we should consider the
entry point to the resolution logic. Recall we need access to the entire module
tree when performing resolution. We shall not bother making this ergonomic.

Instead, a pair of a type and function, CompPath and comparePath, shall be
considered for this purpose. Type CompPath will contain both an item's unique
ordinal identifier and its path, as well as a copy of the entire module tree.

(TODO: possibly avoid including the entire module tree in each CompPath term by
having the search function be partially applied with the module tree. This may
come in especially handy in the Rust implementation.)

\begin{code}
data CompPath where
  CompPath :: {id :: ID, compPath :: Path NameKind, tree :: Items} -> CompPath
  deriving (Show)
\end{code}

Function comparePath will have the CompPath type and a string on its domain, and
a Bool on its codomain. The equivalent of this will be implemented as a
PartialEq<impl AsRef<str>> trait definition on the Rust side of things.

\begin{code}
comparePath :: CompPath -> String -> Maybe Bool
\end{code}

On entry, the path with which the item is being compared requires first being
parsed into a path proper. ctest currently doesn't provide a public type for
item paths, and specifying such type is outside the scope of the solver.

We shall thus consider a Rust path parser that will provide the necessary
functionality for building up a path off of a raw token stream. This is already
provided by the syn dependency on the Rust side of things.

A function, parsePath, will perform such parsing. It will accept non-empty
strings that could be interpreted as being paths consisting of at least 1
segment. An implementation is provided in Appendix A.

\begin{code}
parsePath :: String -> Maybe (Path NameKind)
\end{code}

If parsing the input token stream fails, the resolution process should
terminate. We express this by lifting the codomain of function comparePath
through the Maybe monad. Error handling is left to the Rust implementation.

If parsing the input token stream succeeds, we shall define a two-step strategy
to building an answer to the boolean equality query. The first step will consist
of comparing the path in the CompPath term with the parsed path.

If the paths match, then the result will be immediately reported back as the
return value of the comparePath function and the second step will be skipped. If
the paths do not match, the second step of the procedure shall be considered.

The second step will consist of a resolution process, where a search for the
parsed path will be performed on the module tree. The search strategy expects
two inputs: The module where to start on, and the path to munch through.

The search may succeed or fail. Success is reported as a non-empty collection of
items. Failure carries with it no anciliary information. Following we outline
the steps of the search strategy. The steps are given in absolute form.

1. Start the search at the input module.

2. If there remains some segment of the input path, extract the head segment.

   If the input path contains no remaining segment, halt and yield the module in
   which the search is currently found at.

3. The kind of the extracted segment could match any one of the following:

   a. A name. Corresponds with some lone identifier or keyword. Keywords in this
      context include: crate, super and self.

   b. A rename. Corresponds with a product of identifiers. The identifier in the
      left projection corresponds with the identifier of the item in the module
      the search is currently found at.

      The identifier in the right projection is the name with which it is
      imported into the module where the search that spawned this search is
      currently found at.

      Both identifiers refer to the same item.

   c. A glob pattern. Corresponds with the entire set of items within the module
      the search is currently found at. This includes both non-module and module
      items.

   Proceed as follows for each of the above cases.

   1a. If the name corresponds with the crate keyword, move the search into the
       crate root. Repeat from step (2). Discard the latest extracted head
       segment of the input path.

       If the name corresponds with the super keyword, move the search into the
       parent module of the module the search is currently found at. If there is
       no such module, halt and report failure.

       If the name corresponds with the self keyword, repeat from step (2).
       Discard the latest extracted head segment of the input path.

       If the name corresponds with an identifier, proceed to the next step.

   2a. Perform a lookup of the extracted head segment in step (2) against the
       identifier of the immediate descendants of the module in which the search
       is currently found at.

       Immediate descendants are defined as the depth 0 non-module items of the
       tree rooted at the module the search is currently found at.

   3a. The result of the lookup may be any one of:

       a. A non-module item.

       b. A module item.

       c. A product of a non-module and a module item. This situation may happen
          when items fall into different kinds of namespaces, as described in
          the Rust reference [^1].

          An example are functions and modules. The former live entirely in the
          value namespace, while the latter live in the type namespace. This is
          not the case with, say structures and modules.

       d. None of the above.

       Proceed as follows for each of the above cases.

       1a. Halt. If there remains some segment in the input path other than the
           latest extracted segment in step (2), report failure.

           If there are no segments left in the input path after the latest
           extracted segment in step (2), yield the non-module item.

       1b. Move the search into the found module item. Repeat from step (2).
           Discard the latest extracted head segment of the input path.

       1c. If there remains some segment in the input path after the segment
           extracted in step (2), proceed as in step (3.3a.1b) with the found
           module item.

           If there are no remaining segments in the input after having
           extracted the segment in step (2), yield a two-element list
           consisting of both the found module and non-module items.

       1d. If there remains some use declaration in the list of use declarations
           of the module the search is currently found at, extract the use
           declaration. Proceed to the next step.

           If there are no use declarations left in the list of use declarations
           of the module the search is currently found at, halt. Report failure.

       2d. Repeat from step (1). Use as input module the module the search is
           currently found at. Use as input path the extracted use declaration's
           path.

       3d. If the result of the search started at step (3.3a.2d) succeeds in
           finding some items, proceed to the next step.

           Otherwise, repeat from step (3.3a.1d) with the tail end of the use
           declarations. Discard the use declaration that was used for the
           search in step (3.3a.2d).

       4d. If the resulting collection from step (3.3a.2d) contains some item
           whose identifier matches that of the extracted segment of the input
           path, proceed to the next step.

           If the resulting collection from step (3.3a.2d) does not contain any
           item whose identifier matches that of the extracted segment of the
           input path, proceed as follows.

           Repeat from step (3.3a.1d) with the tail end of the list of use
           declarations. Discard the use declaration that was used for the
           search in step (3.3a.2d).

       5d. If the matched item is a module item, proceed as in step (3.3a.1b).
           Otherwise, proceed as in step (3.3a.1a).

   1b. Perform a lookup into the module the search is currently found at of the
       identifier in the left projection of the rename product.

   2b. If the lookup succeeds in finding some item, rename the item's path to
       reflect the identifier in the right projection of the rename product.

       If the lookup fails in finding some item, proceed as in step (3.3a.1d).
       Follow the steps outlined there up to and including step (3.3a.3d).

   3b. If the identifier of some item among the collection of found items
       matches that of the left projection of the rename product, proceed as
       follows.

       Rename this item to use the identifier in the right projection of the
       rename product. Yield the renamed item.

       If no item among the found items matches the identifier in the left
       projection of the rename product, proceed as follows.

       Repeat from step (3.3a.1d) with the tail end of the list of use
       declarations. Discard the latest extracted use declaration used for the
       search in step (3.3a.2d).

   1c. Halt. Yield all items of the module the search is currently found at.
       This includes both non-module and module items.

The search would start at the crate root and be provided the path parsed off of
the raw token stream received as the second argument of function comparePath. If
the search fails, function comparePath would yield boolean false.

If the search succeeds, the returned collection of items would be considered in
turn. The result of the search could have yield either a single item or both a
module and a non-module item. The IDs of all items must be considered in turn.

The IDs of each of those items would be compared with the ID within the CompPath
term. If any one of those comparisons held, the comparison in whole would also
hold. Otherwise, the comparison would report the paths do not match.

\begin{code}
type SearchRoot = Module

search :: forall k. Path k -> SearchRoot -> Maybe [PolyItem]
search p t = undefined

comparePath lhs s = parsePath s >>= go lhs
  where
    go :: CompPath -> Path NameKind -> Maybe Bool
    go c p = bool (pure (doSearch c p)) (pure True) (compPath c == p)
      where
        doSearch :: CompPath -> Path NameKind -> Bool
        doSearch c p = compareIDs (id c) (search p (crateModule (tree c)))
          where
            crateModule :: Items -> Module
            crateModule i = Module { moduleID    = 10^6
                                   , modulePath  = cratePath
                                   , moduleItems = i
                                   }
              where
                cratePath :: Path NameKind
                cratePath = fromMaybe undefined (parsePath "crate")

            compareIDs :: ID -> Maybe [PolyItem] -> Bool
            compareIDs lhs l = maybe False (compareMatches lhs . mapIDs) l
              where
                compareMatches :: ID -> [ID] -> Bool
                compareMatches lhs rhs = any (lhs ==) rhs

                mapIDs :: [PolyItem] -> [ID]
                mapIDs l = fmap polyID l
                  where
                    polyID :: PolyItem -> ID
                    polyID (NonModuleItem i) = itemID i
                    polyID (ModuleItem i)    = moduleID i
\end{code}

References
==========

[^1]: https://doc.rust-lang.org/nightly/reference/names/namespaces.html

Appendix A
==========

TODO: provide a definition for the Rust path parser.

\begin{code}
parsePath = undefined
\end{code}
