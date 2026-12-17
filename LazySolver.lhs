\begin{code}
{-# LANGUAGE GHC2024 #-}

module LazySolver where
\end{code}

On the design and implementation of the lazy solver
===================================================

The original solver was geared towards eager resolution of the entire module
tree, which is why we attempted resolution as soon as parsing was done. But the
purpose of resolving use declarations is not that of building up a module tree.

The only use that ctest has for resolving use declarations is to allow smarter
comparison of an item's path with another item's path. Suppose some item Foo
lives under module foo, but is also imported into module bar.

  pub mod foo {
    pub struct Foo;
  }

  pub mod bar {
    use super::foo::*;

    const BAR: Foo = Foo;
  }

Within module bar, we have no item Foo. In other words, we need to check whether
some such item is brought into scope by some use declaration in module bar. One
way of going about that is to resolve the entire module tree.

In contrived cases such as the above, whole-crate resolution is feasible. No
cycles will be found, and the resolution process can be intuited total. On the
other hand, consider a case such as the following.

  pub mod foo {
    use super::*;

    pub struct Foo;
  }

  pub mod bar {
    use super::foo::*;

    const BAR: foo::foo::foo::Foo = Foo;
  }

The path for the type of item BAR is accepted by rustc because module foo
imports itself cyclically from the use declaration that imports all items of the
parent module. This is but one of a number of problems resolution is faced with.

Allow us to narrow this down to the minimal usecase that ctest has. Our goal is
to compare the paths of two items, and ensure that if one of those paths is not
equal but refers to the same item imported in another module, it passes muster.

More concretely, this applies when setting up a skip for items through the
TestGenerator type that ctest provides to configure test generation. Consider
the following example skip, following from the above example.

  let mut t = TestGenerator::new();
  t.skip_struct(|s| s.path() == "bar::Foo");

Currently, there is no Struct::path method upstream, but this is included in the
PR. The test generator set up here would apply to the entire crate, so its skips
would be used to filter out items from all modules.

If the user intends on skipping item foo::Foo but refers to it under the path
that it uses in module bar, then the skip is rendered useless lest we resolve
use declarations. The user-provided path does not refer to any parsed item.

The idea for the lazy solver is best illustrated by giving an overview of the
filtering process, and of how we have chosen to proceed when handling multiple
modules. We shall start by explaining the latter.

The strategy follows that a module will have its own set of tests generated on
standalone C and Rust files. There is only one TestGenerator instance, though,
and that is used to set up skips for all items across modules.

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
  Inductive :: Ident -> Path NameKind -> Path InductiveKind
deriving instance Show (Path k)
deriving instance Eq (Path k)

data Use where Use :: forall k. {usePath :: Path k} -> Use
deriving instance Show Use

instance Eq Use where
  Use {usePath = Name _}        == Use {usePath = Name _}        = True
  Use {usePath = Rename _ _}    == Use {usePath = Rename _ _}    = True
  Use {usePath = Glob}          == Use {usePath = Glob}          = True
  Use {usePath = Inductive _ _} == Use {usePath = Inductive _ _} = True
  _                             == _                             = False

data Items where
  Items :: { nonModules :: [NonModule]
           , modules :: [Module]
           , uses :: [Use]
           } -> Items
  deriving (Show, Eq)
\end{code}

We exploit data at the kind level in Haskell to use the same type for both
"regular" paths and paths used in use declarations. The type proper forms an
indexed type family, and the former usecase provides the index of names.

Notably, the Use type also uses some more type-foo to allow the list of use
declarations to be "dynamic". This is achieved by using an existentially
quantified index for the Path type that the Use type is a wrapper for.

Lastly, the above definitions also provide an Eq instance for the Use type that
makes no effort to differentiate between wholly different use declarations
beyond the existentially quantified kind of the Path type they contain.

The types for items we will specify now. The goal of the lazy solver is to
compute the set of items that exist under some module. Among these items, we can
state most items could be viewed as containing some table of information.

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

data NonModule where
  NonModule :: {itemId :: ID, itemPath :: Path NameKind} -> NonModule
  deriving (Show, Eq)

data Module where
  Module :: { moduleId :: ID
            , modulePath :: Path NameKind
            , moduleItems :: Items
            } -> Module
  deriving (Show, Eq)
\end{code}

That should do it for the initial set of types. Next up we should consider the
entry point to the resolution logic. Recall we need access to the entire module
tree when performing resolution. We shall not bother making this ergonomic.

Instead, a pair of a type and function, CompPath and comparePath, shall be
considered for this purpose. Type CompPath will contain both an item's unique
ordinal identifier and its path, as well as a copy of the entire module tree.

\begin{code}
data CompPath where
  CompPath :: {id :: ID, path :: Path NameKind, tree :: Items} -> CompPath
  deriving (Show, Eq)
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

In Haskell, we shall specify a function, parsePath, that will currently be
stubbed out as our main focus is not to specify a path parser. A reference
implementation is provided in Appendix A.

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
items. Failure carries with it no information beyond the indication itself.
Following we outline the steps of the search strategy.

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
       crate root. Repeat from step (2) with the tail end of the input path that
       remained after the latest head extracted in step (2).

       If the name corresponds with the super keyword, move the search into the
       parent module of the module the search is currently found at. If there is
       no such module, halt and report failure.

       If the name corresponds with the self keyword, repeat from step (2).
       Discard the latest head segment of the input path extracted in step (2).

       If the name corresponds with an identifier, proceed to the next step.

   2a. Perform a lookup of the extracted head segment against the identifier of
       the immediate descendants of the current module in which the search is
       found at.

       Immediate descendants are defined as the children of the module the
       search is currently found at. This does not include any items from the
       trees rooted at any one child module of such module.

   3a. The result of the lookup may be any one of:

       a. A non-module item.

       b. A module item.

       c. A product of a non-module and a module item. This can happen when
          items fall into different kinds of namespaces, as described in the
          Rust reference [^1].

          An example are functions and modules. The former live entirely in the
          value namespace, while the latter live in the type namespace. This is
          not the case with, say structures and modules.

       d. None of the above.

       Proceed as follows for each of the above cases.

       1a. Halt. If there remains some segment in the input path other than the
           latest extracted segment in step (2), report failure.

           If there are no segments left in the input path after the latest
           extracted segment in step (2), yield the non-module item.

       1b. Move the search into the found module item. Repeat from step (2) with
           the tail end of the input path after discarding the extracted head
           segment.

       1c. If there remains some segment in the input path, proceed as in step
           (3.3a.1b) with the found module item. Otherwise, proceed as in step
           (3.3a.1a) with the found non-module item.

       1d. If there remains some use declaration in the list of use declarations
           of the module the search is currently found at, extract the use
           declaration.

           If there are no use declarations left in the list of use declarations
           of the module the search is currently found at, halt. Report failure.

       2d. Repeat from step (1). Use as input module the module the search is
           currently found at. Use as input path the extracted use declaration's
           path.

       3d. If the result of the search started at step (3.3a.2d) succeeds in
           finding some items, proceed to the next step. Otherwise, repeat from
           step (3.3a.1d).

       4d. If the resulting collection from step (3.3a.2d) contains some item
           whose identifier matches that of the extracted segment of the input
           path, proceed to the next step.

           If the resulting collection from step (3.3a.2d) does not contain any
           item whose identifier matches that of the extracted segment of the
           input path, repeat from step (3.3a.1d).

       5d. If the matched item is a module item, proceed as in step (3.3a.1b).
           Otherwise, proceed as in step (3.3a.1a).

   1b. Perform a lookup into the module the search is currently found at of the
       identifier in the left projection of the rename product.

   2b. If the lookup succeeds in finding some item, rename the item's path to
       reflect the identifier in the right projection of the rename product.

       If the lookup fails in finding some item, proceed as in step (3.3a.1d).
       Follow the steps outlined there up to and including step (3.3a.3d).

   3b. If the identifier of some item among the collection of found items
       matches that of the left projection of the rename product, rename this
       item to use the identifier in the right projection of the rename product.

       Yield the renamed item.

       If no item among the found items matches the identifier in the left
       projection of the rename product, repeat from step (3.3a.1d).

   1c. Halt. Yield all items of the module the search is currently found at.
       This includes both non-module and module items.

The search would start at the crate root and be provided the path parsed off of
the raw token stream received as the second argument of function comparePath. It
would yield falsehood if the search fails.

If the search succeds, the returned collection of items would be considered in
turn. The only currently conceivable results of the search include a singleton
collection containing the item whose path matches that of the input tokens.

The ID of that item would be compared with the ID within the CompPath term, and
the result of that comparison would be transitively returned by the comparePath
function.

At present, this scheme does not conceive of setting up skips for module items.
This should be possible by modifying step (3.3a.1c) to yield the product of a
module and a non-module item if no other segments remain in the input path.

That duplicate result would have to, in turn, be accounted for in prior
recursive invocations of the search strategy. Nevertheless, the idea is feasible
and it can be implemented as a follow-up PR once initial work is done.

Let us now discuss the Haskell implementation backing the whole of the above
scheme. Firstly, function comparePath parses the input tokens, for which we
already have function parsePath.

Once the path is known to have been successfully parsed, it is fed into the
search algorithm, alongside the crate root as initial module. This we may
express through monadic bind, exploiting the fact the search yields a monad.

The coproduct in the search algorithm's codomain will also be the Maybe monad.
This coproduct fits the bill for the search algorithm's requirements and avoids
introducing monad transformers. The search function may be specified as follows.

\begin{code}
type SearchRoot = Path NameKind

type TargetItem = forall k. Path k

search :: TargetItem -> SearchRoot -> Maybe [NonModule]
\end{code}

With the result of the search, the comparePath function should proceed to bind
on the resulting collection to both fetch its first element and to compute the
equality predicate against the ID within the CompPath term.

This we ought do in one go through a functorial map because we need to produce a
lifted Bool term rather than to make any one of the fallible operations
considered above become a point of failure for the function.

Recall the only point of failure for function comparePath is when parsing the
input token stream into a path. Failure in finding an item in the crate root
qualifies as yielding the False value constructor.

\begin{code}
comparePath p s = undefined
\end{code}

References
==========

[^1]: https://doc.rust-lang.org/nightly/reference/names/namespaces.html

Appendix A
==========

TODO: provide a definition for the Rust path parser.
