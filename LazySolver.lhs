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

If the user wants to skip item foo::Foo but refers to it under the path that it
uses in module bar, then the skip is rendered useless lest we resolve use
declarations. The user-provided path does not refer to any parsed item.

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
comparePath :: CompPath -> String -> Bool
\end{code}

On entry, the path with which the item is being compared requires first begin
parsed into a path proper. ctest currently doesn't provide a public type for
item paths, and specifying such type is outside the scope of the solver.

We shall thus consider a Rust path parser that will provide the necessary
functionality for building up a path off of a raw token stream. This is already
provided by the syn dependency on the Rust side of things.

In Haskell, we shall specify a function, parsePath, that will currently be
stubbed out as our main focus is not to specify a path parser. A suitable
definition is provided in Appendix A.

\begin{code}
parsePath :: String -> Maybe (Path NameKind)
\end{code}

If parsing the input token stream fails, the resolution process should
terminate. We shall leave to the Rust implementation whether this should be
followed up with any further error reporting (e.g. panicking).

If parsing the input token stream succeeds, we shall define a two-step strategy
to building an answer to the boolean equality query. The first step will consist
of comparing the path in the CompPath term with the parsed path.

If the paths match, then the result will be immediately reported back as the
return value of the compPath function and the second step will be skipped. If
the paths do not match, the second step of the procedure shall be considered.

The second step will consist of a resolution process, where a search for the
parsed path will be performed on the module tree. Following we provide a
high-level overview the steps that the search is expected to perform.

1. Start the search at the crate root.

2. If there remains some segment of the parsed path, extract the head segment.

   If the parsed path contains no segment, halt and yield the current module in
   which the search is currently found at.

3. Perform a lookup of the extracted head segment against the identifier of the
   immediate descendants of the current module in which the search is found at.

4. The result of the lookup may be one of:

   a. A non-module item.
   b. A module item.
   c. Both a module item and a non-module item.
   d. None of the above.

   For each of these cases, proceed as follows.

   1a. Halt. Yield the non-module item.

   1b. Move the current module the search is currently found at into the found
       module item. Discard the current head segment of the parsed path. Repeat
       from step (2).

   1c. If there remains some segment in the parsed path other than the latest
       one extracted in step (2), proceed as in step (4.1b) with the found
       module item.

       If no segments remain in the parsed path after having extracting the
       latest segment in step (2), proceed as in step (4.1a) with the found
       non-module item.

   1d. Start a new search at the current module the current search is found at.

       From here on out, steps (4.3d) and above are in the context of the newly
       started search. Step (4.2d) is still in the context of the search started
       in step (1).

   2d. If there remains some use declaration in the list of use declarations of
       the module the search is currently found at, extract the use declaration.

       If there are no use declarations left in the list of use declarations of
       the module the search is currently found at, halt. Report the paths do
       not refer to the same item.

   3d. Extract the first segment of the extracted use declaration. Check the
       kind of the extracted segment. This may be any one of the following:

       a. A keyword, including: crate, super or self.
       b. An item identifier.

       Proceed as follows for each of the above cases.

       1a. If the keyword matches the crate keyword, move the search into the
           crate root.

           TODO: point out the differences between a search that uses a
           "regular" path and one that uses the path in a use declaration.

Appendix A
==========

TODO: provide a definition for the Rust path parser.
