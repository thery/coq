# Printing Subterm Paths: design

This branch lets Rocq's printer say, for each printed piece of a term,
which subterm of the term it comes from. An interface (VsRocq, rocq-lsp,
rocq-web) can then tell which subterm the user selected in the goal
window, without re-reading the printed text.

## What the user gets

A new flag, off by default:

```
Set Printing Subterm Paths.
```

When it is on, each printed subterm is a box of the `Pp.t` document with a
tag `path:…`. The text itself does not change. In the terminal the tags
are shown as `<p>…</p>`:

```
a, b : <>nat</>
<><2><2.1>a</2.1> + <2.2>b</2.2></2> = <3><3.1>b</3.1> + <3.2>a</3.2></3></>
```

A path is the list of child indices from the root of the term (the
conclusion, or the type of one hypothesis) down to the subterm. The
children are those of the kernel term: application `f a1 … an` has `f` at
0 and `ai` at `i`; `forall x : T, B` and `fun x : T => B` have the name at
0, `T` at 1, `B` at 2; `let` has name, type, value, body at 0–3; `match`
has the scrutinee at 0, the return clause at 1, the branches from 2; a
cast `(t : T)` has `T` at 0 and `t` at 1. Above, `a + b = b + a` is
`@eq nat (a + b) (b + a)`: `a + b` is at 2, and its `a` at 2.1. The head
`eq` (0) and the implicit `nat` (1) are not printed, so they have no box.

These are the paths of the term as Rocq-Elpi sees it, so an Elpi tactic
can use them directly.

## How the printer was changed

Printing a term has three stages. The path is carried through all three:

| stage | from → to | what was done |
|---|---|---|
| detyping (`pretyping/detyping.ml`) | `EConstr.t` → `glob_constr` | compute the path of each node and store it in the node |
| externalisation (`interp/constrextern.ml`) | `glob_constr` → `constr_expr` | keep the path when notations, implicit arguments and coercions change the tree |
| Ppconstr (`printing/ppconstr.ml`) | `constr_expr` → `Pp.t` | put a tag with the path on the box of each node |

**Why the path is computed in detyping.** It is the last stage where the
tree is still the kernel term. After externalisation, a notation has
replaced an application by its own node, and implicit arguments and
coercions are gone, so the path of a notation's argument cannot be
recovered from `constr_expr`.

**Detyping.** When asked (`?paths:true`), detyping carries the path of
the node being built (`flg_path` in its flags) and gives each recursive
call the index of the child. The path is stored when the node is made
(`delay`, the one place where every `glob_constr` node is built).

**Externalisation.** `extern` is wrapped by `keep_path`: a `constr_expr`
node made from a glob node gets that node's path, if it has none. This
covers notations, numbers and coercions with no case-by-case code. A few
places take the path from another node: the head of an application
(`@f`), scope delimiters, and bound names (child 0 of their binder, via
`child_path`/`ancestor_path`).

**Ppconstr.** `tag_constr_expr`, a hook that already existed and did
nothing, now tags every node that has a path. Bound names, patterns and
`@f` heads are tagged the same way.

**Relative tags.** Tags with full paths grow with the depth: for a list
of 1000 numbers they take 2 MB. So the entry points of Ppconstr pass the
finished document to `relative_subterm_paths`, which replaces each full
path by the descent from the enclosing tagged box: `path:` is a root,
`path:2.1` means "the enclosing box's path, then 2, then 1". For the same
list, the tags take 12 KB. Equal descents share one string.

To read the tags, an interface keeps a stack of paths: at an opening tag
`path:` it pushes the root; at `path:s` it pushes the top of the stack
followed by `s`; at a closing tag it pops. The path of a character is the
top of the stack. This works because the path of a tagged box always
extends the path of the box around it (checked by the unit test on every
box of every case).

**Terminal.** `vernac/topfmt.ml` prints the tags (decoded to full paths)
only when the flag is on. IDEs receive the `Pp.t` with the relative tags.

## API changes (OCaml)

All are additions; nothing is removed or renamed.

- `lib/cAst.mli`:
  - `CAst.t` has a new field `path : CAst.SubtermPath.t option`. It is
    `None` unless paths are asked for.
  - New abstract type `CAst.SubtermPath.t`, with `root`, `child`,
    `ancestor`, `to_list`. A path shares its memory with its parent's, so
    `child` is constant time.
  - New optional argument `?path` of `CAst.make`; new functions
    `CAst.with_path`, `CAst.child_path`, `CAst.ancestor_path`.
- `lib/dAst.mli`: optional argument `?path` of `DAst.make` and
  `DAst.delay`.
- `pretyping/detyping.mli`: optional argument `?paths:bool` of
  `Detyping.detype`.
- `pretyping/printingFlags.mli`: the flag `print_subterm_paths`.

`CAst.t` is a private record built by `CAst.make`, so code that builds
nodes with `CAst.make` and matches them with `{ v; loc }` is unchanged.
The only code that must change is code that re-declares the type with an
equation (`type 'a t = 'a CAst.t = private { v; loc }`), as rocq-lsp's
serlib and SerAPI do: it must add the field (one line per file).

## Why nothing changes when the flag is off

No path is asked for, so every `path` field is `None`, `keep_path` and
the helpers do nothing, no tag is added, and the terminal prints nothing
new. The whole output test-suite passes unchanged.

## Tests

- `test-suite/output/SubtermPaths.v`: printed paths of many kinds of terms
  (applications, binders, `let`, `match`, notations, coercions, implicit
  arguments).
- `test-suite/output/SubtermPathsDeep.v`: a 300-element list, to check
  that the tags stay small at any depth.
- `test-suite/unit-tests/printing/subterm_paths_test.ml`: for every tagged
  box, the subterm at its path is the one printed in the box, and its path
  extends the path of the enclosing box.

## Alternatives that were rejected

- **Fake source locations** (a `Loc.t` with a marker file name): no type
  change, but a location means a place in a file and could leak into
  error messages.
- **A field in `Loc.t`**: a public record that rocq-lsp builds, so not
  additive, and the same mix of meanings.
- **A new annotation node in `glob_constr`/`constr_expr`**: breaks every
  exhaustive match on these types (rocq-elpi has some).
- **A side table from nodes to paths**: OCaml values have no stable
  identity, and externalisation rebuilds nodes.
- **Computing paths in Ppconstr**: notations and hidden arguments have
  already changed the tree there.
