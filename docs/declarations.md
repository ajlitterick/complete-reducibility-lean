# Search the declarations

## Find an import without building

Run the [source lookup](../scripts/find_import.py) with Python 3.9 or
later in a checkout. It needs no extra packages. Try

```bash
python3 scripts/find_import.py IsRational
python3 scripts/find_import.py --within CompleteReducibility.Relative unipotent conjugator
```

Each match shows the source line, the defining import and the smallest
[subject import](subjects.md) that supplies it, if any. The counts are
project modules, including the import itself. The first search finds the
matrix coefficient definition in `AlgGroups.Foundations.Rational.Basic`
and suggests `ReductiveReps.Rational` for more theory.

The script looks for words in names as written at the declaration.
Try the short name without the namespace. Matching ignores case and
word order. It uses the source layout of this project and can miss
generated names and unusual syntax. From a downstream project with the
default Git installation, use
`python3 .lake/packages/completeReducibility/scripts/find_import.py IsRational`.
Source locations are relative to the library directory, normally
`.lake/packages/completeReducibility/` in this setup.

For a mathematical overview see the [subject guide](subjects.md),
[main results](main-results.md) or [module index](modules.md).
The compiled browser also searches signatures and documentation.

## Build the browser

After [building the four libraries](upgrading.md#verification), run from
the repository root

```bash
lake env lean -j1 -DElab.async=false scripts/DeclarationIndex.lean
python3 scripts/build_docs.py
```

The first command runs the indexing pass serially to limit the number
of threads needed when importing all four libraries.

Open `.lake/api/index.html` in a browser with JavaScript enabled.
No server or package download is needed to search. Keep the directory
together if you copy it. For a local HTTP preview you can also use
`python3 -m http.server 8000 --bind 127.0.0.1 --directory .lake/api`.

Search for `IsRational`, `centraliser maximal` or `ConjugacyTest`.
The search matches all the words, ignoring case. Select a subject or
library to restrict the results to names accessible after that import.
Use **Declaration kind** to find definitions before reading theorems,
or to look up an instance. To share a search, send the library commit ID
and the fragment starting with `#`. Append the fragment to `index.html`
in a copy of the site for that revision. A result
shows the defining module, its project import count, the Lean signature
and any docstring. Click the name for a direct search or **Source** to
read the actual code. Generated declarations can lack a line number.
Their source link opens the module.

Expand **Available through** to see subject imports that include a result,
in order of project module count. A **Topic example** illustrates the subject
and may use different results. Selecting a subject in the filter also gives
a direct link to its example. Open it and choose **Download as First.lean**
to try it in a [starter project](getting-started.md). **Browse modules**
lists each subject and all four libraries. Open a file to follow its direct
project imports or see which other files import it.

The index uses Lean's compiled environment. It omits private and
implementation-detail names and chooses the defining module resolved by
Lean for a shared name. When filtering by import, the browser shows
an origin within that import. Other project origins are also listed.
If a generated name also occurs in a dependency and Lean chooses the
external origin, the browser lists its local occurrences without attaching
the external source location or docstring.

The pretty-printer can abbreviate terms or use
notations that require a scope. Check a type in your own context with
`#check` or `#check @name`. Docstrings support inline code and bold text. Imported
Mathlib declarations are outside the index.

## Maintenance and hosting

Rebuild after source or dependency changes. The JSON lines and site stay
under `.lake`. After a change of revision, move an old `.lake/api`
directory aside if the generator reports stale files. The [manual workflow](../.github/workflows/docs.yml)
builds and audits the library, then packages the site as a downloadable
artifact. It has read-only repository permissions and no deployment step.

The site uses relative links. It can be hosted as static files under a
revision-specific path if a maintainer chooses to publish it. Keep the
source and licence with the site. For a fully cross-linked site including
dependencies, [doc-gen4](https://github.com/leanprover/doc-gen4/tree/v4.37.1)
is an alternative. Its normal documentation target also traverses
dependency libraries. Generating only an isolated module can leave links
to dependency pages unresolved. This project keeps documentation tooling
out of the mathematical package's Lake dependencies.
