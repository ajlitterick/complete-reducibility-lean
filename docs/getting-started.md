# Start a project

You need [Elan](https://lean-lang.org/install/), Git and
access to the public dependencies. No other algebraic group project is
required. This revision uses Lean and Mathlib **v4.37.1**. The optional
helper scripts use Python 3.9 or later. Allow several
GiB for the Lean installation and Mathlib cache even for a small import.

## New project

If you have a Git checkout of the library, you can generate all three
files below from the repository root with one command.

```bash
python3 scripts/start_project.py ../groupStudy
```

Use a new directory. The script reads the committed guide and pins the
dependency to the current commit. It writes no files in the checkout.
Change into `../groupStudy` and skip to [building](#build-the-example).
For a local commit that is unavailable on GitHub, use `--local`. This
points Lake at the local Git repository. It still tests committed files.
Use a full Git checkout for `--local`. A shallow copy works with `--path`
or with the default mode for a published commit.

To start with a worked example, add `--topic` and the last part of a
[subject import](subjects.md). For example, the following starts with
`ReductiveReps.Weights`.

```bash
python3 scripts/start_project.py --topic Weights ../weightStudy
```

The chosen example becomes `First.lean`. The build commands are the same
for all topics. Each project is independent, so you can change this file
or replace it with your own work.

For a source archive or to try edits in the working tree, use `--path`.
This writes an absolute local path to the library. It also works with
`--topic`. Use a published commit when you need to share the project.

### Write the files by hand

Make an empty directory. Put the following single line in `lean-toolchain`.

```text
leanprover/lean4:v4.37.1
```

Save this as `lakefile.toml`. Replace the placeholder with the **full
commit ID of the revision containing this guide**. If you are reading
the current default branch, `gh api repos/ajlitterick/complete-reducibility-lean/commits/master --jq .sha`
prints its current ID. For an older version use the commit shown with the file.

```toml
name = "groupStudy"
defaultTargets = ["First"]

[leanOptions]
autoImplicit = false

[[require]]
name = "completeReducibility"
git = "https://github.com/ajlitterick/complete-reducibility-lean"
rev = "<40-character commit ID>"

[[lean_lib]]
name = "First"
```

The Lake dependency is called `completeReducibility`. In Lean the module
names start with a capital letter. Mathlib comes with the dependency.

Save the following file as `First.lean`. The example starts with an
algebra-valued point and tests membership in the subgroup cut out by I.
The final line lets you inspect the statement used in the proof.

```lean
import AlgGroups.Points

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

universe u
variable {R A T : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  [CommRing T] [Algebra R T]

example (I : Ideal A) [I.IsHopfIdeal R] (x : WithConv (A →ₐ[R] T))
    (hx : KillsIdeal R A I x) :
    affinePointsEquiv x ∈ (ClosedSubgroupScheme.ofHopfIdeal R A I).pointsSubgroup (Spec[R] T) :=
  (affinePointsEquiv_mem_pointsSubgroup_iff I x).mpr hx

#check affinePointsEquiv_mem_pointsSubgroup_iff
```

### Build the example

Run the following in a POSIX shell from the directory containing the
three files. This fetches the Mathlib files needed for the chosen imports.

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get First
lake build First
lake env lean First.lean
```

The update creates `lake-manifest.json`. Commit it with `lean-toolchain`
and `lakefile.toml` so colleagues can use the same versions. The environment
variable skips Mathlib's automatic full download during the update. The next
command reads the imports in `First.lean`. The first build then compiles
the project modules imported by `First`. Subsequent edits to `First.lean`
reuse those files.

**When adding imports**, rerun `lake exe cache get First` before the next
build. For more than one file you can name several modules in the same
command, for example `lake exe cache get AlgGroups.Tori ReductiveReps.Weights`.
Use module names without `.lean`. For a full Mathlib cache or a shell without
the environment variable syntax above, use `lake update` and
`lake exe cache get` as the first two commands.

For a local checkout, replace the `git` and `rev` lines by
`path = "../complete-reducibility-lean"`, adjusted to the actual path.
The [example project](../examples/lakefile.toml) uses this arrangement.
In your own project leave Lake's default packages directory in place.

## In an existing project

Add just the `[[require]]` block. Check the project's Lean version and
any existing Mathlib requirement against this [toolchain](../lean-toolchain)
and [manifest](../lake-manifest.json). The Mathlib revision here is
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Work on a branch if
you need to align versions. Update the dependency with
`lake update completeReducibility`, inspect the manifest changes and run
`lake exe cache get` before building. A build on a different Mathlib
commit requires its own verification. See [upgrades](upgrading.md).

After the update, you can compare the project’s pins to the installed
library before starting a long build. For a Git dependency with the
default packages directory, run this in your project.

```bash
python3 .lake/packages/completeReducibility/scripts/check_versions.py
```

For a path dependency use the script from the library directory and
keep your working directory at the downstream root. This compares
`lean-toolchain` and all the library’s dependency revisions in the two
manifests. Extra dependencies are fine. A difference means you are
outside the tested combination. The check does not inspect local
source edits, toolchain overrides or the revision of the library itself.

## Finding the next result

1. Choose a row in the [subject guide](subjects.md). Choose the kind
   of subgroup first when working with complete reducibility.
2. If you know part of a name, use the [source lookup](declarations.md#find-an-import-without-building)
   before compiling. Try `#check` on a theorem or
   `#check @name` with its actual name to see implicit arguments. Use
   Go to Definition to inspect the hypotheses and proof.
3. Use the [conversion guide](conventions.md) when a term has the wrong
   type. Search the [declaration browser](declarations.md) by words from
   a goal, or use the [module list](modules.md) and search the sources.
4. Keep the import small while experimenting. You can build a dependency
   module explicitly, for example `lake build ReductiveReps.Rational`.
   In a checkout, bare `lake build` requests **all four libraries**.

## Common problems

| Symptom | What to check |
|---|---|
| Unknown package or module | Run from the downstream project root. Check `completeReducibility` in the manifest, the revision, spelling and capitalisation. The topic imports postdate the original paper releases. |
| Missing object file when running `lake env lean` | Build the module or the downstream target first. `lake env` sets paths. It does not build prerequisites. |
| Lake starts rebuilding Mathlib | Compare the toolchain and the resolved Mathlib commit, then run `lake exe cache get First` again after changing its imports, or fetch the full cache. Use a cache matching the commit. |
| A product or inverse of scheme points fails to elaborate | Open the scopes `MonoidalCategory` and `MonObj` and check the domain of the point. For algebra maps use `WithConv` and `AlgGroups.Points`. |
| `unexpected token μ` for a weight | The `MonObj` scope uses `μ` for multiplication. For [weights](../examples/Examples/Weights.lean) open just `AlgebraicGeometry.GroupScheme`, or choose another binder such as `χ`. |
| Lean cannot find a Hopf ideal or domain instance | In a proof use `have := hT.isHopfIdeal` and `have := hT.isDomain` for a maximal torus. A type in the theorem statement needs the relevant instance **before** the proof starts. |
| A reductivity hypothesis fails to supply a class | Use `have := hG.isLinearAlgebraicGroup` locally. Connectedness is a separate condition. |
| The language server runs out of memory | Start with a single topic, or use the defining module from the [source lookup](declarations.md#find-an-import-without-building). Close unrelated files and restart the file in the editor. The four roots can be expensive even after building. |
| The editor disagrees with the terminal | Open the folder containing the project’s Lake file. Check `lake env lean --version` there and restart the Lean server after an update. |
