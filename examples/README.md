# Downstream examples

Each file in [Examples](Examples/) starts with one public subject import
and proves a small result using the library. They form a separate Lake
package. They are never imported by the four libraries. The
[subject guide](../docs/subjects.md) lists them by task.

Try [Points](Examples/Points.lean) for the difference between a morphism
and its action on coordinates. [Tori](Examples/Tori.lean) compares two
ways of working with maximal tori. [Semisimplicity](Examples/Semisimplicity.lean)
uses only ordinary representations. [Absolute](Examples/Absolute.lean)
and [Relative](Examples/Relative.lean) show how to move between complete
reducibility tests.

## Run in a checkout

From the library root with the pinned toolchain, run

```bash
lake exe cache get AlgGroups ReductiveReps CompleteReducibility Papers
cd examples
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
python3 ../scripts/check_versions.py
lake build Examples.Points
lake build
lake env lean Audit.lean
```

The first build is enough for the points example alone. The second
checks all topics with warnings as errors for the examples. The audit
checks the declarations in the example modules. The library has a
[separate audit](../docs/upgrading.md#verification).

The example package uses a path dependency on its parent and shares
the parent's pinned Mathlib package directory. Its toolchain file must
match the parent's. The update skips a second Mathlib cache download
because the first command already fetched it. In a separate project use
the [installation instructions](../docs/getting-started.md) and copy
a single example file. Change its namespace if needed.

## Keep the examples useful

Choose a question that can be stated without reference to a paper.
Keep the import specific and show the conversion or intermediate result
that a reader would otherwise have to guess. A new subject gets a matching
module here, imported in [Examples.lean](Examples.lean).
