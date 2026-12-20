# Snowflakes of finite-dimensional normed spaces

This Lean 4 project addresses Question 48 in Assaf Naor, [An average John theorem, p. 39](https://arxiv.org/pdf/1905.01280v2#page=39). For every real `0 < w < 1` and `2 < p`, the admissible exponents form the closed interval `[w / 2, 1]`. The infimum is attained.

## Reproduce the proof

Use the files in this directory as a standalone project. The pinned toolchain is Lean 4.33.1. The pinned Mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. The Lake manifest pins the transitive dependencies. From a clean copy, with elan, Git and access to the dependencies, run the following commands.

```sh
sha256sum -c SHA256SUMS
lean --version
lake exe cache get
lake build Snowflake
lake env lean Audit.lean
```

The cache command obtains Mathlib artifacts and can be omitted if you build the dependencies from source. Keep the supplied manifest. The first command uses the GNU checksum utility. The audit prints the definitions, statements and axiom dependencies. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Statements and quantifiers

[Basic.lean](Snowflake/Basic.lean) defines the target as real `MeasureTheory.Lp` at exponent `ENNReal.ofReal p` for Lebesgue measure on the real line restricted to `Set.Icc 0 1`. In the stated range this exponent is finite and strictly greater than two. The norm is taken in the space of almost-everywhere equivalence classes.

`Snowflake.HasBound.{u} w p β A` quantifies over all finite-dimensional real normed spaces in universe `u` of positive real dimension `Module.finrank ℝ X`. For each space it supplies one map on all points. Its inequalities hold for every pair. The source norm is raised to `w`, the real dimension to `β`, and the lower Lipschitz bound has coefficient one. In `Admissible` the single positive real constant `A` is chosen before the space. The definition of `b` uses the real infimum.

[Snowflake.lean](Snowflake.lean) is the theorem entry point.

* `Snowflake.all_exponents` characterizes the full quantified assertion for an arbitrary source universe. The lower bound uses the universe-lifting argument in [Endpoint.lean](Snowflake/Endpoint.lean).
* `Snowflake.admissible_iff` gives the same interval for the definition of admissibility in universe zero.
* `Snowflake.question48` proves both `IsLeast` and `b w p = w / 2`.

## Proof map

[Upper.lean](Snowflake/Upper.lean) combines the Euclidean comparison from [John.lean](Snowflake/John.lean), the two-sided sign moment bounds from [Rad.lean](Snowflake/Rad.lean), the dyadic trigonometric map from [Curve.lean](Snowflake/Curve.lean), and disjoint intervals in [Bridge.lean](Snowflake/Bridge.lean). [UpperCore.lean](Snowflake/UpperCore.lean) handles the common normalization. The countable coordinates are intermediate. The resulting map takes values in the specified real Lebesgue space.

[Lower.lean](Snowflake/Lower.lean) uses a finite-difference argument. [LowerCompress.lean](Snowflake/LowerCompress.lean) and [LowerDirs.lean](Snowflake/LowerDirs.lean) compress an even moment of the signs. [LowerPullback.lean](Snowflake/LowerPullback.lean) applies the universal bound to the image of the evaluation map with its inherited supremum norm. The rank of that image is positive and at most the number of input coordinates. This suffices because the candidate exponent is positive.

[LowerSmooth.lean](Snowflake/LowerSmooth.lean) and [LowerKernel.lean](Snowflake/LowerKernel.lean) implement the conditional sign law and the estimates on its expansion. [LowerScalar.lean](Snowflake/LowerScalar.lean) and [LowerTransfer.lean](Snowflake/LowerTransfer.lean) transfer a scalar estimate to arbitrary vectors of the specified real Lp space. [LowerTel.lean](Snowflake/LowerTel.lean) compares the long segments using bounded translated differences. [LowerPowers.lean](Snowflake/LowerPowers.lean) chooses a sufficiently large moment order for each proposed subcritical exponent.

The formal target is the complete exponent characterization and endpoint attainment. Intermediate moment constants can differ from the paper. In particular the formal lower bound uses a fixed moment order for each proposed exponent, so the paper's sharper dimension-dependent logarithmic estimate is outside this theorem.
