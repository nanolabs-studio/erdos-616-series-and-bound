# Eleven exact values and a general upper bound for Erdős 616

**Diego Roldan** · Nanø Labs Research

[Problem 616](https://www.erdosproblems.com/616) · [Review of both results](https://erdosproblemaday.com/submission/uk2ps5)

The AI-assisted review by Erdős Problem a Day covers both results below. It is separate from academic peer review. This public copy preserves the mathematics and Lean code submitted on 22 December 2026. The introduction, a header comment and the checksum list have been updated.

Let T(r) be the least number of vertices sufficient to meet every edge of any finite r-uniform hypergraph with the following property. Every nonempty subfamily whose union has at most 3r−3 vertices has a common vertex. The upper bounds below also hold for arbitrary families of finite edges. The general optimum remains open.

The two claims have separate entry points and can be assessed independently. The [problem statement](https://www.erdosproblems.com/616) uses the induced hypergraph on each small vertex set. Its nonempty edges have a common vertex exactly when they can be hit by a single vertex. Taking that vertex set to be the union of a subfamily gives the formulation above. An empty induced hypergraph needs no vertex.

## A. A progression of upper bounds and eleven exact values

For integers t ≥ 7 we obtain **T(5t+1) ≤ t**. The known lower construction gives equality for 7 ≤ t ≤ 19. Rank 36 is covered in Hu's work and rank 41 was checked in [h9pby5](https://erdosproblemaday.com/submission/h9pby5). Here are the next eleven exact values.

| r | 46 | 51 | 56 | 61 | 66 | 71 | 76 | 81 | 86 | 91 | 96 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| T(r) | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 |

Start with [CheckSeries.lean](CheckSeries.lean). It checks the upper bound and equality, then substitutes all eleven ranks. See `Nano.Pivots.erdos_616_from_36` in [PivotUpper36.lean](PivotUpper36.lean) and `Nano.Pivots.erdos_616_exact_36_96` in [PivotFullSeries.lean](PivotFullSeries.lean). The file [PivotFrom36.lean](PivotFrom36.lean) gives the direct formulation `transversal_from_36`.

**Upper bound.** The proof passes to a critical finite counterexample and uses a stationary walk on configurations. A point of a fixed set that is absent from a state must occur in at least four of the t+1 successor slots. The resulting frequency and second-moment estimates are in [PivotMomentFour.lean](PivotMomentFour.lean) and [PivotOrbitFour.lean](PivotOrbitFour.lean). With n=t+1 the final constraints on an integer m are

    (4t²−18t−16)m ≤ n(5t²−23t−12)
    (t+19)n ≤ 20m.

At t=7 this would put an integer between 52/5 and 32/3. For t≥8 elimination forces 2(t−1)(2t²−19t+32) ≤ 0. See [PivotMomentFourEnd.lean](PivotMomentFourEnd.lean).

**Lower bound.** [Erdős Problem a Day's report](https://erdosproblemaday.com/report/616) already gives the core with private extensions. For s≥1 the published condition r≥5s+1+⌊(s−1)/3⌋ is equivalent to 16s≤3r. With s=t−1 and r=5t+1 it holds through t=19. See [PivotFullNumbered.lean](PivotFullNumbered.lean) for the matching lower bound. We claim no new lower construction and no exact formula for t≥20.

## B. A quantitative change to the general bound

For every integer r ≥ 3 we obtain **T(r) ≤ ⌈40000(r+2)/200001⌉**. This changes the coefficient from the expression ⌈80000(r+2)/400001⌉ in [q4gbsa](https://erdosproblemaday.com/submission/q4gbsa). The difference after rounding can be small. For r=800002 the earlier expression gives 160001 and the new one gives 160000. Neither expression is asserted to be optimal. In the class r=5t+2 the new expression is at most t for t≥160000.

[PivotRecentred.lean](PivotRecentred.lean) imports only Mathlib. See `Nano.Recentred.erdos_616_linear` and `Nano.Recentred.linear_cover`. [CheckBound.lean](CheckBound.lean) checks both interfaces, the comparison for all r, the rounded example and the thresholds.

The proof follows Davis and collaborators. In the obstruction argument let z=r+2−5t. We choose an auxiliary row S of 2t points from the incidences in a collection of witnesses. We compare the auxiliary rows, paying for the distance to the original rows once on each side. In `rc_core`, `rc_pool` and `rc_distance` the distance allowance is 552z per side. The resulting comparison uses (419+2·552)z=1523z. This makes the obstruction impossible at t≥40000z. The direct bound follows by rounding.

## Reproduction

The source uses Lean 4.37.1 and Mathlib commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, pinned in the manifest. With elan and Git installed, run the following from the repository root. The cache step is only needed to obtain the pinned Mathlib dependencies.

```sh
lake exe cache get
lake build PivotFullSeries
lake env lean CheckSeries.lean
lake build PivotRecentred
lake env lean CheckBound.lean
```

Either pair of build and check commands works independently after setup. For limited memory use `LEAN_NUM_THREADS=1`. The optional checksum command on macOS is `shasum -a 256 -c SHA256SUMS`. No binary proof artifacts or external certificates are required.

## Sources and disclosure

- [Erdős, Hajnal and Tuza, *Local constraints ensuring small representing sets* (1991)](https://doi.org/10.1016/0097-3165(91)90074-Q).
- The geometric and pivot arguments build on [Stone's rank 26 notes](https://github.com/blakestone-x/math/blob/c55d7dc701827bb354f943cb1dbac4375e5cbfb1/Erdos-616-rank-26/geometry.md) and [Hu's rank 36 work](https://github.com/Kepler16f/AI4Math-Exploration/blob/586ac79fe5cbe2a26711331d64dd3935dd4c25bf/combinatorics/erdos-616-rank-36/paper/Resolution36.md).
- [Davis and collaborators](https://itsdavis.com/solved-conjectures/results/erdos-616-local-transversals/linear-errors/) developed the exchange and row comparison framework. See also [López, Theorem 1](https://github.com/Javilop/erdos-616-local-transversals/blob/23933372551c85b8544211e502f123d793c7d247/paper.tex#L48-L59) and [our earlier bound](https://github.com/nanolabs-studio/erdos-616-local-transversal-bound/tree/92ed990c39a74a3a2ef24c6049e71c55ce1d1d7b).
- The finite statements use four definitions adapted from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/5f895c05f41b1e370046994efbea9156eccb9252/FormalConjecturesForMathlib/Combinatorics/Hypergraph). The files retain the notices, qualification changes and [Apache 2.0 license](Apache-2.0.txt).

Diego Roldan initiated and directed this project. OpenAI Codex (GPT-6) developed the arguments, wrote the formalizations and this note, and ran the local checks. Diego has not independently verified the mathematics. We make no priority claim.
