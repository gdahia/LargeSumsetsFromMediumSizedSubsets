# Large sumsets from medium-sized subsets

Lean 4 formalization of the main results of Béla Bollobás, Imre Leader and Marius Tiba,
[*Large sumsets from medium-sized subsets*](https://arxiv.org/abs/2206.09366): Theorems 1 and 2.

The proofs follow the paper. The one exception is the proof of Theorem 1, which uses a weaker form
of Theorem 5, as explained in the write-up [*Large sumsets from medium-sized subsets: Theorem 8
from a weaker form of Theorem 5*](simplified_proof.tex). The results that the paper quotes from the
same authors' [*Large sumsets from small subsets*](https://arxiv.org/abs/2204.07559) come from the
Lean formalization
[LargeSumsetsFromSmallSubsets](https://github.com/gdahia/LargeSumsetsFromSmallSubsets).

## Results

All sets are finite, $p$ is a prime, and $\mathbb{Z}\_p$ is `ZMod p`. Theorem numbers are those of
the paper. The $c$ that a theorem provides depends only on the parameters it names before it, not
on $p$, the group or the sets.

**Theorem 1**
(`LargeSumsetsFromMediumSizedSubsets.exists_subset_card_eq_card_add_card_sub_one_le_card_add`). Let
$\alpha, \beta > 0$. Then there is $c > 0$ such that the following holds. Let
$A, B \subseteq \mathbb{Z}\_p$ be nonempty with
$\alpha \left\lvert B\right\rvert \le \left\lvert A\right\rvert \le \alpha^{-1} \left\lvert B\right\rvert$
and $\left\lvert A\right\rvert + \left\lvert B\right\rvert \le (1 - \beta) p$, and let $c_1, c_2$ be
integers with $1 \le c_1 \le \left\lvert A\right\rvert$ and
$1 \le c_2 \le \left\lvert B\right\rvert$. If
$c_1 c_2 \ge c \max(\left\lvert A\right\rvert, \left\lvert B\right\rvert)$, then there are
$A' \subseteq A$ and $B' \subseteq B$ with $\left\lvert A'\right\rvert = c_1$,
$\left\lvert B'\right\rvert = c_2$ and

$$\left\lvert A' + B'\right\rvert \ge \left\lvert A\right\rvert + \left\lvert B\right\rvert - 1.$$

**Theorem 2**
(`LargeSumsetsFromMediumSizedSubsets.exists_forall_exists_subset_min_lt_expect_card_add`). Let
$\sigma, \varepsilon > 0$. Then there is $c$ such that the following holds. Let $A$ and $B$ be
nonempty subsets of an abelian group and let $c_1, c_2$ be integers with
$1 \le c_1 \le \left\lvert A\right\rvert$ and $1 \le c_2 \le \left\lvert B\right\rvert$. If
$c_1 c_2 > c \max(\left\lvert A\right\rvert, \left\lvert B\right\rvert)$, then there are nonempty
$A_0 \subseteq A$ and $B_0 \subseteq B$ with
$\left\lvert A_0\right\rvert > (1 - \varepsilon) \left\lvert A\right\rvert$,
$\left\lvert B_0\right\rvert > (1 - \varepsilon) \left\lvert B\right\rvert$ and

$$\mathbb{E} \left\lvert A' + B'\right\rvert >
\min\bigl((1 - \varepsilon) \left\lvert A_0 + B_0\right\rvert, \sigma \left\lvert A_0\right\rvert,
\sigma \left\lvert B_0\right\rvert\bigr),$$

where $A'$ and $B'$ are the sets of $c_1$ points of $A_0$ and $c_2$ points of $B_0$ chosen
independently and uniformly at random, with repetition.

[Solution.lean](LargeSumsetsFromMediumSizedSubsetsPalomar/Solution.lean) proves the statements of
[Challenge.lean](LargeSumsetsFromMediumSizedSubsetsPalomar/Challenge.lean), which use the library
names with a prime, by the library theorems.

## Files

| Files in `LargeSumsetsFromMediumSizedSubsets/` | Contents |
| --- | --- |
| `ArithmeticProgression/Basic.lean` | Arithmetic progressions in an additive monoid |
| `ArithmeticProgression/NearInterval.lean` | Arithmetic progressions of $\mathbb{Z}\_p$ close to an interval |
| `ArithmeticRemoval/TripartiteGraph.lean` | The tripartite graph of the equation $a + b = c$, after Král, Serra and Vena |
| `ArithmeticRemoval.lean` | The arithmetic removal lemma in a set of small doubling, from the triangle removal lemma of Mathlib |
| `Cleanup.lean` | Large subsets with a small sumset of a pair of sets almost all of whose sums are popular |
| `MediumSizedSubsets/Sampling.lean` | The expected size of $A' + B'$ as a sum over $A_0 + B_0$ of the probability that a sum is hit |
| `MediumSizedSubsets/Potential.lean` | The minimization of a capped sumset size with a deletion penalty |
| `MediumSizedSubsets/PopularSums.lean` | The popular sums of a minimizing pair |
| `AddCommGroup.lean` | Theorem 2 |
| `SubsetSampling.lean` | Uniformly random subsets compared with independent random points |
| `CauchyDavenportStability.lean` | Theorem 6: sets of $\mathbb{Z}\_p$ whose sampled sumsets are small |
| `IntervalSumsets/ResidueClasses.lean` | Residue classes of sets of integers |
| `IntervalSumsets/FewTranslates.lean` | The weaker form of Theorem 5, from Theorem 31 of *Large sumsets from small subsets* |
| `IntervalSumsets/Sampling.lean` | The probabilistic step of the proof of Theorem 8 |
| `IntervalSumsets.lean` | Theorem 8: small subsets of sets close to intervals |
| `CauchyDavenportBound/Stickout.lean` | Lemma 10 and Corollary 11: sums that stick out of a set |
| `CauchyDavenportBound/Dilation.lean` | Dilation of sets close to arithmetic progressions |
| `CauchyDavenportBound/IntervalCovering.lean` | Lemma 12, for one point |
| `CauchyDavenportBound/ConsecutiveIntervals.lean` | Consecutive intervals of $\mathbb{Z}\_p$ |
| `CauchyDavenportBound/IntervalEnds.lean` | Lemma 9 |
| `CauchyDavenportBound/EndParts.lean` | The end parts of the proof of Theorem 1 |
| `CauchyDavenportBound/MiddleParts.lean` | The middle parts of the proof of Theorem 1 |
| `CauchyDavenportBound/FarParts.lean` | The far parts of the proof of Theorem 1 |
| `CauchyDavenportBound/NearIntervals.lean` | Theorem 1 for sets close to intervals |
| `CauchyDavenportBound/Stability.lean` | The stability step of the proof of Theorem 1 |
| `ZMod.lean` | Theorem 1 |

[formalization.yaml](formalization.yaml) records the sources, the differences from them, the scope,
and the use of AI coding agents.

## Build

The Lean and Mathlib versions are pinned in `lean-toolchain`, `lakefile.toml` and
`lake-manifest.json`. The library requires
[LargeSumsetsFromSmallSubsets](https://github.com/gdahia/LargeSumsetsFromSmallSubsets) as a git
dependency, which `lake build` fetches.

```sh
lake exe cache get
lake build
```

The default build includes the library and the solution. `lake build Challenge` builds the
statements, with the expected `sorry` warnings.

## Verification

`Challenge.lean` imports only Mathlib and defines nothing. It writes the expected size of Theorem 2
as a `Finset.expect` over the pairs of maps `Fin c₁ → A₀` and `Fin c₂ → B₀`, and states Theorems 1
and 2 as `exists_subset_card_eq_card_add_card_sub_one_le_card_add'` and
`exists_forall_exists_subset_min_lt_expect_card_add'`, both with `sorry`. `comparator.json` names
these two theorems, no definition holes, `LargeSumsetsFromMediumSizedSubsetsPalomar.Challenge` and
`LargeSumsetsFromMediumSizedSubsetsPalomar.Solution` as the modules to compare, and `propext`,
`Classical.choice` and `Quot.sound` as the permitted axioms. The two modules sit in
`LargeSumsetsFromMediumSizedSubsetsPalomar/` rather than at the root, so that they do not clash
with the `Challenge` and `Solution` modules of other Palomar submissions.

CI also runs `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb` and
`scripts/verify-comparator.sh`. The last one needs Linux with `bwrap`.
