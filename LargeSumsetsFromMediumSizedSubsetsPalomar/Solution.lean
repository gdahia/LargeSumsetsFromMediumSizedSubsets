/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Tactic.TypeStar -- shake: keep
public import LargeSumsetsFromMediumSizedSubsets.MediumSizedSubsets.Constant
public import LargeSumsetsFromMediumSizedSubsets.ZMod
import LargeSumsetsFromMediumSizedSubsets.AddCommGroup

/-!
# Large sumsets from medium-sized subsets

The statements of `Challenge.lean`, which are the results of the library with the same names
without the prime.
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace LargeSumsetsFromMediumSizedSubsets

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Theorem 1** of Bollobás, Leader and Tiba. Let `α, β > 0`, let `A, B ⊆ ZMod p` be nonempty with
`α * #B ≤ #A ≤ α⁻¹ * #B` and `#A + #B ≤ (1 - β) * p`, and let `1 ≤ c₁ ≤ #A` and `1 ≤ c₂ ≤ #B`
satisfy `c₁ * c₂ ≥ c α β * max #A #B`. There are `A' ⊆ A` and `B' ⊆ B` with `c₁` and `c₂` elements
and `#(A' + B') ≥ #A + #B - 1`. -/
theorem exists_subset_card_eq_card_add_card_sub_one_le_card_add' {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAB : α * #B ≤ #A) (hBA : #A ≤ α⁻¹ * #B) (hABp : #A + #B ≤ (1 - β) * p)
    {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₁A : c₁ ≤ #A) (hc₂ : 1 ≤ c₂) (hc₂B : c₂ ≤ #B)
    (hc : CauchyDavenportBound.c α β * max (#A : ℝ) #B ≤ c₁ * c₂) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, #A' = c₁ ∧ #B' = c₂ ∧ #A + #B - 1 ≤ #(A' + B') :=
  exists_subset_card_eq_card_add_card_sub_one_le_card_add hα hβ hp hA hB hAB hBA hABp hc₁ hc₁A hc₂
    hc₂B hc

/-- **Theorem 2** of Bollobás, Leader and Tiba. Let `A` and `B` be finite nonempty subsets of an
abelian group, let `ε > 0`, and let `1 ≤ c₁ ≤ #A` and `1 ≤ c₂ ≤ #B` satisfy
`c₁ * c₂ ≥ c K ε * max #A #B`. There are nonempty `A₀ ⊆ A` and `B₀ ⊆ B` with `#A₀ ≥ (1 - ε) * #A`
and `#B₀ ≥ (1 - ε) * #B` such that, for `c₁` points of `A₀` and `c₂` points of `B₀` chosen
independently and uniformly at random, the sets `A'` and `B'` of chosen points satisfy
`𝔼 #(A' + B') ≥ min ((1 - ε) * #(A₀ + B₀)) (min (K * #A₀) (K * #B₀))`. -/
theorem exists_subset_min_le_expect_card_add' (K : ℝ) {ε : ℝ} (hε : 0 < ε) {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) {c₁ c₂ : ℕ} (hc₁ : 1 ≤ c₁) (hc₁A : c₁ ≤ #A) (hc₂ : 1 ≤ c₂)
    (hc₂B : c₂ ≤ #B) (hc : MediumSizedSubsets.c K ε * max (#A : ℝ) #B ≤ c₁ * c₂) :
    ∃ A₀ ⊆ A, ∃ B₀ ⊆ B, A₀.Nonempty ∧ B₀.Nonempty ∧ (1 - ε) * #A ≤ #A₀ ∧ (1 - ε) * #B ≤ #B₀ ∧
      min (min ((1 - ε) * #(A₀ + B₀)) (K * #A₀)) (K * #B₀) ≤
        𝔼 ab : (Fin c₁ → A₀) × (Fin c₂ → B₀),
          (#(univ.image (fun i ↦ (ab.1 i : G)) + univ.image (fun i ↦ (ab.2 i : G))) : ℝ) :=
  exists_subset_min_le_expect_card_add K hε hA hB hc₁ hc₁A hc₂ hc₂B hc

end LargeSumsetsFromMediumSizedSubsets
