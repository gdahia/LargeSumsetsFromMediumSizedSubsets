/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import LargeSumsetsFromMediumSizedSubsets.MediumSizedSubsets.Constant
import LargeSumsetsFromMediumSizedSubsets.CauchyDavenportBound.Stability
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Positivity.Basic

/-!
# Large sumsets from medium-sized subsets of `ZMod p`

Theorem 1 of Bollobás, Leader and Tiba, *Large sumsets from medium-sized subsets*: let `α, β > 0`
and `c = CauchyDavenportBound.c α β`. If `A, B ⊆ ZMod p` are nonempty with
`α * #B ≤ #A ≤ α⁻¹ * #B` and
`#A + #B ≤ (1 - β) * p`, then for all `1 ≤ c₁ ≤ #A` and `1 ≤ c₂ ≤ #B` with
`c * max #A #B ≤ c₁ * c₂` there are `A' ⊆ A` and `B' ⊆ B` with `c₁` and `c₂` elements and
`#A + #B - 1 ≤ #(A' + B')`.

The proof is that of the paper, in the stages of the directory `CauchyDavenportBound`. If no small
subsets reach `#A + #B - 1`, Theorem 6 places `A` and `B` near arithmetic progressions with the same
common difference, and after a dilation near intervals. Lemma 9 cuts `ZMod p` into the middle
intervals `I₂` and `J₂`, the end intervals `I₁, I₃, J₁, J₃` and the rest. The middle parts are
handled by Theorem 8, the end parts by Theorems 4 and 6, and the far parts by Lemma 12 and
Corollary 11. The resulting sumsets lie in disjoint regions and add up to `#A + #B - 1`.

## Main definitions

* `CauchyDavenportBound.c α β`: the explicit constant of Theorem 1.

## Main statements

* `exists_subset_card_eq_card_add_card_sub_one_le_card_add`: Theorem 1 of the paper.
-/

public section

open Finset
open scoped Pointwise

namespace LargeSumsetsFromMediumSizedSubsets

/-- The constant of Theorem 1 of Bollobás, Leader and Tiba: the square of the constant of Theorem 2
for `K = 4 / α` and `ε = α * β / 10 ^ 15`. The numerals are natural numbers, so that the definition
contains no proofs. -/
@[expose] noncomputable def CauchyDavenportBound.c (α β : ℝ) : ℕ :=
  MediumSizedSubsets.c ((4 : ℕ) / α) (α * β / (10 : ℕ) ^ 15) ^ 2

/-- **Theorem 1** of Bollobás, Leader and Tiba. Let `α, β > 0`, let `A, B ⊆ ZMod p` be nonempty with
`α * #B ≤ #A ≤ α⁻¹ * #B` and `#A + #B ≤ (1 - β) * p`, and let `1 ≤ c₁ ≤ #A` and `1 ≤ c₂ ≤ #B`
satisfy `c₁ * c₂ ≥ c α β * max #A #B`. There are `A' ⊆ A` and `B' ⊆ B` with `c₁` and `c₂` elements
and `#(A' + B') ≥ #A + #B - 1`. -/
theorem exists_subset_card_eq_card_add_card_sub_one_le_card_add {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) {p : ℕ} (hp : p.Prime) {A B : Finset (ZMod p)} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAB : α * #B ≤ #A) (hBA : #A ≤ α⁻¹ * #B) (hABp : #A + #B ≤ (1 - β) * p)
    {c₁ c₂ : ℕ} (_hc₁ : 1 ≤ c₁) (hc₁A : c₁ ≤ #A) (_hc₂ : 1 ≤ c₂) (hc₂B : c₂ ≤ #B)
    (hc : CauchyDavenportBound.c α β * max (#A : ℝ) #B ≤ c₁ * c₂) :
    ∃ A' ⊆ A, ∃ B' ⊆ B, #A' = c₁ ∧ #B' = c₂ ∧ #A + #B - 1 ≤ #(A' + B') := by
  have hA' : (0 : ℝ) < #A := Nat.cast_pos.2 hA.card_pos
  have hα₁ : α ≤ 1 := by
    by_contra! h
    have hBA' := (le_inv_mul_iff₀ hα).1 hBA
    nlinarith [mul_le_mul_of_nonneg_left hAB hα.le,
      mul_lt_mul_of_pos_right (one_lt_mul_of_lt_of_le h h.le) (Nat.cast_pos.2 hB.card_pos)]
  have hβ₁ : β ≤ 1 := by
    by_contra! h
    nlinarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) #B]
  have hβ' : 0 < min β (1 / 1024) := lt_min hβ (by norm_num)
  have hββ' : β / 1024 ≤ min β (1 / 1024) := le_min (by linarith) (by linarith)
  have hM : MediumSizedSubsets.c (4 / α) (α * min β (1 / 1024) / 10 ^ 11) ≤
      MediumSizedSubsets.c (4 / α) (α * β / 10 ^ 15) := by
    refine MediumSizedSubsets.c_le_c le_rfl (by positivity) ?_
    grw [← hββ']
    rw [(by ring : α * (β / 1024) / 10 ^ 11 = α * β / (1024 * 10 ^ 11))]
    gcongr
    norm_num
  refine exists_subset_card_eq_of_card_le hc₁A hc₂B
    (exists_subset_card_le_card_add_card_sub_one_le_card_add hα hα₁ hβ' (min_le_right _ _) p hp A B
      hA hB hAB hBA (by grw [min_le_left β (1 / 1024), hABp]) c₁ c₂ hc₁A hc₂B
      (hc.trans' (mul_le_mul_of_nonneg_right ?_ (by positivity))))
  rw [CauchyDavenportBound.c]
  push_cast
  gcongr

end LargeSumsetsFromMediumSizedSubsets
