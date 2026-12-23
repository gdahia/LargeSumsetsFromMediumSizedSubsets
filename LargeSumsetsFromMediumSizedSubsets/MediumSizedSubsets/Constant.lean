/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import LargeSumsetsFromMediumSizedSubsets.MediumSizedSubsets.PopularSums
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import LargeSumsetsFromSmallSubsets.TriangleRemovalBound
import Mathlib.Tactic.Lemma

/-!
# The constant of Theorem 2

The explicit constant of Theorem 2 of Bollobás, Leader and Tiba, *Large sumsets from medium-sized
subsets*, defined through Mathlib's `triangleRemovalBound`. It is larger than the threshold of
`MediumSizedSubsets.exists_subset_min_le_expectCardAdd`, which involves the constants of the
arithmetic removal lemma.

## Main definitions

* `MediumSizedSubsets.c K ε`: the constant of Theorem 2.

## Main statements

* `MediumSizedSubsets.div_alpha_lt_c`: `c K ε` is larger than the threshold of the popular sums.
* `MediumSizedSubsets.pow_le_c_four_div`: the size of `c (4 / α) (α * β / N)`, which dominates the
  other constants of Theorem 1.
-/

public section

open SimpleGraph
open LargeSumsetsFromSmallSubsets (triangleRemovalBound_le_triangleRemovalBound
  triangleRemovalBound_le_pow_three_div)

namespace LargeSumsetsFromMediumSizedSubsets.MediumSizedSubsets

/-- The constant `⌈(triangleRemovalBound ((ε / K) ^ 300))⁻¹ ^ 2⌉` of Theorem 2 of Bollobás, Leader
and Tiba, after `K` is raised to at least `1` and `ε` is lowered to at most `1 / 2`. The numerals in
the minimum are natural numbers, so that the definition contains no proofs. -/
@[expose] noncomputable def c (K ε : ℝ) : ℕ :=
  ⌈(triangleRemovalBound ((min ε ((1 : ℕ) / (2 : ℕ)) / max K 1) ^ 300))⁻¹ ^ 2⌉₊

variable {K K' ε ε' α β : ℝ}

/-- The argument of `triangleRemovalBound` in `c K ε` lies in `(0, 1]`. -/
private lemma pow_mem_Ioc (K : ℝ) (hε : 0 < ε) :
    (min ε (1 / 2) / max K 1) ^ 300 ∈ Set.Ioc (0 : ℝ) 1 := by
  have := le_max_right K 1
  have : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  exact ⟨by positivity, pow_le_one₀ (by positivity)
    ((div_le_one (by linarith)).2 (by linarith [min_le_right ε (1 / 2)]))⟩

/-- The constant of Theorem 2 is positive. -/
lemma one_le_c (K : ℝ) (hε : 0 < ε) : 1 ≤ c K ε := by
  have := triangleRemovalBound_pos (pow_mem_Ioc K hε).1
  rw [c, Nat.one_le_ceil_iff]
  push_cast
  positivity

/-- `(triangleRemovalBound ((ε / K) ^ 300))⁻¹ ^ 2 ≤ c K ε`, after `K` and `ε` are truncated. -/
private lemma inv_sq_le_c (K ε : ℝ) :
    (triangleRemovalBound ((min ε (1 / 2) / max K 1) ^ 300))⁻¹ ^ 2 ≤ c K ε := by
  rw [c]
  push_cast
  exact Nat.le_ceil _

/-- `c K ε` is at least `(K / ε) ^ 300`, after `K` and `ε` are truncated. -/
lemma pow_le_c (K : ℝ) (hε : 0 < ε) : (max K 1 / min ε (1 / 2)) ^ 300 ≤ c K ε := by
  refine le_trans ?_ (inv_sq_le_c K ε)
  obtain ⟨hx, hx1⟩ := pow_mem_Ioc K hε
  have hR := triangleRemovalBound_pos hx
  rw [(by rw [← inv_pow, inv_div] : (max K 1 / min ε (1 / 2)) ^ 300 =
    ((min ε (1 / 2) / max K 1) ^ 300)⁻¹)]
  set x := (min ε (1 / 2) / max K 1) ^ 300
  have hRx : triangleRemovalBound x ≤ x := (triangleRemovalBound_le_pow_three_div hx).trans
    (by linarith [pow_le_of_le_one hx.le hx1 three_ne_zero])
  grw [← le_self_pow₀ ((one_le_inv₀ hR).2 (hRx.trans hx1)) two_ne_zero]
  exact inv_anti₀ hR hRx

/-- `c K ε` grows when `K` increases and `ε` decreases. -/
lemma c_le_c (hK : K ≤ K') (hε' : 0 < ε') (hε : ε' ≤ ε) : c K ε ≤ c K' ε' := by
  obtain ⟨hx, -⟩ := pow_mem_Ioc K' hε'
  have h : (min ε' (1 / 2) / max K' 1) ^ 300 ≤ (min ε (1 / 2) / max K 1) ^ 300 := by
    have : 0 < min ε' (1 / 2) := lt_min hε' (by norm_num)
    have : 0 < min ε (1 / 2) := lt_min (hε'.trans_le hε) (by norm_num)
    have := le_max_right K 1
    gcongr
  have hR := triangleRemovalBound_pos hx
  have hRR := triangleRemovalBound_le_triangleRemovalBound hx h
    (pow_mem_Ioc K (hε'.trans_le hε)).2
  rw [c, c]
  push_cast
  exact Nat.ceil_mono (pow_le_pow_left₀ (inv_nonneg.2 (hR.trans_le hRR).le) (inv_anti₀ hR hRR) 2)

/-- The size of `c (4 / α) (α * β / N)`. -/
lemma pow_le_c_four_div (hα : 0 < α) (hα₁ : α ≤ 1) (hβ : 0 < β) (hβ₁ : β ≤ 1) {N : ℝ}
    (hN : 2 ≤ N) : (N / (α * β)) ^ 300 ≤ c (4 / α) (α * β / N) := by
  have hαβ : α * β ≤ 1 := by nlinarith
  refine le_trans ?_ (pow_le_c _ (by positivity))
  rw [max_eq_left ((one_le_div hα).2 (by linarith)),
    min_eq_left ((div_le_div₀ zero_le_one hαβ two_pos hN)), div_div_eq_mul_div]
  gcongr
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  nlinarith

/-- The proportion of pairs allowed to have an unpopular sum is at least half of
`triangleRemovalBound ((ε / K) ^ 300)`. -/
private lemma removalBound_div_two_le_delta (K : ℝ) (hε : 0 < ε) :
    triangleRemovalBound ((min ε (1 / 2) / max K 1) ^ 300) / 2 ≤
      delta (2 * max K 1) (min ε 1 / 2) := by
  set M := max K 1 with hM
  set m := min ε (1 / 2) with hm
  set e := min ε 1 / 2 with he
  have hM1 : 1 ≤ M := le_max_right K 1
  have hm0 : 0 < m := lt_min hε (by norm_num)
  have hm1 : m ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hme : m / 2 ≤ e := by
    rw [hm, he]
    grw [(by norm_num : (1 : ℝ) / 2 ≤ 1)]
  have he1 : e ≤ 1 / 2 := by linarith [min_le_right ε 1]
  obtain ⟨hy, hy1⟩ := pow_mem_Ioc K hε
  rw [← hM, ← hm] at hy hy1
  set y := (m / M) ^ 300 with hyd
  have hD : D (2 * M) = 800 * M ^ 3 := by
    rw [D]
    ring
  set x := rho (2 * M) e / D (2 * M) / (36 * (1 + 16 * D (2 * M) ^ 7) ^ 2) with hxd
  have hx : x = e ^ 2 / (1000 * D (2 * M) ^ 2 * (36 * (1 + 16 * D (2 * M) ^ 7) ^ 2)) := by
    rw [hxd, rho]
    field_simp
  have hden : 1000 * D (2 * M) ^ 2 * (36 * (1 + 16 * D (2 * M) ^ 7) ^ 2) ≤ 2 ^ 180 * M ^ 48 := by
    rw [hD]
    have : (1 : ℝ) ≤ M ^ 21 := one_le_pow₀ hM1
    grw [(by nlinarith : 1 + 16 * (800 * M ^ 3) ^ 7 ≤ 2 ^ 72 * M ^ 21)]
    ring_nf
    gcongr
    norm_num
  have hyx : y ≤ x := by
    have ht : 2 ≤ M / m := by
      rw [le_div_iff₀ hm0]
      linarith [min_le_right ε (1 / 2)]
    have h252 : (2 : ℝ) ^ 182 ≤ (M / m) ^ 252 := by
      grw [← ht]
      exact pow_le_pow_right₀ one_le_two (by norm_num)
    have hy' : y ≤ (m / M) ^ 48 / 2 ^ 182 := by
      rw [le_div_iff₀ (by positivity), hyd, pow_add _ 252 48]
      grw [h252]
      rw [mul_right_comm, ← mul_pow, (by field_simp : m / M * (M / m) = 1), one_pow, one_mul]
    refine hy'.trans ?_
    rw [hx, div_pow, div_div, div_le_div_iff₀ (by positivity)
      (mul_pos (mul_pos (by norm_num) (pow_pos (by rw [hD]; positivity) 2)) (by
        have : 0 < D (2 * M) := by
          rw [hD]
          positivity
        positivity))]
    have hm48 : m ^ 48 ≤ m ^ 2 := pow_le_pow_of_le_one hm0.le hm1 (by norm_num)
    have he2 : m ^ 2 ≤ 4 * e ^ 2 := by nlinarith
    grw [hden, hm48, he2]
    exact le_of_eq (by ring)
  have hxρ : x ≤ rho (2 * M) e / 8 := by
    have hρ : 0 ≤ rho (2 * M) e := by
      rw [rho, hD]
      positivity
    have hD1 : (1 : ℝ) ≤ D (2 * M) := by linarith [hundred_le_D (by linarith : 1 ≤ 2 * M)]
    rw [hxd, div_div]
    gcongr
    nlinarith [one_le_pow₀ (n := 7) hD1]
  have hρ1 : rho (2 * M) e ≤ 1 := by
    rw [rho, div_le_one (by rw [hD]; positivity), hD]
    nlinarith [one_le_pow₀ (n := 3) hM1]
  have hR : triangleRemovalBound y ≤ y := (triangleRemovalBound_le_pow_three_div hy).trans
    (by linarith [pow_le_of_le_one hy.le hy1 three_ne_zero])
  refine le_min (le_min (by linarith) (by linarith)) ?_
  rw [AlmostAllBSG.ArithmeticRemoval.removalConst, ← hxd]
  gcongr
  exact triangleRemovalBound_le_triangleRemovalBound hy hyx (by linarith)

/-- `c K ε` is larger than the threshold of `exists_subset_min_le_expectCardAdd` with
`2 * max K 1` in place of `K` and `min ε 1 / 2` in place of `ε`. -/
lemma div_alpha_lt_c (K : ℝ) (hε : 0 < ε) :
    36 / (min ε 1 / 2 * alpha (2 * max K 1) (min ε 1 / 2)) < c K ε := by
  set M := max K 1 with hM
  set m := min ε (1 / 2) with hm
  set e := min ε 1 / 2 with he
  have hM1 : 1 ≤ M := le_max_right K 1
  have hm0 : 0 < m := lt_min hε (by norm_num)
  have hme : m / 2 ≤ e := by
    rw [hm, he]
    grw [(by norm_num : (1 : ℝ) / 2 ≤ 1)]
  obtain ⟨hy, hy1⟩ := pow_mem_Ioc K hε
  have hR := triangleRemovalBound_pos hy
  have hδ := removalBound_div_two_le_delta K hε
  have hc := inv_sq_le_c K ε
  rw [← hM, ← hm] at hy hy1 hR hδ hc
  rw [← he] at hδ
  set t := M / m with htd
  set R := triangleRemovalBound ((m / M) ^ 300)
  have ht : 2 ≤ t := by
    rw [htd, le_div_iff₀ hm0]
    linarith [min_le_right ε (1 / 2)]
  have hRt : t ^ 300 ≤ R⁻¹ := by
    rw [(by rw [htd, ← inv_pow, inv_div] : t ^ 300 = ((m / M) ^ 300)⁻¹)]
    exact inv_anti₀ hR ((triangleRemovalBound_le_pow_three_div hy).trans
      (by linarith [pow_le_of_le_one hy.le hy1 three_ne_zero]))
  have h : 36 / (e * alpha (2 * M) e) ≤ 10368 * t * R⁻¹ := by
    have he0 : 0 < e := (half_pos hm0).trans_le hme
    rw [alpha]
    grw [← hδ, ← hme]
    exact le_of_eq (by rw [htd]; field_simp; ring)
  refine h.trans_lt (lt_of_lt_of_le ?_ hc)
  rw [sq]
  gcongr
  refine lt_of_lt_of_le ?_ hRt
  rw [pow_succ]
  gcongr
  calc (10368 : ℝ) < 2 ^ 14 := by norm_num
    _ ≤ t ^ 14 := by gcongr
    _ ≤ t ^ 299 := pow_le_pow_right₀ (one_le_two.trans ht) (by norm_num)

end LargeSumsetsFromMediumSizedSubsets.MediumSizedSubsets
