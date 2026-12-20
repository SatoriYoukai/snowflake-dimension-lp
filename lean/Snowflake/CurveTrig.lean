import Mathlib

namespace Snowflake

noncomputable def trigCoord (t : ℝ) (b : Bool) : ℝ :=
  if b then Real.sin t else Real.cos t - 1

theorem trig_zero (b : Bool) : trigCoord 0 b = 0 := by
  cases b <;> simp [trigCoord]

private theorem cos_coord_sub (x y : ℝ) :
    trigCoord x false - trigCoord y false = Real.cos x - Real.cos y := by
  change Real.cos x - 1 - (Real.cos y - 1) = Real.cos x - Real.cos y
  ring

theorem trig_bound (x y : ℝ) (b : Bool) : |trigCoord x b - trigCoord y b| ≤ 2 := by
  cases b with
  | false =>
    rw [cos_coord_sub, abs_le]
    exact ⟨by linarith only [Real.neg_one_le_cos x, Real.cos_le_one y],
      by linarith only [Real.cos_le_one x, Real.neg_one_le_cos y]⟩
  | true =>
    change |Real.sin x - Real.sin y| ≤ 2
    rw [abs_le]
    exact ⟨by linarith only [Real.neg_one_le_sin x, Real.sin_le_one y],
      by linarith only [Real.sin_le_one x, Real.neg_one_le_sin y]⟩

theorem trig_lip (x y : ℝ) (b : Bool) : |trigCoord x b - trigCoord y b| ≤ |x - y| := by
  cases b with
  | false =>
    rw [cos_coord_sub]
    exact Real.abs_cos_sub_cos_le x y
  | true => exact Real.abs_sin_sub_sin_le x y

theorem trig_sep : ∃ a : ℝ, 0 < a ∧ ∀ x y : ℝ, 1 ≤ |x - y| → |x - y| ≤ 2 →
    ∃ b : Bool, a ≤ |trigCoord x b - trigCoord y b| := by
  have hpi : (2 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hcos_lt : Real.cos 1 < 1 := by
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 1) (by norm_num)
      (by linarith) (by norm_num)
    simpa only [Real.cos_zero] using h
  have hgap : 0 < 1 - Real.cos 1 := sub_pos.mpr hcos_lt
  let a := Real.sqrt (1 - Real.cos 1)
  have ha : 0 < a := Real.sqrt_pos.mpr hgap
  have ha_sq : a ^ 2 = 1 - Real.cos 1 := Real.sq_sqrt hgap.le
  refine ⟨a, ha, ?_⟩
  intro x y hlo hhi
  have hcos : Real.cos (x - y) ≤ Real.cos 1 := by
    rw [← Real.cos_abs (x - y)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (hhi.trans hpi) hlo
  have hchord : (Real.sin x - Real.sin y) ^ 2 + (Real.cos x - Real.cos y) ^ 2 =
      2 - 2 * Real.cos (x - y) := by
    rw [Real.cos_sub]
    linear_combination Real.sin_sq_add_cos_sq x + Real.sin_sq_add_cos_sq y
  by_cases hs : a ≤ |Real.sin x - Real.sin y|
  · exact ⟨true, hs⟩
  by_cases hc : a ≤ |Real.cos x - Real.cos y|
  · exact ⟨false, by rwa [cos_coord_sub]⟩
  have hs_sq : (Real.sin x - Real.sin y) ^ 2 < a ^ 2 := by
    apply sq_lt_sq.mpr
    simpa only [abs_of_pos ha] using lt_of_not_ge hs
  have hc_sq : (Real.cos x - Real.cos y) ^ 2 < a ^ 2 := by
    apply sq_lt_sq.mpr
    simpa only [abs_of_pos ha] using lt_of_not_ge hc
  have hsum := add_lt_add hs_sq hc_sq
  rw [hchord, ha_sq] at hsum
  exfalso
  linarith only [hcos, hsum]

end Snowflake
