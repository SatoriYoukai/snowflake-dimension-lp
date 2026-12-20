import Mathlib

namespace Snowflake

noncomputable def curveMajor (w p : ℝ) (i : ℤ × Bool) : ℝ :=
  (((2 : ℝ) ^ i.1) ^ w * min 2 (2 / ((2 : ℝ) ^ i.1))) ^ p

theorem curveMajor_summable (w p : ℝ) (hw : 0 < w) (hw1 : w < 1) (hp : 2 < p) :
    Summable (curveMajor w p) := by
  have hp0 : 0 < p := by linarith
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  have hgeo (a : ℝ) (ha : a < 0) :
      Summable (fun n : ℕ => (((2 : ℝ) ^ n) ^ a * 2) ^ p) := by
    have hr : ((2 : ℝ) ^ a) ^ p < 1 :=
      Real.rpow_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) ha) hp0
    refine ((summable_geometric_of_lt_one (by positivity) hr).mul_right
      ((2 : ℝ) ^ p)).congr ?_
    intro n
    rw [Real.mul_rpow (show 0 ≤ ((2 : ℝ) ^ n) ^ a by positivity) h2, ← Real.rpow_pow_comm h2 a n,
      ← Real.rpow_pow_comm (Real.rpow_nonneg h2 a) p n]
  have hnn (i : ℤ × Bool) : 0 ≤ curveMajor w p i := by
    unfold curveMajor
    positivity
  apply (Equiv.prodComm Bool ℤ).summable_iff.mp
  refine (summable_prod_of_nonneg
    (f := fun i : Bool × ℤ => curveMajor w p (i.2, i.1))
    (fun i => hnn (i.2, i.1))).2 ⟨?_, (hasSum_fintype _).summable⟩
  intro b
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor
  · refine Summable.of_nonneg_of_le (fun n => hnn ((n : ℤ), b)) ?_
      (hgeo (w - 1) (sub_neg.mpr hw1))
    intro n
    simp only [curveMajor, zpow_natCast]
    refine Real.rpow_le_rpow (by positivity) ?_ hp0.le
    rw [Real.rpow_sub_one (show (2 : ℝ) ^ n ≠ 0 by positivity)]
    calc
      _ ≤ ((2 : ℝ) ^ n) ^ w * (2 / (2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by ring
  · refine Summable.of_nonneg_of_le (fun n => hnn (-(n : ℤ), b)) ?_
      (hgeo (-w) (neg_lt_zero.mpr hw))
    intro n
    simp only [curveMajor, zpow_neg, zpow_natCast, Real.rpow_neg_eq_inv_rpow]
    exact Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)) hp0.le

end Snowflake
