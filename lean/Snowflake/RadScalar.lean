import Mathlib

namespace Snowflake

private theorem rad_power_bound (q : ℝ) (hq : 0 < q) (t : ℝ) :
    |t| ^ q ≤ q ^ q * (Real.exp t + Real.exp (-t)) := by
  have h : |t| ≤ q * Real.exp (|t| / q) := by
    rw [mul_comm, ← div_le_iff₀ hq]
    exact (lt_add_one _).le.trans (Real.add_one_le_exp _)
  have he : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos ht]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  calc
    |t| ^ q ≤ (q * Real.exp (|t| / q)) ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) h hq.le
    _ = q ^ q * Real.exp |t| := by
      rw [Real.mul_rpow hq.le (Real.exp_pos _).le, ← Real.exp_mul,
        div_mul_cancel₀ _ hq.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg hq.le _)

/-- Two scalar comparisons for the Rademacher moment bounds. -/
theorem rad_scalar (q : ℝ) (hq : 0 < q) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ t : ℝ,
      t^2 ≤ 1/4 + A * |t|^q + (Real.exp t + Real.exp (-t)) / (8 * Real.exp 1) ∧
      |t|^q ≤ B * (Real.exp t + Real.exp (-t)) := by
  let R := 27 * (8 * Real.exp 1)
  have hR : 0 < R := by unfold R; positivity
  let A := R^2 / (1/2 : ℝ)^q
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A, q^q, hA, Real.rpow_pos_of_pos hq _, fun t => ⟨?_, rad_power_bound q hq t⟩⟩
  have ha : 0 ≤ A * |t|^q := by positivity
  have he : 0 ≤ (Real.exp t + Real.exp (-t)) / (8 * Real.exp 1) := by positivity
  rcases le_total |t| (1/2) with ht | ht
  · have hs := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs] at hs
    linarith only [hs, ha, he]
  rcases le_total |t| R with hu | hu
  · have hs := pow_le_pow_left₀ (abs_nonneg t) hu 2
    rw [sq_abs] at hs
    have hb : R^2 ≤ A * |t|^q := by
      calc
        R^2 = A * (1/2 : ℝ)^q := by
          unfold A
          rw [div_mul_cancel₀ _ (by positivity : (1/2 : ℝ)^q ≠ 0)]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by norm_num) ht hq.le) hA.le
    linarith only [hs, hb, he]
  · have hc := rad_power_bound ((3 : ℕ) : ℝ) (by norm_num) t
    rw [Real.rpow_natCast, Real.rpow_natCast] at hc
    norm_num at hc
    have hs : t^2 ≤ (Real.exp t + Real.exp (-t)) / (8 * Real.exp 1) := by
      apply (le_div_iff₀ (by positivity : 0 < 8 * Real.exp 1)).2
      have hm := mul_le_mul_of_nonneg_left hu (sq_nonneg |t|)
      unfold R at hm
      rw [← sq_abs t]
      nlinarith only [hm, hc]
    linarith only [hs, ha]

end Snowflake
