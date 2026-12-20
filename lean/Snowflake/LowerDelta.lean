import Snowflake.LowerDefs

open scoped BigOperators
namespace Snowflake

theorem deltaMoment {E V W : Type} [Fintype E] [Nonempty E] [AddCommGroup V]
    [NormedAddCommGroup W] {w p r D B : ℝ} (_hw : 0 < w) (hp : 2 < p)
    (_hr : 0 < r) (hD : 0 ≤ D) (hB : 0 ≤ B) (f : V → W) (g : V → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hf : ∀ x y, ‖f x - f y‖ ≤ D * g (x-y) ^ w)
    (Y : E → V) (hY : (𝔼 e, g (Y e) ^ (w*p)) ≤ B ^ (w*p/r)) (x : V) :
    (𝔼 e, ‖f (x + Y e) - f x‖ ^ p) ≤ (D * B ^ (w/r))^p := by
  calc
    _ ≤ 𝔼 e, D ^ p * g (Y e) ^ (w*p) := by
      apply Finset.expect_le_expect
      intro e _
      have h := hf (x + Y e) x
      rw [add_sub_cancel_left] at h
      rw [Real.rpow_mul (hg _), ← Real.mul_rpow hD (Real.rpow_nonneg (hg _) w)]
      exact Real.rpow_le_rpow (norm_nonneg _) h (by linarith)
    _ = D ^ p * (𝔼 e, g (Y e) ^ (w*p)) := (Finset.mul_expect _ _ _).symm
    _ ≤ D ^ p * B ^ (w*p/r) := mul_le_mul_of_nonneg_left hY (Real.rpow_nonneg hD _)
    _ = _ := by
      rw [Real.mul_rpow hD (Real.rpow_nonneg hB _), ← Real.rpow_mul hB,
        show w / r * p = w * p / r by ring]

theorem avgJensen {E W : Type} [Fintype E] [Nonempty E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {p D : ℝ} (hp : 2 < p) (hD : 0 ≤ D) (f : E → W)
    (hf : (𝔼 e, ‖f e‖ ^ p) ≤ D^p) : ‖lowerAvg f‖ ≤ D := by
  have hc : 0 < (Fintype.card E : ℝ) := by positivity
  have hs : (∑ _e : E, (Fintype.card E : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have hj := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : E => (Fintype.card E : ℝ)⁻¹) (fun e => ‖f e‖)
    (fun _ _ => inv_nonneg.mpr hc.le) hs (fun _ _ => norm_nonneg _) (p := p) (by linarith)
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] at hf
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) hD (show 0 < p by linarith)).mp
  refine le_trans (Real.rpow_le_rpow (norm_nonneg _) ?_ (by linarith : 0 ≤ p)) (hj.trans hf)
  rw [lowerAvg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hc.le)]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)

end Snowflake
