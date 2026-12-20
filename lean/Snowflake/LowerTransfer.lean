import Snowflake.LowerDefs

/-! A finite scalar matrix inequality lifts by evaluating representatives on
one common set of full measure, then integrating the scalar inequality. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace Snowflake

private abbrev lowerMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private theorem lowerMoment {p : ℝ} (hp : 0 < p) (f : Target p) :
    Integrable (fun x => |f x| ^ p) lowerMeasure ∧
    (∫ x, |f x| ^ p ∂lowerMeasure) = ‖f‖ ^ p := by
  have hn := ENNReal.ofReal_ne_zero_iff.mpr hp
  constructor
  · simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
      (Lp.memLp f).integrable_norm_rpow hn ENNReal.ofReal_ne_top
  · rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable f),
      lpNorm_eq_integral_norm_rpow_toReal hn ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable f), ENNReal.toReal_ofReal hp.le]
    simp only [Real.norm_eq_abs]
    exact (Real.rpow_inv_rpow (integral_nonneg (fun x =>
      Real.rpow_nonneg (abs_nonneg (f x)) p)) hp.ne').symm

private theorem lowerAvg_ae {E : Type} [Fintype E] {p : ℝ}
    (a : E → ℝ) (h : E → Target p) :
    ∀ᵐ x ∂lowerMeasure, (lowerAvg (fun e => a e • h e)) x =
      𝔼 e, a e * h e x := by
  have he : ∀ᵐ x ∂lowerMeasure, ∀ e, (a e • h e) x = a e * h e x :=
    ae_all_iff.mpr fun e => Lp.coeFn_smul (a e) (h e)
  unfold lowerAvg
  filter_upwards [Lp.coeFn_smul (Fintype.card E : ℝ)⁻¹ (∑ e, a e • h e),
    Lp.coeFn_fun_finsetSum Finset.univ (fun e => a e • h e), he] with x hc hs hx
  change ((Fintype.card E : ℝ)⁻¹ • ∑ e, a e • h e) x =
    (Fintype.card E : ℝ)⁻¹ * (∑ e, a e • h e) x at hc
  rw [hc, hs, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  simp_rw [hx]

/-- Integrate a scalar moment inequality with the same constant in the real Lp target. -/
theorem lowerTransfer {E U : Type} [Fintype E] [Nonempty E] [Fintype U]
    {p C : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 2 < p)
    (w : U → ℝ) (A : U → E → ℝ)
    (hs : ∀ h : E → ℝ, (∑ u, w u * |𝔼 e, A u e * h e| ^ p) ≤ C * (𝔼 e, |h e| ^ p))
    (h : E → Target p) :
    (∑ u, w u * ‖lowerAvg (fun e => A u e • h e)‖ ^ p) ≤ C * (𝔼 e, ‖h e‖ ^ p) := by
  have hp0 : 0 < p := by linarith
  let g : U → Target p := fun u => lowerAvg (fun e => A u e • h e)
  have hg : ∀ᵐ x ∂lowerMeasure, ∀ u, g u x = 𝔼 e, A u e * h e x :=
    ae_all_iff.mpr fun u => lowerAvg_ae (A u) h
  have hl : ∀ u ∈ Finset.univ, Integrable (fun x => w u * |g u x| ^ p) lowerMeasure :=
    fun u _ => (lowerMoment hp0 (g u)).1.const_mul (w u)
  have hr : ∀ e ∈ Finset.univ, Integrable (fun x => |h e x| ^ p) lowerMeasure :=
    fun e _ => (lowerMoment hp0 (h e)).1
  have hle :
      (∫ x, ∑ u, w u * |g u x| ^ p ∂lowerMeasure) ≤
      ∫ x, C * ((Fintype.card E : ℝ)⁻¹ * ∑ e, |h e x| ^ p) ∂lowerMeasure := by
    refine integral_mono_ae (integrable_finsetSum _ hl)
      (((integrable_finsetSum _ hr).const_mul _).const_mul _) ?_
    filter_upwards [hg] with x hx
    simp_rw [hx]
    simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using hs (fun e => h e x)
  rw [integral_finsetSum _ hl, integral_const_mul C, integral_const_mul (Fintype.card E : ℝ)⁻¹,
    integral_finsetSum _ hr] at hle
  simp_rw [integral_const_mul, fun f : Target p => (lowerMoment hp0 f).2] at hle
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  exact hle

/-- Recover a first-moment estimate using convexity of the positive power. -/
theorem weightNorm {U : Type} [Fintype U] {p D : ℝ} {W : Type} [NormedAddCommGroup W]
    (hp : 2 < p) (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hw1 : (∑ u, w u) = 1)
    (g : U → W) (hD : 0 ≤ D) (hg : (∑ u, w u * ‖g u‖ ^ p) ≤ D ^ p) :
    (∑ u, w u * ‖g u‖) ≤ D := by
  have h0 : 0 ≤ ∑ u, w u * ‖g u‖ :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (norm_nonneg _)
  apply (Real.rpow_le_rpow_iff h0 hD (show 0 < p by linarith)).mp
  exact (Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w (fun u => ‖g u‖)
    (fun u _ => hw u) hw1 (fun u _ => norm_nonneg _) (show 1 ≤ p by linarith)).trans hg

end Snowflake
