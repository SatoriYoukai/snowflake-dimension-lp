import Snowflake.RadSquare
import Snowflake.RadMoment
import Snowflake.RadScalar

open scoped BigOperators

namespace Snowflake

private theorem rad_unit (q A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hb : ∀ t : ℝ,
      t^2 ≤ 1/4 + A * |t|^q + (Real.exp t + Real.exp (-t)) / (8 * Real.exp 1) ∧
      |t|^q ≤ B * (Real.exp t + Real.exp (-t)))
    {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (ha : ∑ i, (a i)^2 = 1) :
    1 / (2 * A) ≤ (𝔼 e : (ι → Bool), |∑ i, sgn (e i) * a i|^q) ∧
    (𝔼 e : (ι → Bool), |∑ i, sgn (e i) * a i|^q) ≤ B * (Real.exp 1 + Real.exp 1) := by
  let S := fun e : ι → Bool => ∑ i, sgn (e i) * a i
  have h₂ : (𝔼 e, (S e)^2) = 1 := (rad_sq a).trans ha
  have hp : (𝔼 e, Real.exp (S e)) ≤ Real.exp 1 := rad_exp a ha
  have hn : (𝔼 e, Real.exp (-(S e))) ≤ Real.exp 1 := by
    simpa only [S, mul_neg, Finset.sum_neg_distrib] using
      rad_exp (fun i => -(a i)) (by simpa only [neg_sq] using ha)
  have he : (𝔼 e, (Real.exp (S e) + Real.exp (-(S e)))) ≤ Real.exp 1 + Real.exp 1 := by
    rw [Finset.expect_add_distrib]
    exact add_le_add hp hn
  constructor
  · have h : (𝔼 e, (S e)^2) ≤
        (𝔼 e, (1/4 + A * |S e|^q + (Real.exp (S e) + Real.exp (-(S e))) / (8 * Real.exp 1))) :=
      Finset.expect_le_expect fun e _ => (hb (S e)).1
    rw [h₂, Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const,
      ← Finset.mul_expect, ← Finset.expect_div] at h
    have ht : (𝔼 e, (Real.exp (S e) + Real.exp (-(S e)))) / (8 * Real.exp 1) ≤ 1/4 := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * Real.exp 1)).2
      linarith only [he]
    change 1 / (2 * A) ≤ (𝔼 e, |S e|^q)
    apply (div_le_iff₀ (by positivity : 0 < 2 * A)).2
    linarith only [h, ht]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left he hB.le)
    rw [Finset.mul_expect]
    exact Finset.expect_le_expect fun e _ => (hb (S e)).2

/-- Khintchine's two-sided moment inequality, uniform in the finite index type. -/
theorem khintchine (q : ℝ) (hq : 0 < q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ),
      c * (∑ i, (a i)^2)^(q/2) ≤ (𝔼 e : (ι → Bool), |∑ i, sgn (e i) * a i|^q) ∧
      (𝔼 e : (ι → Bool), |∑ i, sgn (e i) * a i|^q) ≤ C * (∑ i, (a i)^2)^(q/2) := by
  obtain ⟨A, B, hA, hB, hb⟩ := rad_scalar q hq
  refine ⟨1 / (2 * A), B * (Real.exp 1 + Real.exp 1), by positivity, by positivity, ?_⟩
  intro ι _ _ a
  have hv : 0 ≤ ∑ i, (a i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hv.eq_or_lt with hz | hv
  · have ha (i : ι) : a i = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (a i))).mp hz.symm
      exact sq_eq_zero_iff.mp (h i (Finset.mem_univ _))
    simp [ha, Real.zero_rpow hq.ne', Real.zero_rpow (by positivity : q/2 ≠ 0)]
  let r := Real.sqrt (∑ i, (a i)^2)
  have hr : 0 < r := Real.sqrt_pos.2 hv
  have hrq : r^q = (∑ i, (a i)^2)^(q/2) := by
    unfold r
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv.le, show (1 : ℝ)/2 * q = q/2 by ring]
  have hu : ∑ i, (a i / r)^2 = 1 := by
    simp_rw [div_pow, ← Finset.sum_div]
    rw [show r^2 = ∑ i, (a i)^2 from Real.sq_sqrt hv.le, div_self hv.ne']
  have h := rad_unit q A B hA hB hb (fun i => a i / r) hu
  simp_rw [← mul_div_assoc, ← Finset.sum_div, abs_div, abs_of_pos hr,
    Real.div_rpow (abs_nonneg _) hr.le, ← Finset.expect_div] at h
  rw [← hrq]
  exact ⟨(le_div_iff₀ (Real.rpow_pos_of_pos hr q)).mp h.1,
    (div_le_iff₀ (Real.rpow_pos_of_pos hr q)).mp h.2⟩

end Snowflake
