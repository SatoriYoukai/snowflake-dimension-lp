import Snowflake.LowerDefs

/-! Scalar moment estimate for a finite orthogonal system with a bounded error. -/

open scoped BigOperators
namespace Snowflake

variable {E : Type} [Fintype E] {k : ℕ} {p : ℝ}

private theorem scalar_sq_rpow (x p : ℝ) :
    (x ^ 2) ^ (p / 2) = |x| ^ p := by
  rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg x),
    show 2 * (p / 2) = p by ring]

private theorem scalar_mean_rpow [Nonempty E] (hp : 2 ≤ p) (h : E → ℝ) :
    (𝔼 e, (h e)^2) ^ (p / 2) ≤ 𝔼 e, |h e| ^ p := by
  have hw : (∑ _e : E, (Fintype.card E : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hm := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : E => (Fintype.card E : ℝ)⁻¹) (fun e => (h e)^2)
    (fun _ _ => by positivity) hw (fun e _ => sq_nonneg (h e))
    (show 1 ≤ p / 2 by linarith)
  simp only [← Finset.mul_sum, scalar_sq_rpow] at hm
  simpa only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using hm

private theorem scalar_add_rpow (hp : 0 ≤ p) (x y : ℝ) :
    |x + y| ^ p ≤ (2 : ℝ) ^ p * (|x| ^ p + |y| ^ p) := by
  have hmax : |x + y| ≤ 2 * max |x| |y| := by
    rw [two_mul]
    exact (abs_add_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hn : 0 ≤ max |x| |y| := (abs_nonneg x).trans (le_max_left _ _)
  refine (Real.rpow_le_rpow (abs_nonneg _) hmax hp).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total |x| |y| with hxy | hxy
  · rw [max_eq_right hxy]
    exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hxy]
    exact le_add_of_nonneg_right (by positivity)

private theorem scalar_pair (R : Fin k → E → ℝ) (h : E → ℝ) (b : Fin k → ℝ) :
    (𝔼 e, (∑ i, b i * R i e) * h e) = ∑ i, b i * (𝔼 e, R i e * h e) := by
  simp_rw [Finset.sum_mul, Finset.expect_sum_comm, mul_assoc, Finset.mul_expect]

private theorem scalar_bessel (R : Fin k → E → ℝ)
    (hR : ∀ b : Fin k → ℝ, (𝔼 e, (∑ i, R i e * b i)^2) = ∑ i, (b i)^2)
    (h : E → ℝ) :
    (∑ i, (𝔼 e, R i e * h e)^2) ≤ 𝔼 e, (h e)^2 := by
  let c := fun i => 𝔼 e, R i e * h e
  let P := fun e => ∑ i, c i * R i e
  have hP : (𝔼 e, (P e)^2) = ∑ i, (c i)^2 := by
    unfold P
    simp_rw [show ∀ i e, c i * R i e = R i e * c i from fun i e => mul_comm _ _]
    exact hR c
  have hPh : (𝔼 e, P e * h e) = ∑ i, (c i)^2 := by
    unfold P
    rw [scalar_pair]
    simp only [sq, c]
  have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ P h
  rw [hPh, hP, sq] at hcs
  change (∑ i, (c i)^2) ≤ 𝔼 e, (h e)^2
  rcases lt_or_ge 0 (∑ i, (c i)^2) with hpos | hzero
  · exact le_of_mul_le_mul_left hcs hpos
  · exact hzero.trans (Finset.expect_nonneg fun _ _ => sq_nonneg _)

/-- A uniform moment estimate is stable under errors bounded in the sample L² norm. -/
theorem lowerScalar {E U : Type} [Fintype E] [Nonempty E] [Fintype U] {k : ℕ}
    {p C : ℝ} (hp : 2 < p) (hC : 0 < C)
    (w : U → ℝ) (hw : ∀ u, 0 ≤ w u) (hw1 : (∑ u, w u) = 1)
    (v : U → Fin k → ℝ)
    (hv : ∀ c : Fin k → ℝ, (∑ u, w u * |∑ i, v u i * c i| ^ p) ≤
      C * (∑ i, (c i)^2) ^ (p / 2))
    (R : Fin k → E → ℝ)
    (hR : ∀ c : Fin k → ℝ, (𝔼 e, (∑ i, R i e * c i)^2) = ∑ i, (c i)^2)
    (A : U → E → ℝ) (hA : ∀ u, (𝔼 e, (A u e - ∑ i, v u i * R i e)^2) ≤ 1)
    (h : E → ℝ) :
    (∑ u, w u * |𝔼 e, A u e * h e| ^ p) ≤
      (2 : ℝ)^p * (C + 1) * (𝔼 e, |h e|^p) := by
  let c := fun i => 𝔼 e, R i e * h e
  let L := fun u => ∑ i, v u i * c i
  let B := fun u e => A u e - ∑ i, v u i * R i e
  let H := 𝔼 e, |h e|^p
  have hp0 : 0 ≤ p := by linarith
  have hp2 : 0 ≤ p / 2 := by positivity
  have hm := scalar_mean_rpow hp.le h
  have hL : (∑ u, w u * |L u| ^ p) ≤ C * H := by
    apply (hv c).trans
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (scalar_bessel R hR h) hp2).trans hm
  have hB (u : U) : |𝔼 e, B u e * h e| ^ p ≤ H := by
    have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (B u) h
    have hsq : (𝔼 e, B u e * h e)^2 ≤ 𝔼 e, (h e)^2 := by
      apply hcs.trans
      exact mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) (hA u)
    rw [← scalar_sq_rpow]
    exact (Real.rpow_le_rpow (sq_nonneg _) hsq hp2).trans hm
  have hu (u : U) : |𝔼 e, A u e * h e| ^ p ≤ (2 : ℝ)^p * (|L u|^p + H) := by
    have heq : (𝔼 e, A u e * h e) = L u + (𝔼 e, B u e * h e) := by
      unfold B
      simp_rw [sub_mul, Finset.expect_sub_distrib, scalar_pair]
      unfold L c
      ring
    rw [heq]
    exact (scalar_add_rpow hp0 _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hB u)) (by positivity))
  calc
    _ ≤ ∑ u, (2 : ℝ)^p * (w u * |L u|^p + w u * H) := by
      refine Finset.sum_le_sum fun u _ => ?_
      exact (mul_le_mul_of_nonneg_left (hu u) (hw u)).trans_eq (by ring)
    _ = (2 : ℝ)^p * ((∑ u, w u * |L u|^p) + H) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    _ ≤ (2 : ℝ)^p * (C * H + H) :=
      mul_le_mul_of_nonneg_left (add_le_add hL le_rfl) (by positivity)
    _ = (2 : ℝ)^p * (C + 1) * H := by ring

end Snowflake

