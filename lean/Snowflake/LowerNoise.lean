import Snowflake.Rad
import Snowflake.LowerDefs

open scoped BigOperators

namespace Snowflake

/-- Jensen for the uniform measure, including the endpoint q = r. -/
private theorem noise_jensen {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (X : Ω → ℝ) (hX : ∀ e, 0 ≤ X e) {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r) :
    (𝔼 e, X e ^ q) ≤ (𝔼 e, X e ^ r) ^ (q / r) := by
  have hr := hq.trans_le hqr
  have hw : (∑ _e : Ω, (Fintype.card Ω : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast Fintype.card_ne_zero
  have hj := (Real.concaveOn_rpow (div_nonneg hq.le hr.le) ((div_le_one hr).2 hqr)).le_map_sum
    (t := Finset.univ) (w := fun _ : Ω => (Fintype.card Ω : ℝ)⁻¹)
    (p := fun e => X e ^ r) (fun _ _ => by positivity) hw
    (fun e _ => Set.mem_Ici.mpr (Real.rpow_nonneg (hX e) r))
  have hpow (e : Ω) : (X e ^ r) ^ (q / r) = X e ^ q := by
    rw [← Real.rpow_mul (hX e), mul_div_cancel₀ _ hr.ne']
  simp only [smul_eq_mul, hpow, ← Finset.mul_sum] at hj
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    div_eq_inv_mul, div_eq_inv_mul (∑ e, X e ^ r)]
  exact hj

/-- Bound a maximum by summing moments. No nonempty hypothesis on the directions. -/
private theorem noise_pi {ι : Type} [Fintype ι] (x : ι → ℝ) {r : ℝ} (hr : 0 < r) :
    ‖x‖ ^ r ≤ ∑ i, |x i| ^ r := by
  have hs : 0 ≤ ∑ i, |x i| ^ r :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  apply (Real.le_rpow_inv_iff_of_pos (norm_nonneg x) hs hr).mp
  apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hs _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) hs hr).mpr
  exact Finset.single_le_sum (f := fun j => |x j| ^ r)
    (fun j _ => Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)

/-- Flatten a rectangular array of signs. The omitted columns get zero coefficients. -/
private theorem noise_flat {k n : ℕ} (v : Fin k → ℝ) (S : Finset (Fin n))
    (e : Fin k → Fin n → Bool) :
    (∑ i, v i * (∑ j ∈ S, sgn (e i j))) =
    ∑ z : Fin k × Fin n, sgn (e z.1 z.2) * (if z.2 ∈ S then v z.1 else 0) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_ite, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_of_subset (Finset.subset_univ S), ← Finset.sum_mul]
  exact mul_comm _ _

/-- Uniform moment estimate for finitely many directions of a masked sign matrix. -/
theorem lower_noise (r : ℝ) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℝ), 0 < q → q ≤ r →
      ∀ (k n : ℕ) (ι : Type) [Fintype ι] (U : ι → Fin k → ℝ),
      (∀ u i, |U u i| ≤ 1) → ∀ S : Finset (Fin n),
      (𝔼 e : (Fin k → Fin n → Bool),
        ‖fun u => ∑ i, U u i * (∑ j ∈ S, sgn (e i j))‖ ^ q) ≤
        ((Fintype.card ι : ℝ) * C * ((k : ℝ) * n) ^ (r / 2)) ^ (q / r) := by
  obtain ⟨_, C, _, hC, hK⟩ := khintchine r hr
  refine ⟨C, hC, ?_⟩
  intro q hq hqr k n ι _ U hU S
  let X := fun (e : Fin k → Fin n → Bool) (u : ι) =>
    ∑ i, U u i * (∑ j ∈ S, sgn (e i j))
  have hdir (u : ι) :
      (𝔼 e, |X e u| ^ r) ≤ C * ((k : ℝ) * n) ^ (r / 2) := by
    let a := fun z : Fin k × Fin n => if z.2 ∈ S then U u z.1 else 0
    have ha : (∑ z, (a z)^2) ≤ (k : ℝ) * n := by
      calc
        _ ≤ ∑ _z : Fin k × Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun z _ => ?_
          apply (sq_le_one_iff_abs_le_one _).mpr
          unfold a
          split
          · exact hU u z.1
          · norm_num
        _ = _ := by simp [Fintype.card_prod]
    calc
      _ = (𝔼 f : (Fin k × Fin n → Bool), |∑ z, sgn (f z) * a z| ^ r) := by
        refine Fintype.expect_equiv (Equiv.curry (Fin k) (Fin n) Bool).symm _ _ fun e => ?_
        exact congrArg (fun t : ℝ => |t| ^ r) (noise_flat (U u) S e)
      _ ≤ C * (∑ z, (a z)^2) ^ (r / 2) := (hK _ a).2
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => sq_nonneg _) ha (by positivity)) hC.le
  refine (noise_jensen (fun e => ‖X e‖) (fun e => norm_nonneg _) hq hqr).trans ?_
  refine Real.rpow_le_rpow (Finset.expect_nonneg fun e _ =>
    Real.rpow_nonneg (norm_nonneg _) _) ?_ (div_nonneg hq.le hr.le)
  calc
    _ ≤ (𝔼 e, ∑ u, |X e u| ^ r) := Finset.expect_le_expect fun e _ => noise_pi (X e) hr
    _ = ∑ u, 𝔼 e, |X e u| ^ r := Finset.expect_sum_comm _ _ _
    _ ≤ ∑ _u : ι, C * ((k : ℝ) * n) ^ (r / 2) := Finset.sum_le_sum fun u _ => hdir u
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Snowflake
