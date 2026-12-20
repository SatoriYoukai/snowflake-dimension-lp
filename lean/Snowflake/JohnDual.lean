import Mathlib

open Matrix

namespace Snowflake

universe u

/-- In coordinates the closed dual unit ball is compact, norms every vector,
and contains enough coordinate functionals to give a nonsingular second moment. -/
theorem john_dual {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {k : ℕ} (hk : 0 < k) (b : X ≃ₗ[ℝ] (Fin k → ℝ)) :
    ∃ S : Set (Fin k → ℝ), IsCompact S ∧
      (∀ z ∈ S, ∀ x : X, |z ⬝ᵥ b x| ≤ ‖x‖) ∧
      (∀ x : X, ∃ z ∈ S, z ⬝ᵥ b x = ‖x‖) ∧
      (∃ A ∈ convexHull ℝ ((fun z => vecMulVec z z) '' S), 0 < A.det) := by
  let S : Set (Fin k → ℝ) := {z | ∀ x : X, |z ⬝ᵥ b x| ≤ ‖x‖}
  refine ⟨S, ?_, fun _ hz => hz, ?_, ?_⟩
  · apply Metric.isCompact_iff_isClosed_bounded.mpr
    constructor
    · unfold S
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x =>
        isClosed_le (continuous_id.dotProduct continuous_const).abs continuous_const
    · obtain ⟨D, hD, hbound⟩ := b.symm.toContinuousLinearEquiv.toContinuousLinearMap.bound
      refine isBounded_iff_forall_norm_le.mpr ⟨D, fun z hz => ?_⟩
      apply (pi_norm_le_iff_of_nonneg hD.le).mpr
      intro i
      let e : Fin k → ℝ := Pi.single i 1
      have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
      have h : ‖b.symm e‖ ≤ D * ‖e‖ := hbound e
      have hz' := hz (b.symm e)
      rw [LinearEquiv.apply_symm_apply, dotProduct_single_one] at hz'
      rw [he, mul_one] at h
      rw [Real.norm_eq_abs]
      exact hz'.trans h
  · intro x
    obtain ⟨f, hf, hfx⟩ := exists_dual_vector'' ℝ x
    let z : Fin k → ℝ := fun i => f (b.symm (Pi.single i 1))
    have hz (y : X) : z ⬝ᵥ b y = f y := by
      have hy : ∑ i, b y i • (Pi.single i 1 : Fin k → ℝ) = b y := by
        simp only [← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
      calc
        z ⬝ᵥ b y = b y ⬝ᵥ z := dotProduct_comm _ _
        _ = f (b.symm (∑ i, b y i • (Pi.single i 1 : Fin k → ℝ))) := by
          simp only [map_sum, map_smul, smul_eq_mul, dotProduct, z]
        _ = f y := by rw [hy, LinearEquiv.symm_apply_apply]
    refine ⟨z, ?_, (hz x).trans hfx⟩
    intro y
    rw [hz, ← Real.norm_eq_abs]
    exact (f.le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) hf)
  · obtain ⟨C, hC, hbound⟩ := b.toContinuousLinearEquiv.toContinuousLinearMap.bound
    let v : Fin k → Fin k → ℝ := fun i => Pi.single i C⁻¹
    have hv (i : Fin k) : v i ∈ S := by
      intro x
      rw [show v i = Pi.single i C⁻¹ from rfl, single_dotProduct, abs_mul,
        abs_of_pos (inv_pos.mpr hC), inv_mul_le_iff₀ hC, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (b x) i).trans (hbound x)
    have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
    let A := ∑ i, (k : ℝ)⁻¹ • vecMulVec (v i) (v i)
    refine ⟨A, ?_, ?_⟩
    · refine (convex_convexHull ℝ _).sum_mem (t := Finset.univ)
        (w := fun _ : Fin k => (k : ℝ)⁻¹) (z := fun i => vecMulVec (v i) (v i))
        (fun _ _ => (inv_pos.mpr hk').le) ?_ ?_
      · simp [nsmul_eq_mul, hk'.ne']
      · exact fun i _ => subset_convexHull ℝ _ ⟨v i, hv i, rfl⟩
    · have hA : A = diagonal (fun _ : Fin k => (k : ℝ)⁻¹ * (C⁻¹ * C⁻¹)) := by
        ext i j
        unfold A
        rw [Matrix.sum_apply, Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst j
            simp [v, vecMulVec_apply]
          · simp [v, vecMulVec_apply, hij]
        · intro l _ hli
          simp [v, vecMulVec_apply, hli.symm]
        · simp
      rw [hA, Matrix.det_diagonal]
      exact Finset.prod_pos fun _ _ => by positivity

end Snowflake
