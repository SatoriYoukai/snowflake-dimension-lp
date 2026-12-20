import Mathlib

open Matrix


namespace Snowflake

universe u

/-- Take a determinant within a factor 12/11 of the supremum. Compactness
of the closure suffices, so the selected form is a finite convex combination. -/
theorem john_select {k : ℕ} (S : Set (Fin k → ℝ)) (hs : IsCompact S)
    (hex : ∃ A ∈ convexHull ℝ ((fun z => vecMulVec z z) '' S), 0 < A.det) :
    ∃ A ∈ convexHull ℝ ((fun z => vecMulVec z z) '' S), 0 < A.det ∧
      ∀ z ∈ S, ∀ t : ℝ, 0 < t →
        ((1 + t)⁻¹ • (A + t • vecMulVec z z)).det ≤ (12 / 11 : ℝ) * A.det := by
  let D := (fun z : Fin k → ℝ => vecMulVec z z) '' S
  let K := convexHull ℝ D
  have hd : IsCompact D := hs.image (continuous_id.matrix_vecMulVec continuous_id)
  have hc : IsCompact (closure K) := by
    -- Use the product metric in matrix coordinates.
    let D' : Set (Fin k → Fin k → ℝ) := D
    have hd' : IsCompact D' := hd
    have hb' : Bornology.IsBounded (convexHull ℝ D') := isBounded_convexHull.mpr hd'.isBounded
    exact hb'.isCompact_closure
  have hb : BddAbove (Matrix.det '' K) :=
    (hc.bddAbove_image continuous_id.matrix_det.continuousOn).mono
      (Set.image_mono subset_closure)
  obtain ⟨P, hp, hpos⟩ := hex
  have hmem : P.det ∈ Matrix.det '' K := ⟨P, hp, rfl⟩
  let d := sSup (Matrix.det '' K)
  have hdp : 0 < d := lt_csSup_of_lt hb hmem hpos
  have hlt : (11 / 12 : ℝ) * d < d := by linarith
  obtain ⟨_, ⟨A, ha, rfl⟩, hA⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem hmem) hlt
  refine ⟨A, ha, by linarith only [hA, hdp], ?_⟩
  intro z hz t ht
  have hz' : vecMulVec z z ∈ K := subset_convexHull ℝ D ⟨z, hz, rfl⟩
  have ht' : 0 < 1 + t := by positivity
  have htest : (1 + t)⁻¹ • (A + t • vecMulVec z z) ∈ K := by
    rw [smul_add, smul_smul]
    apply convex_convexHull ℝ D ha hz' (inv_pos.mpr ht').le (mul_nonneg (inv_pos.mpr ht').le ht.le)
    calc
      _ = (1 + t)⁻¹ * (1 + t) := by ring
      _ = 1 := inv_mul_cancel₀ ht'.ne'
  exact (le_csSup hb (Set.mem_image_of_mem Matrix.det htest)).trans
    (show d ≤ (12 / 11 : ℝ) * A.det by linarith only [hA])

/-- A finite convex combination of squares of dual functionals gives
Euclidean coordinates. The factor 2k is incorporated in their lengths. -/
theorem john_coordinates {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (b : X ≃ₗ[ℝ] (Fin k → ℝ)) (S : Set (Fin k → ℝ))
    (hb : ∀ z ∈ S, ∀ x : X, |z ⬝ᵥ b x| ≤ ‖x‖)
    (A : Matrix (Fin k) (Fin k) ℝ)
    (hm : A ∈ convexHull ℝ ((fun z => vecMulVec z z) '' S)) :
    ∃ (n : ℕ) (T : X → Fin n → ℝ),
      (∀ x : X, 0 ≤ b x ⬝ᵥ (A *ᵥ b x) ∧ b x ⬝ᵥ (A *ᵥ b x) ≤ ‖x‖ ^ 2) ∧
      ∀ x y : X, (∑ i, (T x i - T y i) ^ 2) =
        2 * (k : ℝ) * (b (x-y) ⬝ᵥ (A *ᵥ b (x-y))) := by
  obtain ⟨ι, _, w, B, hw, hw1, hB, hA⟩ := mem_convexHull_iff_exists_fintype.mp hm
  have hrep : ∀ i, ∃ z ∈ S, vecMulVec z z = B i := hB
  choose z hz heq using hrep
  have hq (u : Fin k → ℝ) : u ⬝ᵥ (A *ᵥ u) = ∑ i, w i * (z i ⬝ᵥ u) ^ 2 := by
    rw [← hA, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← heq i, smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec,
      vecMul_vecMulVec, smul_dotProduct, smul_eq_mul, dotProduct_comm u (z i), sq]
  let e := (Fintype.equivFin ι).symm
  let T (x : X) (i : ι) := Real.sqrt (2 * (k : ℝ) * w i) * (z i ⬝ᵥ b x)
  refine ⟨Fintype.card ι, fun x j => T x (e j), ?_, ?_⟩
  · intro x
    rw [hq]
    refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _), ?_⟩
    calc
      _ ≤ ∑ i, w i * ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
        exact sq_le_sq.mpr ((hb _ (hz i) x).trans (le_abs_self _))
      _ = ‖x‖ ^ 2 := by rw [← Finset.sum_mul, hw1, one_mul]
  · intro x y
    calc
      _ = ∑ i, (T x i - T y i) ^ 2 := e.sum_comp (fun i => (T x i - T y i) ^ 2)
      _ = _ := by
        rw [hq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [T]
        have hi : 0 ≤ 2 * (k : ℝ) * w i := mul_nonneg (by positivity) (hw i)
        rw [← mul_sub, mul_pow, Real.sq_sqrt hi, map_sub, dotProduct_sub, mul_assoc (2 * (k : ℝ)) (w i)]

end Snowflake
