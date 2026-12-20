import Mathlib

namespace Snowflake

open Matrix

/-- Cauchy–Schwarz for a nonsingular convex combination of real rank-one forms. -/
theorem john_cs {k : ℕ} (S : Set (Fin k → ℝ)) (A : Matrix (Fin k) (Fin k) ℝ)
    (hm : A ∈ convexHull ℝ ((fun z => vecMulVec z z) '' S)) (ha : 0 < A.det)
    (x z : Fin k → ℝ) :
    (z ⬝ᵥ x) ^ 2 ≤ (z ⬝ᵥ (A⁻¹ *ᵥ z)) * (x ⬝ᵥ (A *ᵥ x)) := by
  have hconv : Convex ℝ {B : Matrix (Fin k) (Fin k) ℝ | B.PosSemidef} := by
    apply convex_iff_add_mem.mpr
    intro B hB C hC a b ha₀ hb₀ _
    exact (Matrix.PosSemidef.smul (show B.PosSemidef from hB) ha₀).add
      (Matrix.PosSemidef.smul (show C.PosSemidef from hC) hb₀)
  have hpsd : A.PosSemidef := by
    refine convexHull_min ?_ hconv hm
    rintro _ ⟨w, _, rfl⟩
    change (vecMulVec w w).PosSemidef
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star w
  let y := A⁻¹ *ᵥ z
  have hy : A *ᵥ y = z := by
    change A *ᵥ (A⁻¹ *ᵥ z) = z
    rw [mulVec_mulVec, A.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ha.ne'), one_mulVec]
  have hsymm : A.IsSymm := isHermitian_iff_isSymm.mp hpsd.isHermitian
  have hcross : y ⬝ᵥ (A *ᵥ x) = z ⬝ᵥ x := by
    calc
      y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
        simpa only [hsymm.eq] using dotProduct_transpose_mulVec A y x
      _ = z ⬝ᵥ x := by rw [hy, dotProduct_comm]
  -- The quadratic form along `x + t • y` has nonpositive discriminant.
  have hdisc : discrim (z ⬝ᵥ y) (2 * (z ⬝ᵥ x)) (x ⬝ᵥ (A *ᵥ x)) ≤ 0 := by
    apply discrim_le_zero
    intro t
    calc
      0 ≤ (x + t • y) ⬝ᵥ (A *ᵥ (x + t • y)) := by
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (x + t • y)
      _ = (z ⬝ᵥ y) * (t * t) + (2 * (z ⬝ᵥ x)) * t + (x ⬝ᵥ (A *ᵥ x)) := by
        simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul, hcross, hy, dotProduct_comm x z, dotProduct_comm y z]
        ring
  change (z ⬝ᵥ x) ^ 2 ≤ (z ⬝ᵥ y) * (x ⬝ᵥ (A *ᵥ x))
  unfold discrim at hdisc
  nlinarith only [hdisc]

end Snowflake
