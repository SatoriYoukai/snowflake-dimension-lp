import Mathlib

open Matrix

namespace Snowflake

/-- For an approximate determinant maximizer, testing a single rank-one
perturbation with weight `1 / k` controls the inverse quadratic form. -/
theorem john_det_bound {k : ℕ} (hk : 0 < k) (A : Matrix (Fin k) (Fin k) ℝ)
    (ha : 0 < A.det) (z : Fin k → ℝ)
    (h : ∀ t : ℝ, 0 < t →
      ((1 + t)⁻¹ • (A + t • vecMulVec z z)).det ≤ (12 / 11 : ℝ) * A.det) :
    z ⬝ᵥ (A⁻¹ *ᵥ z) ≤ 2 * (k : ℝ) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let t := (k : ℝ)⁻¹
  have ht : 0 < t := inv_pos.mpr hk'
  have ht1 : 0 < 1 + t := by positivity
  have hf : A + t • vecMulVec z z = A * (1 + vecMulVec (A⁻¹ *ᵥ z) (t • z)) := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_vecMulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha.ne'), Matrix.one_mulVec,
      Matrix.vecMulVec_smul]
  have hd := h t ht
  rw [Matrix.det_smul, Fintype.card_fin, inv_pow, inv_mul_le_iff₀ (pow_pos ht1 k),
    hf, Matrix.det_mul, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    smul_dotProduct, smul_eq_mul, mul_comm A.det, ← mul_assoc ((1 + t) ^ k),
    mul_le_mul_iff_left₀ ha] at hd
  have hp : (1 + t) ^ k ≤ (11 / 4 : ℝ) := by
    calc
      (1 + t) ^ k ≤ Real.exp t ^ k :=
        pow_le_pow_left₀ ht1.le ((add_comm 1 t).le.trans (Real.add_one_le_exp t)) k
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul, show (k : ℝ) * t = 1 from mul_inv_cancel₀ hk'.ne']
      _ ≤ 11 / 4 := Real.exp_one_lt_d9.le.trans (by norm_num)
  apply (inv_mul_le_iff₀' hk').mp
  change t * (z ⬝ᵥ (A⁻¹ *ᵥ z)) ≤ 2
  linarith only [hd, hp]

end Snowflake
