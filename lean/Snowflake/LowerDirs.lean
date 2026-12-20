import Snowflake.LowerCompress
import Snowflake.Rad

/-! A polynomial-sized list of sign directions with a dimension-free
upper Khintchine estimate, uniform over all coefficient vectors. -/

open scoped BigOperators

namespace Snowflake

theorem lowerDirs {p : ℝ} (hp : 2 < p) :
    ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ (k : ℕ), 0 < k →
      ∃ (U : Type) (_ : Fintype U) (v : U → Fin k → ℝ) (a : U → ℝ),
        Fintype.card U ≤ k ^ m + 1 ∧ (∀ u i, |v u i| = 1) ∧
        (∀ u, 0 < a u) ∧ (∑ u, a u) = 1 ∧ ∀ c : Fin k → ℝ,
        (∑ u, a u * |∑ i, v u i * c i| ^ p) ≤ C * (∑ i, (c i)^2) ^ (p / 2) := by
  obtain ⟨n, hn⟩ := exists_nat_gt p
  let m := n + n
  have hp0 : 0 < p := by linarith
  have hm : p ≤ (m : ℝ) := by
    rw [show m = n + n from rfl, Nat.cast_add]
    linarith
  obtain ⟨_, C, _, hC, hK⟩ := khintchine (m : ℝ) (hp0.trans_le hm)
  refine ⟨m, C ^ (p / (m : ℝ)), Real.rpow_pos_of_pos hC _, ?_⟩
  intro k _
  obtain ⟨U, inst, v, a, hcard, hv, ha, hs, hmoment⟩ := lowerCompress k m ⟨n, rfl⟩
  refine ⟨U, inst, v, a, hcard, hv, ha, hs, ?_⟩
  intro c
  refine lowerDirMoment ha hs hp0 hm (fun u => ∑ i, v u i * c i) hC
    (Finset.sum_nonneg fun i _ => sq_nonneg (c i)) ?_
  exact (hmoment c).trans_le (hK (Fin k) c).2

end Snowflake
