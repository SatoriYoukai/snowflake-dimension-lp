import Snowflake.JohnCS
import Snowflake.JohnDet
import Snowflake.JohnDual
import Snowflake.JohnHull

namespace Snowflake

universe u

/-- A finite Euclidean realization of a real normed space, with distortion
at most the square root of twice the dimension. -/
theorem john_embedding (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (hk : 0 < Module.finrank ℝ X) :
    ∃ (n : ℕ) (T : X → Fin n → ℝ), ∀ x y : X,
      ‖x-y‖ ^ 2 ≤ ∑ i, (T x i - T y i) ^ 2 ∧
      (∑ i, (T x i - T y i) ^ 2) ≤ (2 * (Module.finrank ℝ X : ℝ)) * ‖x-y‖ ^ 2 := by
  let b := (Module.finBasis ℝ X).equivFun
  obtain ⟨S, hs, hb, hnorm, hex⟩ := john_dual hk b
  obtain ⟨A, hm, ha, htest⟩ := john_select S hs hex
  obtain ⟨n, T, hq, hT⟩ := john_coordinates b S hb A hm
  refine ⟨n, T, fun x y => ?_⟩
  rw [hT]
  obtain ⟨z, hz, he⟩ := hnorm (x-y)
  have hcs := john_cs S A hm ha (b (x-y)) z
  rw [he] at hcs
  exact ⟨hcs.trans (mul_le_mul_of_nonneg_right
    (john_det_bound hk A ha z (htest z hz)) (hq (x-y)).1),
    mul_le_mul_of_nonneg_left (hq (x-y)).2 (by positivity)⟩

end Snowflake
