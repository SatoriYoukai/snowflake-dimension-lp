import Snowflake.RadDefs

open scoped BigOperators

namespace Snowflake

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Flip the first coordinate in a mixed product. -/
private theorem rad_mixed (i j : ι) (hij : i ≠ j) (x y : ℝ) :
    (𝔼 e : (ι → Bool), (sgn (e i) * x) * (sgn (e j) * y)) = 0 := by
  let τ : (ι → Bool) → (ι → Bool) := fun e k => if k = i then !(e k) else e k
  have hτ : Function.Involutive τ := by
    intro e
    funext k
    by_cases hk : k = i <;> simp [τ, hk]
  let F : (ι → Bool) → ℝ := fun e => (sgn (e i) * x) * (sgn (e j) * y)
  have hs (e : ι → Bool) : F e = -(F (τ e)) := by
    have hn : sgn (!(e i)) = -sgn (e i) := by cases e i <;> simp
    simp [F, τ, hij.symm, hn]
  have h := Fintype.expect_bijective τ hτ.bijective F (fun e => -(F e)) hs
  rw [Finset.expect_neg_distrib] at h
  change (𝔼 e, F e) = 0
  linarith only [h]

/-- Exact second moment, including the empty family. -/
theorem rad_sq (a : ι → ℝ) :
    (𝔼 e : (ι → Bool), (∑ i, sgn (e i) * a i)^2) = ∑ i, (a i)^2 := by
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp_rw [← sq, mul_pow, sgn_sq, one_mul]
    rw [Fintype.expect_const]
  · intro j _ hji
    exact rad_mixed i j (Ne.symm hji) (a i) (a j)
  · simp

end Snowflake
