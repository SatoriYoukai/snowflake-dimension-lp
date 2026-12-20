import Snowflake.RadDefs

open scoped BigOperators

namespace Snowflake

/-- Exponential moment of a Rademacher sum with unit Euclidean coefficients. -/
theorem rad_exp {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (ha : ∑ i, (a i)^2 = 1) :
    (𝔼 e : (ι → Bool), Real.exp (∑ i, sgn (e i) * a i)) ≤ Real.exp 1 := by
  calc
    _ = ∏ i, Real.cosh (a i) := by
      rw [Fintype.expect_eq_sum_div_card]
      simp only [Real.exp_sum]
      rw [← Fintype.prod_sum (κ := fun _ : ι => Bool)
        (fun i b => Real.exp (sgn b * a i))]
      simp only [Fintype.sum_bool, sgn_true, sgn_false, one_mul, neg_one_mul,
        Real.cosh_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ ∏ i, Real.exp ((a i)^2 / 2) :=
      Finset.prod_le_prod (fun i _ => (Real.cosh_pos (a i)).le)
        (fun i _ => Real.cosh_le_exp_half_sq (a i))
    _ = Real.exp (1 / 2) := by rw [← Real.exp_sum, ← Finset.sum_div, ha]
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)

end Snowflake
