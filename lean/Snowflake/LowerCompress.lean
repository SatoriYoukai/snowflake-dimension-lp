import Snowflake.RadDefs

/-! Compress a full Rademacher cube in the space of ordered monomials.
The same weighted family then works for every linear functional. -/

open scoped BigOperators

namespace Snowflake

private theorem contract_sum {I J : Type} [Fintype I] [Fintype J]
    (w : I → ℝ) (z : I → J → ℝ) (b : J → ℝ) :
    (∑ j, (∑ i, w i • z i) j * b j) = ∑ i, w i * (∑ j, z i j * b j) := by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

/-- Carathéodory applied to all ordered sign monomials of degree `m`.
No injectivity of the tensor parametrization is required. -/
theorem lowerCompress (k m : ℕ) (he : Even m) :
    ∃ (U : Type) (_ : Fintype U) (v : U → Fin k → ℝ) (a : U → ℝ),
      Fintype.card U ≤ k ^ m + 1 ∧ (∀ u i, |v u i| = 1) ∧ (∀ u, 0 < a u) ∧
      (∑ u, a u) = 1 ∧ ∀ c : Fin k → ℝ,
      (∑ u, a u * |∑ i, v u i * c i| ^ (m : ℝ)) =
        𝔼 e : (Fin k → Bool), |∑ i, sgn (e i) * c i| ^ (m : ℝ) := by
  classical
  let T : (Fin k → Bool) → (Fin m → Fin k) → ℝ :=
    fun e j => ∏ r, sgn (e (j r))
  let w : (Fin k → Bool) → ℝ := fun _ => (Fintype.card (Fin k → Bool) : ℝ)⁻¹
  have hn : (Fintype.card (Fin k → Bool) : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hw : (∑ e, w e) = 1 := by
    change (∑ _e : Fin k → Bool, (Fintype.card (Fin k → Bool) : ℝ)⁻¹) = 1
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn]
  have hbar : (∑ e, w e • T e) ∈ convexHull ℝ (Set.range T) := by
    refine (convex_convexHull ℝ _).sum_mem ?_ hw ?_
    · intro e _
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact fun e _ => subset_convexHull ℝ _ (Set.mem_range_self (f := T) e)
  obtain ⟨U, inst, z, a, hz, hi, ha, hs, hsum⟩ :=
    eq_pos_convex_span_of_mem_convexHull hbar
  have hpre : ∀ u, ∃ e, T e = z u := fun u => hz ⟨u, rfl⟩
  choose u hu using hpre
  refine ⟨U, inst, fun s i => sgn (u s i), a, ?_, fun _ _ => abs_sgn _, ha, hs, ?_⟩
  · calc
      Fintype.card U ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z)) + 1 :=
        hi.card_le_finrank_succ
      _ ≤ Module.finrank ℝ ((Fin m → Fin k) → ℝ) + 1 :=
        Nat.add_le_add_right (Submodule.finrank_le _) _
      _ = k ^ m + 1 := by rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin]
  · intro c
    let b : (Fin m → Fin k) → ℝ := fun j => ∏ r, c (j r)
    have rep (e : Fin k → Bool) :
        (∑ j, T e j * b j) = |∑ i, sgn (e i) * c i| ^ (m : ℝ) := by
      rw [Real.rpow_natCast, he.pow_abs, Fintype.sum_pow]
      simp only [Finset.prod_mul_distrib, T, b]
    have hc := congrArg (fun x : (Fin m → Fin k) → ℝ => ∑ j, x j * b j) hsum
    simp only [contract_sum, ← hu, rep] at hc
    rw [hc, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Weighted power mean with the variance scale kept explicit. -/
theorem lowerDirMoment {U : Type} [Fintype U] {a : U → ℝ} (ha : ∀ u, 0 < a u)
    (hs : ∑ u, a u = 1) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (x : U → ℝ) {C S : ℝ} (hC : 0 < C) (hS : 0 ≤ S)
    (h : ∑ u, a u * |x u| ^ q ≤ C * S ^ (q / 2)) :
    ∑ u, a u * |x u| ^ p ≤ C ^ (p / q) * S ^ (p / 2) := by
  have hq := hp.trans_le hpq
  have h0 := (div_pos hp hq).le
  have h1 := (div_le_one hq).mpr hpq
  have hj := (Real.concaveOn_rpow h0 h1).le_map_sum (p := fun u => |x u| ^ q)
    (fun u _ => (ha u).le) hs (fun u _ => Real.rpow_nonneg (abs_nonneg _) _)
  simp only [smul_eq_mul, ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq.ne'] at hj
  refine hj.trans ((Real.rpow_le_rpow (Finset.sum_nonneg fun u _ =>
    mul_nonneg (ha u).le (Real.rpow_nonneg (abs_nonneg _) _)) h h0).trans_eq ?_)
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hS _), ← Real.rpow_mul hS,
    show q / 2 * (p / q) = p / 2 by field_simp]

end Snowflake
