import Snowflake.LowerDefs

noncomputable section
namespace Snowflake

/-- A uniform dimension estimate on normed spaces pulls back along a linear map.
Only the dimension of its range matters, and injectivity is unnecessary. -/
theorem HasBound.pullback {w p β A : ℝ} (h : HasBound.{0} w p β A)
    (hw : 0 < w) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    {k : ℕ} {U : Type} [Fintype U]
    (ev : (Fin k → ℝ) →ₗ[ℝ] (U → ℝ)) :
    ∃ f : (Fin k → ℝ) → Target p, ∀ x y,
      ‖ev (x-y)‖ ^ w ≤ ‖f x - f y‖ ∧
      ‖f x - f y‖ ≤ A * (k : ℝ) ^ β * ‖ev (x-y)‖ ^ w := by
  classical
  by_cases hn : ∃ x, ev x ≠ 0
  · obtain ⟨z, hz⟩ := hn
    have hpos : 0 < Module.finrank ℝ (LinearMap.range ev) := by
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      exact ⟨ev.rangeRestrict z, fun hzero => hz (congrArg Subtype.val hzero)⟩
    have hdim : Module.finrank ℝ (LinearMap.range ev) ≤ k := by
      simpa only [Module.finrank_fin_fun] using ev.finrank_range_le
    have hdimR : (Module.finrank ℝ (LinearMap.range ev) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast hdim
    obtain ⟨g, hg⟩ := h (LinearMap.range ev) hpos
    refine ⟨fun z => g (ev.rangeRestrict z), ?_⟩
    intro x y
    have heq : ‖ev.rangeRestrict x - ev.rangeRestrict y‖ = ‖ev (x-y)‖ := by
      rw [← map_sub]
      rfl
    have hxy := hg (ev.rangeRestrict x) (ev.rangeRestrict y)
    rw [heq] at hxy
    exact ⟨hxy.1, hxy.2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hdimR hβ) hA)
      (Real.rpow_nonneg (norm_nonneg _) _))⟩
  · push Not at hn
    refine ⟨fun _ => 0, ?_⟩
    intro x y
    simp [hn, Real.zero_rpow hw.ne']

/-- Apply the dimension bound to the span of the evaluations of the directions. -/
theorem lowerPullback {w p β A : ℝ} (h : HasBound.{0} w p β A)
    (hw : 0 < w) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    {k : ℕ} {U : Type} [Fintype U]
    (v : U → Fin k → ℝ) :
    ∃ f : (Fin k → ℝ) → Target p, ∀ x y,
      ‖evalDirs v (x-y)‖ ^ w ≤ ‖f x - f y‖ ∧
      ‖f x - f y‖ ≤ A * (k : ℝ) ^ β * ‖evalDirs v (x-y)‖ ^ w := by
  let ev : (Fin k → ℝ) →ₗ[ℝ] (U → ℝ) :=
    { toFun := evalDirs v
      map_add' := by
        intro x y
        funext u
        simp only [evalDirs, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext u
        simp only [evalDirs, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring }
  exact HasBound.pullback h hw hβ hA ev

/-- The evaluation against the direction itself witnesses a long displacement. -/
theorem evalDirs_self {k : ℕ} {U : Type} [Fintype U]
    (v : U → Fin k → ℝ) (hv : ∀ u i, |v u i| = 1)
    (x : Fin k → ℝ) (u : U) (N : ℕ) :
    2 * (N : ℝ) * k ≤ ‖evalDirs v ((x + N • v u) - (x - N • v u))‖ := by
  let z := (x + N • v u) - (x - N • v u)
  have he : evalDirs v z u = 2 * (N : ℝ) * k := by
    unfold evalDirs
    calc
      _ = ∑ _i : Fin k, 2 * (N : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        have hs : v u i ^ 2 = 1 := by rw [← sq_abs, hv, one_pow]
        simp only [z, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul]
        calc
          _ = 2 * (N : ℝ) * (v u i)^2 := by ring
          _ = _ := by rw [hs, mul_one]
      _ = _ := by simp [nsmul_eq_mul, mul_comm]
  calc
    _ = evalDirs v z u := he.symm
    _ ≤ |evalDirs v z u| := le_abs_self _
    _ ≤ ‖evalDirs v z‖ := by
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm (evalDirs v z) u

end Snowflake
