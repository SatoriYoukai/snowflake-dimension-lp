import Snowflake.LowerDefs

/-! Centering the likelihood ratio and comparing the two shifted averages. -/

noncomputable section
namespace Snowflake
open Finset

section
variable {E W : Type} [Fintype E] [AddCommGroup W] [Module ℝ W]

theorem lowerAvg_sub (f g : E → W) :
    lowerAvg (fun e => f e - g e) = lowerAvg f - lowerAvg g := by
  simp only [lowerAvg, Finset.sum_sub_distrib, smul_sub]

theorem lowerAvg_sub_const [Nonempty E] (f : E → W) (z : W) :
    lowerAvg (fun e => f e - z) = lowerAvg f - z := by
  rw [lowerAvg_sub f (fun _ => z)]
  have hn : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : lowerAvg (fun _ : E => z) = z := by
    rw [lowerAvg, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
      inv_smul_smul₀ hn]
  rw [hc]

theorem lowerAvg_smul (t : ℝ) (f : E → W) :
    lowerAvg (fun e => t • f e) = t • lowerAvg f := by
  unfold lowerAvg
  rw [← Finset.smul_sum, smul_comm]

end

variable {k n N : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Average over the row sums of the selected columns. -/
def walkAvg (S : Finset (Fin n)) (f : (Fin k → ℝ) → W) (x : Fin k → ℝ) : W :=
  lowerAvg (fun e : Bits k n => f (x + walk S e))

/-- Use the conditional law on the *centered* increment. This removes the
constant coefficient, even though no bounds are imposed on the base value. -/
theorem centeredWalk (z : Fin n) (v : Fin k → ℝ)
    (hc : ∀ g : (Fin k → ℝ) → W,
      lowerAvg (fun e : Bits k n => g (walk (univ.erase z) e + v)) =
      lowerAvg (fun e : Bits k n => kernel v e • g (walk univ e)))
    (f : (Fin k → ℝ) → W) (x : Fin k → ℝ) (N : ℕ) :
    lowerAvg (fun e : Bits k n => linKernel N v e • (f (x + walk univ e) - f x)) =
      (N : ℝ) • (walkAvg (univ.erase z) f (x + v) - walkAvg (univ : Finset (Fin n)) f x) := by
  let h := fun e : Bits k n => f (x + walk univ e) - f x
  have hshift : lowerAvg (fun e => kernel v e • h e) =
      walkAvg (univ.erase z) f (x + v) - f x := by
    have ht := hc (fun y => f (x + y) - f x)
    have he (e : Bits k n) : x + (walk (univ.erase z) e + v) =
        (x + v) + walk (univ.erase z) e := by abel
    simp only [he, lowerAvg_sub_const] at ht
    exact ht.symm
  have hm : lowerAvg h = walkAvg (univ : Finset (Fin n)) f x - f x :=
    lowerAvg_sub_const (fun e : Bits k n => f (x + walk univ e)) (f x)
  calc
    _ = lowerAvg (fun e => (N : ℝ) • (kernel v e • h e - h e)) := by
      apply congrArg lowerAvg
      funext e
      rw [linKernel, mul_smul, sub_smul, one_smul]
    _ = _ := by
      rw [lowerAvg_smul, lowerAvg_sub (fun e => kernel v e • h e) h, hshift, hm,
        sub_sub_sub_cancel_right]

omit [NormedSpace ℝ W] in
theorem norm_sub_via (x y z : W) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  simpa only [dist_eq_norm] using dist_triangle x y z

omit [NormedSpace ℝ W] in
theorem norm_sub_perturb (x y x' y' : W) {D L : ℝ}
    (hx : ‖x' - x‖ ≤ D) (hy : ‖y' - y‖ ≤ D) (hl : L ≤ ‖x - y‖) :
    L - 2 * D ≤ ‖x' - y'‖ := by
  rw [norm_sub_rev] at hx
  linarith only [hx, hy, hl, norm_sub_via x x' y, norm_sub_via x' y' y]

/-- Sum both orientations before using the bound on unit increments. -/
theorem twoShifts {U : Type} [Fintype U] {D : ℝ} (a : U → ℝ)
    (ha : ∀ u, 0 ≤ a u) (X Y : U → W) (Z : W) (hN : 0 < (N : ℝ))
    (hx : (∑ u, a u * ‖(N : ℝ) • (X u - Z)‖) ≤ D)
    (hy : (∑ u, a u * ‖(N : ℝ) • (Y u - Z)‖) ≤ D) :
    (∑ u, a u * ‖X u - Y u‖) ≤ 2 * D / (N : ℝ) := by
  apply (le_div_iff₀ hN).2
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ u, (a u * ‖(N : ℝ) • (X u - Z)‖ + a u * ‖(N : ℝ) • (Y u - Z)‖) := by
      refine Finset.sum_le_sum fun u _ => ?_
      have h := norm_sub_via (X u) Z (Y u)
      rw [norm_sub_rev Z (Y u)] at h
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
      calc
        _ ≤ a u * (‖X u - Z‖ + ‖Y u - Z‖) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (ha u)) hN.le
        _ = _ := by ring
    _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith only [hx, hy]

end Snowflake
