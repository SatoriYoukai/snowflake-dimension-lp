import Snowflake.LowerStep
import Snowflake.LowerSmooth
import Snowflake.LowerScalar
import Snowflake.LowerKernel
import Snowflake.LowerTransfer

/-! A uniform local estimate for the averaged unit steps. -/

noncomputable section
namespace Snowflake
open Finset
open scoped BigOperators

/-- The loss in the scalar moment estimate, after taking a p-th root. -/
def localLoss (p C : ℝ) : ℝ := ((2 : ℝ)^p * (C+1)) ^ p⁻¹

theorem localLoss_pos {p C : ℝ} (hC : 0 < C) : 0 < localLoss p C := by
  unfold localLoss
  positivity

variable {k n N : ℕ} {U : Type} [Fintype U] {p C D : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

/-- Bound the shift relative to the average with its last column restored. -/
theorem lowerOrientation (hp : 2 < p) (hC : 0 < C) (hD : 0 ≤ D)
    (hN : N = 2^k) (hn : n = N^2) (z : Fin n)
    (a : U → ℝ) (ha : ∀ u, 0 ≤ a u) (hs : (∑ u, a u) = 1)
    (v : U → Fin k → ℝ) (hv : ∀ u i, |v u i| = 1)
    (hm : ∀ c : Fin k → ℝ, (∑ u, a u * |∑ i, v u i * c i| ^ p) ≤
       C * (∑ i, (c i)^2) ^ (p / 2))
    (f : (Fin k → ℝ) → Target p) (x : Fin k → ℝ)
    (hf : (𝔼 e : Bits k n, ‖f (x + walk univ e) - f x‖ ^ p) ≤ D^p) :
    (∑ u, a u * ‖(N : ℝ) • (walkAvg (univ.erase z) f (x + v u) -
      walkAvg (univ : Finset (Fin n)) f x)‖) ≤ localLoss p C * D := by
  let H := fun e : Bits k n => f (x + walk univ e) - f x
  let A := fun u (e : Bits k n) => linKernel N (v u) e
  have hlin := lowerScalar hp hC a ha hs v hm (stdWalk N) (stdWalk_orth hN hn) A
    (fun u => kernel_err hN hn (v u) (hv u))
  have ht := lowerTransfer hp a A hlin H
  have hmoment : (∑ u, a u * ‖lowerAvg (fun e => A u e • H e)‖ ^ p) ≤
      (localLoss p C * D)^p := by
    refine ht.trans ?_
    have hpos : 0 ≤ (2 : ℝ)^p * (C + 1) := by positivity
    rw [Real.mul_rpow (localLoss_pos (p := p) hC).le hD, localLoss,
      Real.rpow_inv_rpow hpos (show p ≠ 0 by linarith)]
    exact mul_le_mul_of_nonneg_left hf hpos
  have hmean := weightNorm hp a ha hs (fun u => lowerAvg (fun e => A u e • H e))
    (mul_nonneg (localLoss_pos (p := p) hC).le hD) hmoment
  have hid (u : U) : lowerAvg (fun e => A u e • H e) =
      (N : ℝ) • (walkAvg (univ.erase z) f (x + v u) -
        walkAvg (univ : Finset (Fin n)) f x) :=
    centeredWalk z (v u) (lowerShift z (v u) (hv u)) f x N
  simp only [hid] at hmean
  exact hmean

theorem lowerLocal (hp : 2 < p) (hC : 0 < C) (hD : 0 ≤ D)
    (hN : N = 2^k) (hn : n = N^2) (z : Fin n)
    (a : U → ℝ) (ha : ∀ u, 0 ≤ a u) (hs : (∑ u, a u) = 1)
    (v : U → Fin k → ℝ) (hv : ∀ u i, |v u i| = 1)
    (hm : ∀ c : Fin k → ℝ, (∑ u, a u * |∑ i, v u i * c i| ^ p) ≤
       C * (∑ i, (c i)^2) ^ (p / 2))
    (f : (Fin k → ℝ) → Target p) (x : Fin k → ℝ)
    (hf : (𝔼 e : Bits k n, ‖f (x + walk univ e) - f x‖ ^ p) ≤ D^p) :
    (∑ u, a u * ‖walkAvg (univ.erase z) f (x + v u) -
      walkAvg (univ.erase z) f (x - v u)‖) ≤ 2 * (localLoss p C * D) / (N : ℝ) := by
  have hpos : 0 < (N : ℝ) := by rw [hN]; positivity
  refine twoShifts a ha (fun u => walkAvg (univ.erase z) f (x + v u))
    (fun u => walkAvg (univ.erase z) f (x - v u))
    (walkAvg (univ : Finset (Fin n)) f x) hpos
    (lowerOrientation hp hC hD hN hn z a ha hs v hv hm f x hf) ?_
  have hv' (u : U) (i : Fin k) : |(-v u) i| = 1 := by
    rw [Pi.neg_apply, abs_neg, hv]
  have hm' (c : Fin k → ℝ) : (∑ u, a u * |∑ i, (-v u) i * c i| ^ p) ≤
      C * (∑ i, (c i)^2) ^ (p / 2) := by
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, abs_neg] using hm c
  simpa only [sub_eq_add_neg] using
    lowerOrientation hp hC hD hN hn z a ha hs (fun u => -v u) hv' hm' f x hf

end Snowflake
