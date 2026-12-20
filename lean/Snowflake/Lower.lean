import Snowflake.LowerLocal
import Snowflake.LowerDelta
import Snowflake.LowerTel
import Snowflake.LowerPullback
import Snowflake.LowerNoise
import Snowflake.LowerDirs
import Snowflake.LowerPowers

/-! The finite sign obstruction and the lower bound for the admissible exponent. -/

noncomputable section
namespace Snowflake
open Finset
open scoped BigOperators

/-- A long displacement in each direction is witnessed by its own coordinate.
The common error estimate for the two walks therefore suffices to bound it
from above, using the translation inequality on the shorter increments. -/
theorem lowerFinite {k n N : ℕ} {U : Type} [Fintype U]
    {w p C D : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hw : 0 < w) (hp : 2 < p) (hC : 0 < C) (hD : 0 ≤ D)
    (hN : N = 2^k) (hn : n = N^2)
    (a : U → ℝ) (ha : ∀ u, 0 ≤ a u) (hs : (∑ u, a u) = 1)
    (v : U → Fin k → ℝ) (hv : ∀ u i, |v u i| = 1)
    (hm : ∀ c : Fin k → ℝ, (∑ u, a u * |∑ i, v u i * c i| ^ p) ≤
       C * (∑ i, (c i)^2) ^ (p / 2))
    (f : (Fin k → ℝ) → Target p)
    (hl : ∀ x y, ‖evalDirs v (x-y)‖ ^ w ≤ ‖f x - f y‖)
    (hnoise : ∀ (S : Finset (Fin n)) (x : Fin k → ℝ),
      (𝔼 e : Bits k n, ‖f (x + walk S e) - f x‖ ^ p) ≤ D^p) :
    (2 * (N : ℝ) * k)^w ≤ (2 + 2 * localLoss p C) * D := by
  have hN' : 0 < (N : ℝ) := by rw [hN]; positivity
  have hn' : 0 < n := by rw [hn, hN]; positivity
  let z : Fin n := ⟨0, hn'⟩
  let S := univ.erase z
  let F := walkAvg S f
  have herr (x : Fin k → ℝ) : ‖F x - f x‖ ≤ D := by
    have ht := avgJensen hp hD (fun e : Bits k n => f (x + walk S e) - f x) (hnoise S x)
    rw [lowerAvg_sub_const] at ht
    exact ht
  have hlong (x : Fin k → ℝ) (u : U) :
      (2 * (N : ℝ) * k)^w - 2 * D ≤ ‖F (x + N • v u) - F (x - N • v u)‖ := by
    refine norm_sub_perturb _ _ _ _ (herr _) (herr _) ?_
    exact (Real.rpow_le_rpow (by positivity) (evalDirs_self v hv x u N) hw.le).trans (hl _ _)
  have hshort (x : Fin k → ℝ) :
      (∑ u, a u * ‖F (x + v u) - F (x - v u)‖) ≤
        2 * (localLoss p C * D) / (N : ℝ) :=
    lowerLocal hp hC hD hN hn z a ha hs v hv hm f x (hnoise univ x)
  have h := weighted_telescope F N a v _ _ ha hs hlong hshort
  rw [mul_div_cancel₀ _ hN'.ne'] at h
  linarith only [h]

/-- Every uniform bound on all finite-dimensional sources has exponent at
least half the snowflake exponent. The proof only uses finite averages on
the source and uses the entire real Lp space as the target. -/
theorem lower {w p β : ℝ} (hw : 0 < w) (_hw' : w < 1) (hp : 2 < p)
    (h : Admissible w p β) : w/2 ≤ β := by
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  obtain ⟨hb, _, A, hA, hemb⟩ := h
  obtain ⟨m, C, hC, hdirs⟩ := lowerDirs hp
  refine lowerPowers hw hp hb m ?_
  intro r hwr
  have hwp : 0 < w * p := mul_pos hw (by linarith)
  have hr : 0 < r := hwp.trans_le hwr
  obtain ⟨B, hB, hnoise⟩ := lower_noise r hr
  have hL : 0 < localLoss p C := localLoss_pos hC
  refine ⟨(2 + 2 * localLoss p C) * A, B, by positivity, hB, ?_⟩
  intro k hk
  let N : ℕ := 2^k
  let n : ℕ := N^2
  let T := ((k : ℝ)^m + 1) * B * ((k : ℝ) * n)^(r/2)
  have hT : 0 ≤ T := by unfold T; positivity
  let D := A * (k : ℝ)^β
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨U, inst, v, a, hcard, hv, ha, hs, hm⟩ := hdirs k hk
  obtain ⟨f, hf⟩ := lowerPullback hemb hw hb.le hA.le v
  have hcard' : (Fintype.card U : ℝ) ≤ (k : ℝ)^m + 1 := by exact_mod_cast hcard
  have hY (S : Finset (Fin n)) :
      (𝔼 e : Bits k n, ‖evalDirs v (walk S e)‖ ^ (w*p)) ≤ T ^ (w*p/r) := by
    have ht := hnoise (w*p) hwp hwr k n U v (fun u i => (hv u i).le) S
    refine ht.trans (Real.rpow_le_rpow (by positivity) ?_ (div_nonneg hwp.le hr.le))
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcard' hB.le) (by positivity)
  have hdelta (S : Finset (Fin n)) (x : Fin k → ℝ) :
      (𝔼 e : Bits k n, ‖f (x + walk S e) - f x‖ ^ p) ≤ (D * T ^ (w/r))^p :=
    deltaMoment hw hp hr hD hT f (fun y => ‖evalDirs v y‖) (fun _ => norm_nonneg _)
      (fun y z => (hf y z).2) (walk S) (hY S) x
  have hfinal := lowerFinite (N := N) hw hp hC
    (mul_nonneg hD (Real.rpow_nonneg hT (w/r))) rfl rfl a (fun u => (ha u).le) hs v hv hm f
    (fun x y => (hf x y).1) hdelta
  change (2 * (N : ℝ) * k)^w ≤ (2 + 2 * localLoss p C) * A * (k : ℝ)^β * T^(w/r)
  calc
    _ ≤ _ := hfinal
    _ = _ := by dsimp only [D]; ring

end Snowflake
