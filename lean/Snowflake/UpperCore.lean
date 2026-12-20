import Snowflake.Basic
import Snowflake.RadDefs
import Snowflake.UpperAlgebra

/-! Assemble the four ingredients through their quantitative interfaces. -/

namespace Snowflake
open scoped BigOperators

theorem upper_core.{u} (w p : ℝ) (hw : 0 < w) (hp : 2 < p)
    (hJohn : ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      0 < Module.finrank ℝ X → ∃ (n : ℕ) (T : X → Fin n → ℝ), ∀ x y : X,
        ‖x-y‖^2 ≤ ∑ i, (T x i - T y i)^2 ∧
        (∑ i, (T x i - T y i)^2) ≤ (2 * (Module.finrank ℝ X : ℝ))*‖x-y‖^2)
    (hSigns : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ℝ),
        c * (∑ i, (a i)^2)^(w*p/2) ≤ (𝔼 e : (ι → Bool), |∑ i, sgn (e i) * a i|^(w*p)) ∧
        (𝔼 e : (ι → Bool), |∑ i, sgn (e i) * a i|^(w*p)) ≤ C * (∑ i, (a i)^2)^(w*p/2))
    (hCurve : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ g : ℝ → (ℤ × Bool) → ℝ, g 0 = 0 ∧
      ∀ x y : ℝ, Summable (fun i => |g x i - g y i| ^ p) ∧
        a * |x-y| ^ (w*p) ≤ ∑' i, |g x i - g y i| ^ p ∧
        (∑' i, |g x i - g y i| ^ p) ≤ b * |x-y| ^ (w*p))
    (hBridge : ∀ (ι : Type) [Countable ι], ∃ j : (ι → ℝ) → Target p,
      ∀ a b : ι → ℝ, Summable (fun i => |a i| ^ p) → Summable (fun i => |b i| ^ p) →
        Summable (fun i => |a i - b i| ^ p) → ‖j a - j b‖ ^ p = ∑' i, |a i - b i| ^ p) :
    ∃ A : ℝ, 0 < A ∧ HasBound.{u} w p (w/2) A := by
  have hp0 : 0 < p := by linarith
  let _ : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (show 1 ≤ p by linarith)⟩
  obtain ⟨c, C, hc, hC, hK⟩ := hSigns
  obtain ⟨a, b, ha, hb, g, hg0, hg⟩ := hCurve
  refine ⟨((b*C)/(a*c))^p⁻¹ * (2:ℝ)^(w/2), by positivity, ?_⟩
  intro X _ _ _ hk
  obtain ⟨n, T, hT⟩ := hJohn X hk
  let m : ℝ := Fintype.card (Fin n → Bool)
  have hm : 0 < m := by
    unfold m
    exact_mod_cast (Fintype.card_pos (α := Fin n → Bool))
  let proj (x : X) (e : Fin n → Bool) := ∑ i, sgn (e i) * T x i
  let bundle (x : X) (r : (Fin n → Bool) × (ℤ × Bool)) := g (proj x r.1) r.2
  have hBundle (x : X) : Summable (fun r => |bundle x r| ^ p) := by
    have hs := (upper_blocks hg (proj x) (fun _ => 0)).1
    simpa only [bundle, hg0, Pi.zero_apply, sub_zero] using hs
  obtain ⟨j, hj⟩ := hBridge ((Fin n → Bool) × (ℤ × Bool))
  let z := (a*c*m)^p⁻¹
  have hz : 0 < z := by unfold z; positivity
  refine ⟨fun x => z⁻¹ • j (bundle x), ?_⟩
  intro x y
  have hB := upper_blocks hg (proj x) (proj y)
  have hE := hj (bundle x) (bundle y) (hBundle x) (hBundle y) hB.1
  have hKxy := hK (Fin n) (fun i => T x i - T y i)
  simp only [mul_sub, Finset.sum_sub_distrib] at hKxy
  have hD : a*c*m * (∑ i, (T x i - T y i)^2)^(w*p/2) ≤
      ‖j (bundle x) - j (bundle y)‖^p ∧
      ‖j (bundle x) - j (bundle y)‖^p ≤ b*C*m * (∑ i, (T x i - T y i)^2)^(w*p/2) := by
    rw [hE]
    exact upper_combine ha.le hb.le hm.le hKxy hB.2
  have hk' : 0 < (Module.finrank ℝ X : ℝ) := by exact_mod_cast hk
  dsimp only
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hz), inv_mul_eq_div]
  exact upper_rescale hw hp0 (mul_pos ha hc) (mul_pos hb hC) hm hk' (norm_nonneg _)
    (norm_nonneg _) (hT x y) hD

end Snowflake
