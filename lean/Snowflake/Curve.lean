import Snowflake.CurveTrig
import Snowflake.CurveMajor

/-! A scalar snowflake parametrization by countably many dyadic circles.
After translation of the integer index only pairs in a fixed annulus are needed. -/

noncomputable section

namespace Snowflake

private def circleCurve (w x : ℝ) (i : ℤ × Bool) : ℝ :=
  ((2 : ℝ) ^ i.1) ^ w * trigCoord (x / (2 : ℝ) ^ i.1) i.2

private def circleEnergy (w p x y : ℝ) (i : ℤ × Bool) : ℝ :=
  |circleCurve w x i - circleCurve w y i| ^ p

private lemma circle_nonneg (w p x y : ℝ) (i : ℤ × Bool) :
    0 ≤ circleEnergy w p x y i :=
  Real.rpow_nonneg (abs_nonneg _) _

private lemma circle_le_major (w p x y : ℝ) (hp : 0 < p) (hxy : |x-y| ≤ 2)
    (i : ℤ × Bool) : circleEnergy w p x y i ≤ curveMajor w p i := by
  have hz : 0 < (2 : ℝ) ^ i.1 := by positivity
  unfold circleEnergy circleCurve curveMajor
  rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hz w)]
  refine Real.rpow_le_rpow (by positivity) ?_ hp.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_min (trig_bound _ _ _) ((trig_lip _ _ _).trans ?_)
  rw [← sub_div, abs_div, abs_of_pos hz]
  exact div_le_div_of_nonneg_right hxy hz.le

private def shiftScale (j : ℤ) : (ℤ × Bool) ≃ (ℤ × Bool) :=
  Equiv.prodCongr (Equiv.addLeft j) (Equiv.refl Bool)

private lemma circle_shift (w x : ℝ) (j : ℤ) (i : ℤ × Bool) :
    circleCurve w x (shiftScale j i) =
      ((2 : ℝ) ^ j) ^ w * circleCurve w (x / (2 : ℝ) ^ j) i := by
  change (((2 : ℝ) ^ (j + i.1)) ^ w *
    trigCoord (x / (2 : ℝ) ^ (j + i.1)) i.2) = _
  unfold circleCurve
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), Real.mul_rpow (by positivity) (by positivity),
      div_div, mul_assoc]

private lemma energy_shift (w p x y : ℝ) (j : ℤ) :
    circleEnergy w p x y ∘ shiftScale j =
      fun i => ((2 : ℝ) ^ j) ^ (w * p) *
        circleEnergy w p (x / (2 : ℝ) ^ j) (y / (2 : ℝ) ^ j) i := by
  funext i
  simp only [Function.comp_apply, circleEnergy, circle_shift, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < ((2 : ℝ) ^ j) ^ w)]
  rw [Real.mul_rpow (by positivity) (abs_nonneg _), ← Real.rpow_mul (by positivity)]

private lemma circle_lower (w p a x y : ℝ) (hp : 0 < p) (ha : 0 < a)
    (hsep : ∃ b, a ≤ |trigCoord x b - trigCoord y b|)
    (hs : Summable (circleEnergy w p x y)) :
    a ^ p ≤ ∑' i, circleEnergy w p x y i := by
  obtain ⟨b, hb⟩ := hsep
  refine le_trans ?_ (hs.le_tsum ((0 : ℤ), b) (fun i _ => circle_nonneg w p x y i))
  simpa [circleEnergy, circleCurve] using Real.rpow_le_rpow ha.le hb hp.le

/-- The scalar snowflake embeds with constants independent of any ambient dimension. -/
theorem exists_scalar_curve (w p : ℝ) (hw : 0 < w) (hw1 : w < 1) (hp : 2 < p) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ g : ℝ → (ℤ × Bool) → ℝ, g 0 = 0 ∧
      ∀ x y : ℝ, Summable (fun i => |g x i - g y i| ^ p) ∧
        c * |x-y| ^ (w*p) ≤ (∑' i, |g x i - g y i| ^ p) ∧
        (∑' i, |g x i - g y i| ^ p) ≤ C * |x-y| ^ (w*p) := by
  have hp0 : 0 < p := by linarith
  have hwp : 0 < w * p := mul_pos hw hp0
  obtain ⟨a, ha, hsep⟩ := trig_sep
  let M := ∑' i, curveMajor w p i
  have hM : 0 ≤ M := by
    apply tsum_nonneg
    intro i
    unfold curveMajor
    exact Real.rpow_nonneg (mul_nonneg (by positivity) (le_min (by norm_num) (by positivity))) _
  refine ⟨a ^ p / (2 : ℝ) ^ (w*p), M + 1, by positivity, by positivity, circleCurve w, ?_, ?_⟩
  · funext i
    simp [circleCurve, trig_zero]
  intro x y
  change Summable (circleEnergy w p x y) ∧
    a ^ p / (2 : ℝ) ^ (w*p) * |x-y| ^ (w*p) ≤ (∑' i, circleEnergy w p x y i) ∧
    (∑' i, circleEnergy w p x y i) ≤ (M + 1) * |x-y| ^ (w*p)
  by_cases heq : x = y
  · subst y
    have hzero : circleEnergy w p x x = (fun _ => (0 : ℝ)) := by
      funext i
      simp [circleEnergy, Real.zero_rpow hp0.ne']
    rw [hzero]
    simp [Real.zero_rpow hwp.ne']
  have hd : 0 < |x-y| := abs_pos.mpr (sub_ne_zero.mpr heq)
  obtain ⟨j, hlo, hhi⟩ := exists_mem_Ico_zpow hd (by norm_num : (1 : ℝ) < 2)
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one] at hhi
  let D := (2 : ℝ) ^ (j : ℤ)
  have hD : 0 < D := by unfold D; positivity
  have hn : 1 ≤ |x/D - y/D| ∧ |x/D - y/D| ≤ 2 := by
    rw [← sub_div, abs_div, abs_of_pos hD]
    exact ⟨(one_le_div hD).mpr hlo, (div_le_iff₀ hD).mpr (by rw [mul_comm]; exact hhi.le)⟩
  have ht := curveMajor_summable w p hw hw1 hp
  have hb := circle_le_major w p (x/D) (y/D) hp0 hn.2
  have hs : Summable (circleEnergy w p (x/D) (y/D)) :=
    Summable.of_nonneg_of_le (circle_nonneg _ _ _ _) hb ht
  have hl := circle_lower w p a (x/D) (y/D) hp0 ha (hsep _ _ hn.1 hn.2) hs
  have hu : (∑' i, circleEnergy w p (x/D) (y/D) i) ≤ M := hs.tsum_le_tsum hb ht
  constructor
  · apply (shiftScale j).summable_iff.mp
    rw [energy_shift]
    exact hs.mul_left (D ^ (w*p))
  have hsum : (∑' i, circleEnergy w p x y i) =
      D ^ (w*p) * (∑' i, circleEnergy w p (x/D) (y/D) i) := by
    calc
      _ = ∑' i, (circleEnergy w p x y ∘ shiftScale j) i :=
        ((shiftScale j).tsum_eq (circleEnergy w p x y)).symm
      _ = _ := by rw [energy_shift, tsum_mul_left]
  rw [hsum]
  constructor
  · have hbound : |x-y| ^ (w*p) ≤ D ^ (w*p) * (2 : ℝ) ^ (w*p) := by
      rw [← Real.mul_rpow hD.le (by norm_num)]
      exact Real.rpow_le_rpow hd.le hhi.le hwp.le
    calc
      _ ≤ a ^ p / (2 : ℝ) ^ (w*p) * (D ^ (w*p) * (2 : ℝ) ^ (w*p)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = D ^ (w*p) * a ^ p := by
        have h2 : 0 < (2 : ℝ) ^ (w*p) := by positivity
        rw [mul_left_comm, div_mul_cancel₀ _ h2.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
  · rw [mul_comm (M + 1)]
    exact mul_le_mul (Real.rpow_le_rpow hD.le hlo hwp.le) (by linarith [hu])
      (le_trans (by positivity) hl) (by positivity)

end Snowflake
