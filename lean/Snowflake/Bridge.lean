import Snowflake.Basic

/-!
An isometric realization of countable real sequences in the prescribed Lebesgue space.
Use half-open intervals between consecutive reciprocals. Their union need not have
full measure. All representatives vanish on its complement.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Snowflake
namespace LpBridge

private abbrev unitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private structure Blocks (ι : Type) where
  sets : ι → Set ℝ
  length : ι → ℝ
  pos : ∀ i, 0 < length i
  meas : ∀ i, MeasurableSet (sets i)
  mass : ∀ i, unitMeasure (sets i) = ENNReal.ofReal (length i)
  sep : ∀ ⦃i j⦄, i ≠ j → Disjoint (sets i) (sets j)

private theorem blocks_exist (ι : Type) [Countable ι] : Nonempty (Blocks ι) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hr : StrictAnti r := by
    intro m n h
    exact one_div_lt_one_div_of_lt (by positivity : 0 < (m : ℝ) + 1)
      (by exact_mod_cast Nat.succ_lt_succ h)
  refine ⟨⟨fun i => Set.Ioc (r (f i + 1)) (r (f i)),
    fun i => r (f i) - r (f i + 1), ?_, fun _ => measurableSet_Ioc, ?_, ?_⟩⟩
  · exact fun i => sub_pos.mpr (hr (Nat.lt_succ_self (f i)))
  · intro i
    have hs : Set.Ioc (r (f i + 1)) (r (f i)) ⊆ Set.Icc (0 : ℝ) 1 := by
      intro x hx
      have h0 : 0 < r (f i + 1) := by unfold r; positivity
      have h1 : r (f i) ≤ 1 := by
        simpa [r] using hr.antitone (Nat.zero_le (f i))
      exact ⟨(h0.trans hx.1).le, hx.2.trans h1⟩
    rw [unitMeasure, Measure.restrict_apply measurableSet_Ioc, Set.inter_eq_left.mpr hs,
      Real.volume_Ioc]
  · intro i j hij
    rcases lt_or_gt_of_ne (hf.ne hij) with h | h
    · exact (Set.Ioc_disjoint_Ioc_of_le (hr.antitone (Nat.succ_le_of_lt h))).symm
    · exact Set.Ioc_disjoint_Ioc_of_le (hr.antitone (Nat.succ_le_of_lt h))

variable {ι : Type} (B : Blocks ι) (p : ℝ)

private def rep (a : ι → ℝ) (x : ℝ) : ℝ :=
  ∑' i, (B.sets i).indicator (fun _ => a i / B.length i ^ p⁻¹) x

private theorem rep_on (a : ι → ℝ) {i : ι} {x : ℝ} (hx : x ∈ B.sets i) :
    rep B p a x = a i / B.length i ^ p⁻¹ := by
  unfold rep
  rw [tsum_eq_single i, Set.indicator_of_mem hx]
  intro j hj
  exact Set.indicator_of_notMem (fun hy => Set.disjoint_left.mp (B.sep hj) hy hx) _

private theorem rep_off (a : ι → ℝ) {x : ℝ} (hx : ∀ i, x ∉ B.sets i) :
    rep B p a x = 0 := by
  simp [rep, hx]

private theorem rep_sub (a b : ι → ℝ) : rep B p a - rep B p b = rep B p (a - b) := by
  funext x
  rw [Pi.sub_apply]
  by_cases h : ∃ i, x ∈ B.sets i
  · obtain ⟨i, hi⟩ := h
    rw [rep_on B p a hi, rep_on B p b hi, rep_on B p (a - b) hi, Pi.sub_apply, sub_div]
  · push Not at h
    rw [rep_off B p _ h, rep_off B p _ h, rep_off B p _ h, sub_zero]

variable [Countable ι]

private theorem rep_norm (hp : 0 < p) (a : ι → ℝ) (ha : Summable (fun i => |a i| ^ p)) :
    eLpNorm (rep B p a) (ENNReal.ofReal p) unitMeasure =
      (ENNReal.ofReal (∑' i, |a i| ^ p)) ^ p⁻¹ := by
  let w : ι → ℝ≥0∞ := fun i => ENNReal.ofReal (|a i| ^ p / B.length i)
  let F : ι → ℝ → ℝ≥0∞ := fun i => (B.sets i).indicator (fun _ => w i)
  have hF : ∀ i, AEMeasurable (F i) unitMeasure := fun i =>
    (measurable_const.indicator (B.meas i)).aemeasurable
  have hpoint : (fun x => ‖rep B p a x‖ₑ ^ p) = fun x => ∑' i, F i x := by
    funext x
    by_cases h : ∃ i, x ∈ B.sets i
    · obtain ⟨i, hi⟩ := h
      have hzero : ∀ j, j ≠ i → F j x = 0 := fun j hj =>
        Set.indicator_of_notMem (fun hy => Set.disjoint_left.mp (B.sep hj) hy hi) _
      rw [tsum_eq_single i hzero, rep_on B p a hi]
      change _ = (B.sets i).indicator (fun _ => w i) x
      rw [Set.indicator_of_mem hi, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, Real.norm_eq_abs,
        abs_div, abs_of_pos (Real.rpow_pos_of_pos (B.pos i) p⁻¹),
        Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg (B.pos i).le _),
        Real.rpow_inv_rpow (B.pos i).le hp.ne']
    · push Not at h
      have hzero : ∀ i, F i x = 0 := fun i => Set.indicator_of_notMem (h i) _
      simp [rep_off B p a h, hzero, ENNReal.zero_rpow_of_pos hp]
  have hmass : ∀ i, (∫⁻ x, F i x ∂unitMeasure) = ENNReal.ofReal (|a i| ^ p) := by
    intro i
    unfold F w
    rw [lintegral_indicator_const (B.meas i), B.mass,
      ENNReal.ofReal_div_of_pos (B.pos i),
      ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (B.pos i)) ENNReal.ofReal_ne_top]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, hpoint, lintegral_tsum hF, one_div,
    ENNReal.ofReal_tsum_of_nonneg (fun i => Real.rpow_nonneg (abs_nonneg _) _) ha]
  simp_rw [hmass]

private theorem rep_mem (hp : 0 < p) (a : ι → ℝ) (ha : Summable (fun i => |a i| ^ p)) :
    MemLp (rep B p a) (ENNReal.ofReal p) unitMeasure := by
  constructor
  · apply Measurable.aestronglyMeasurable
    unfold rep
    exact Measurable.tsum (fun i => measurable_const.indicator (B.meas i))
  · rw [rep_norm B p hp a ha]
    exact ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp.le) ENNReal.ofReal_ne_top

end LpBridge

open LpBridge

/-- The same map realizes every pair of summable sequences, in the fixed real
Lebesgue space used in the question. Its values off the summability domain are zero. -/
theorem countable_to_target (p : ℝ) (hp : 2 < p) (ι : Type) [Countable ι] :
    ∃ g : (ι → ℝ) → Target p, ∀ a b : ι → ℝ,
      Summable (fun i => |a i| ^ p) → Summable (fun i => |b i| ^ p) →
      Summable (fun i => |a i - b i| ^ p) →
      ‖g a - g b‖ ^ p = ∑' i, |a i - b i| ^ p := by
  classical
  have h : 0 < p := by linarith
  obtain ⟨B⟩ := blocks_exist ι
  refine ⟨fun a => if ha : Summable (fun i => |a i| ^ p) then
    (rep_mem B p h a ha).toLp (rep B p a) else 0, ?_⟩
  intro a b ha hb hab
  simp only [dif_pos ha, dif_pos hb]
  rw [← MemLp.toLp_sub, Lp.norm_toLp, rep_sub,
    rep_norm B p h (a - b) hab, ← ENNReal.toReal_rpow,
    Real.rpow_inv_rpow ENNReal.toReal_nonneg h.ne']
  simp only [Pi.sub_apply]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun i => Real.rpow_nonneg (abs_nonneg (a i - b i)) p)

end Snowflake
