import Snowflake.Basic

/-! Comparison of universes, monotonicity in the dimension exponent,
and the order-theoretic treatment of the critical point. -/

namespace Snowflake
universe u

theorem HasBound.small {w p β A : ℝ} (h : HasBound.{u} w p β A) :
    HasBound.{0} w p β A := by
  intro X _ _ _ hk
  obtain ⟨f, hf⟩ := h (ULift.{u} X) (by simpa only [finrank_ulift] using hk)
  refine ⟨fun x => f (ULift.up x), fun x y => ?_⟩
  have hxy := hf (ULift.up x) (ULift.up y)
  rw [finrank_ulift] at hxy
  exact hxy

theorem HasBound.mono {w p β γ A : ℝ} (h : HasBound.{u} w p β A)
    (hA : 0 ≤ A) (hβγ : β ≤ γ) : HasBound.{u} w p γ A := by
  intro X _ _ _ hk
  obtain ⟨f, hf⟩ := h X hk
  refine ⟨f, fun x y => ⟨(hf x y).1, (hf x y).2.trans ?_⟩⟩
  have hk' : (1 : ℝ) ≤ (Module.finrank ℝ X : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk' hβγ) hA) (Real.rpow_nonneg (norm_nonneg _) _)

theorem exponent_range {w p : ℝ} (hw : 0 < w)
    (hu : ∃ A : ℝ, 0 < A ∧ HasBound.{u} w p (w/2) A)
    (hl : ∀ β : ℝ, Admissible w p β → w/2 ≤ β) (β : ℝ) :
    (0 < β ∧ β ≤ 1 ∧ ∃ A : ℝ, 0 < A ∧ HasBound.{u} w p β A) ↔ β ∈ Set.Icc (w/2) 1 := by
  constructor
  · rintro ⟨hβ, hβ1, A, hA, h⟩
    exact ⟨hl β ⟨hβ, hβ1, A, hA, h.small⟩, hβ1⟩
  · rintro ⟨hβ, hβ1⟩
    obtain ⟨A, hA, h⟩ := hu
    exact ⟨lt_of_lt_of_le (half_pos hw) hβ, hβ1, A, hA, h.mono hA.le hβ⟩

theorem critical_point {w p : ℝ} (hw1 : w < 1)
    (h : ∀ β, Admissible w p β ↔ β ∈ Set.Icc (w/2) 1) :
    IsLeast {β : ℝ | Admissible w p β} (w/2) ∧ b w p = w/2 := by
  have hl : IsLeast {β : ℝ | Admissible w p β} (w/2) :=
    ⟨(h _).2 ⟨le_rfl, by linarith⟩, fun β hβ => ((h β).1 hβ).1⟩
  exact ⟨hl, hl.csInf_eq⟩

end Snowflake

