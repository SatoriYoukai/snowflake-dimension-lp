import Mathlib

/-! The source dimension is real. The target is real Lp with Lebesgue measure
restricted to the unit interval. The constant precedes the space quantifier. -/

noncomputable section
open MeasureTheory
namespace Snowflake

abbrev Target (p : ℝ) :=
  Lp ℝ (ENNReal.ofReal p) (volume.restrict (Set.Icc (0 : ℝ) 1))

def HasBound.{u} (w p β A : ℝ) : Prop :=
  ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
    0 < Module.finrank ℝ X →
    ∃ f : X → Target p, ∀ x y : X,
      ‖x - y‖ ^ w ≤ ‖f x - f y‖ ∧
      ‖f x - f y‖ ≤ A * (Module.finrank ℝ X : ℝ) ^ β * ‖x - y‖ ^ w

def Admissible (w p β : ℝ) : Prop :=
  0 < β ∧ β ≤ 1 ∧ ∃ A : ℝ, 0 < A ∧ HasBound.{0} w p β A

def b (w p : ℝ) : ℝ := sInf {β : ℝ | Admissible w p β}

end Snowflake
