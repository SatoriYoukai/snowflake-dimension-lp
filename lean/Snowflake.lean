import Snowflake.Endpoint
import Snowflake.Upper
import Snowflake.Lower

/-! Naor, An average John theorem, Question 48. -/

namespace Snowflake

/-- The characterization holds for source spaces in every universe. -/
theorem all_exponents.{u} (w p : ℝ) (hw : 0 < w) (hw1 : w < 1) (hp : 2 < p)
    (β : ℝ) :
    (0 < β ∧ β ≤ 1 ∧ ∃ A : ℝ, 0 < A ∧ HasBound.{u} w p β A) ↔
      β ∈ Set.Icc (w/2) 1 :=
  exponent_range hw (upper.{u} w p hw hw1 hp) (fun _ h => lower hw hw1 hp h) β

/-- Exactly the exponents in [w/2, 1] work. -/
theorem admissible_iff (w p : ℝ) (hw : 0 < w) (hw1 : w < 1) (hp : 2 < p)
    (β : ℝ) : Admissible w p β ↔ β ∈ Set.Icc (w/2) 1 :=
  all_exponents.{0} w p hw hw1 hp β

/-- The critical exponent is attained and equals the requested infimum. -/
theorem question48 (w p : ℝ) (hw : 0 < w) (hw1 : w < 1) (hp : 2 < p) :
    IsLeast {β : ℝ | Admissible w p β} (w/2) ∧ b w p = w/2 :=
  critical_point hw1 (admissible_iff w p hw hw1 hp)

end Snowflake
