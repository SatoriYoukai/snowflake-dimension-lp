import Mathlib

namespace Snowflake

/-- Rademacher sign attached to a bit. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := rfl
@[simp] theorem sgn_false : sgn false = -1 := rfl
@[simp] theorem sgn_sq (b : Bool) : (sgn b)^2 = 1 := by cases b <;> norm_num
@[simp] theorem abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num

end Snowflake
