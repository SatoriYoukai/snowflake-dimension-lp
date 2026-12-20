import Snowflake.UpperCore
import Snowflake.John
import Snowflake.Rad
import Snowflake.Curve
import Snowflake.Bridge

namespace Snowflake

/-- Every positive finite dimension admits the same upper exponent w/2,
with a constant depending only on w and p. -/
theorem upper.{u} (w p : ℝ) (hw : 0 < w) (hw1 : w < 1) (hp : 2 < p) :
    ∃ A : ℝ, 0 < A ∧ HasBound.{u} w p (w/2) A := by
  have hp0 : 0 < p := by linarith
  exact upper_core.{u} w p hw hp john_embedding (khintchine (w*p) (mul_pos hw hp0))
    (exists_scalar_curve w p hw hw1 hp) (countable_to_target p hp)

end Snowflake
