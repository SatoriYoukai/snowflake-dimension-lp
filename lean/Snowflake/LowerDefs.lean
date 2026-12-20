import Snowflake.Basic
import Snowflake.RadDefs

/-! Finite averaging, random walks and the likelihood ratio for conditioning a single bit. -/

noncomputable section
namespace Snowflake

def lowerAvg {E W : Type} [Fintype E] [AddCommGroup W] [Module ℝ W] (f : E → W) : W :=
  (Fintype.card E : ℝ)⁻¹ • ∑ e, f e

abbrev Bits (k n : ℕ) := Fin k → Fin n → Bool

def walk {k n : ℕ} (S : Finset (Fin n)) (e : Bits k n) (i : Fin k) : ℝ :=
  ∑ j ∈ S, sgn (e i j)

def kernel {k n : ℕ} (v : Fin k → ℝ) (e : Bits k n) : ℝ :=
  ∏ i, (1 + v i * walk Finset.univ e i / (n : ℝ))

def stdWalk {k n : ℕ} (N : ℕ) (i : Fin k) (e : Bits k n) : ℝ :=
  walk Finset.univ e i / (N : ℝ)

def linKernel {k n : ℕ} (N : ℕ) (v : Fin k → ℝ) (e : Bits k n) : ℝ :=
  (N : ℝ) * (kernel v e - 1)

def evalDirs {k : ℕ} {U : Type} (v : U → Fin k → ℝ) (x : Fin k → ℝ) (u : U) : ℝ :=
  ∑ i, v u i * x i

end Snowflake
