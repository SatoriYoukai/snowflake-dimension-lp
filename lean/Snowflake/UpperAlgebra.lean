import Mathlib

/-! Finite families of countable blocks, followed by the common rescaling
of all coordinates. All constants are p-th power constants until the last step. -/

namespace Snowflake

open scoped BigOperators

theorem upper_blocks {σ ι : Type} [Fintype σ] {p q a b : ℝ} {g : ℝ → ι → ℝ}
    (hg : ∀ x y : ℝ, Summable (fun i => |g x i - g y i| ^ p) ∧
      a * |x-y| ^ q ≤ ∑' i, |g x i - g y i| ^ p ∧
      (∑' i, |g x i - g y i| ^ p) ≤ b * |x-y| ^ q)
    (s t : σ → ℝ) :
    Summable (fun r : σ × ι => |g (s r.1) r.2 - g (t r.1) r.2| ^ p) ∧
    a * (Fintype.card σ * 𝔼 e, |s e - t e| ^ q) ≤
      ∑' r : σ × ι, |g (s r.1) r.2 - g (t r.1) r.2| ^ p ∧
    (∑' r : σ × ι, |g (s r.1) r.2 - g (t r.1) r.2| ^ p) ≤
      b * (Fintype.card σ * 𝔼 e, |s e - t e| ^ q) := by
  have hs : Summable (fun r : σ × ι => |g (s r.1) r.2 - g (t r.1) r.2| ^ p) := by
    apply (summable_prod_of_nonneg
      (f := fun r : σ × ι => |g (s r.1) r.2 - g (t r.1) r.2| ^ p)
      (fun _ => Real.rpow_nonneg (abs_nonneg _) _)).2
    exact ⟨fun e => (hg (s e) (t e)).1, (hasSum_fintype _).summable⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_prod, tsum_fintype, Fintype.card_mul_expect, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun e _ => (hg (s e) (t e)).2.1,
    Finset.sum_le_sum fun e _ => (hg (s e) (t e)).2.2⟩

theorem upper_combine {a b c C m E Z d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hK : c * Z ≤ E ∧ E ≤ C * Z)
    (hB : a * (m * E) ≤ d ∧ d ≤ b * (m * E)) :
    (a*c*m) * Z ≤ d ∧ d ≤ (b*C*m) * Z := by
  constructor
  · calc
      (a*c*m) * Z = a * (m * (c * Z)) := by ring
      _ ≤ a * (m * E) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hK.1 hm) ha
      _ ≤ d := hB.1
  · calc
      d ≤ b * (m * E) := hB.2
      _ ≤ b * (m * (C * Z)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hK.2 hm) hb
      _ = (b*C*m) * Z := by ring

theorem upper_rescale {w p l u m k r S d : ℝ}
    (hw : 0 < w) (hp : 0 < p) (hl : 0 < l) (hu : 0 < u)
    (hm : 0 < m) (hk : 0 < k) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hJ : r^2 ≤ S ∧ S ≤ (2*k)*r^2)
    (hD : (l*m) * S^(w*p/2) ≤ d^p ∧ d^p ≤ (u*m) * S^(w*p/2)) :
    r^w ≤ d / ((l*m) ^ p⁻¹) ∧
    d / ((l*m) ^ p⁻¹) ≤ ((u/l)^p⁻¹ * (2 : ℝ)^(w/2)) * k^(w/2) * r^w := by
  have hv : 0 ≤ w*p/2 := by positivity
  have hz : 0 < (l*m)^p⁻¹ := by positivity
  have hS : 0 ≤ S := (sq_nonneg _).trans hJ.1
  have hpow : (r^2)^(w*p/2) = (r^w)^p := by
    rw [← Real.rpow_two r, ← Real.rpow_mul hr, ← Real.rpow_mul hr]
    congr 1
    ring
  have hhalf (x : ℝ) (hx : 0 ≤ x) : (x^(w/2))^p = x^(w*p/2) := by
    rw [← Real.rpow_mul hx]
    congr 1
    ring
  constructor
  · apply (le_div_iff₀ hz).2
    apply (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg hr w) hz.le) hd hp).1
    rw [Real.mul_rpow (Real.rpow_nonneg hr w) hz.le,
      Real.rpow_inv_rpow (mul_pos hl hm).le hp.ne']
    rw [mul_comm, ← hpow]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg _) hJ.1 hv) (by positivity)).trans hD.1
  · apply (div_le_iff₀ hz).2
    have hA : 0 ≤ (u/l)^p⁻¹ := by positivity
    have hB : 0 ≤ (2:ℝ)^(w/2) := by positivity
    have hK : 0 ≤ k^(w/2) := by positivity
    have hR : 0 ≤ r^w := by positivity
    have hAB := mul_nonneg hA hB
    have hABK := mul_nonneg hAB hK
    have hABKR := mul_nonneg hABK hR
    apply (Real.rpow_le_rpow_iff hd (mul_nonneg hABKR hz.le) hp).1
    refine hD.2.trans ?_
    calc
      (u*m) * S^(w*p/2) ≤ (u*m) * ((2*k)*r^2)^(w*p/2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hS hJ.2 hv) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (show (0:ℝ) ≤ 2*k by positivity) (sq_nonneg r),
          Real.mul_rpow (show (0:ℝ) ≤ 2 by norm_num) hk.le, hpow,
          Real.mul_rpow hABKR hz.le, Real.mul_rpow hABK hR,
          Real.mul_rpow hAB hK, Real.mul_rpow hA hB,
          Real.rpow_inv_rpow (div_pos hu hl).le hp.ne',
          Real.rpow_inv_rpow (mul_pos hl hm).le hp.ne',
          hhalf k hk.le, hhalf 2 (by norm_num)]
        field_simp

end Snowflake
