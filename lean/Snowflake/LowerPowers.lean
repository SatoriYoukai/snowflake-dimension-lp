import Snowflake.Basic

open Filter

namespace Snowflake

/-- A polynomial prefactor of fixed degree in the long-segment estimate contributes
an exponent that vanishes as the moment order tends to infinity. -/
theorem lowerPowers {w p β : ℝ} (hw : 0 < w) (hp : 2 < p) (_hb : 0 < β)
    (m : ℕ)
    (h : ∀ r : ℝ, w * p ≤ r → ∃ C B : ℝ, 0 < C ∧ 0 < B ∧
      ∀ (k : ℕ), 0 < k →
        let N := (2 : ℕ) ^ k
        (2 * (N : ℝ) * k) ^ w ≤ C * (k : ℝ) ^ β *
          ((((k : ℝ) ^ m + 1) * B * ((k : ℝ) * ((N ^ 2 : ℕ) : ℝ)) ^ (r / 2)) ^
            (w / r))) :
    w / 2 ≤ β := by
  by_contra! hβ
  have hgap : 0 < w / 2 - β := sub_pos.mpr hβ
  let r : ℝ := max (w * p) ((m : ℝ) * w / (w / 2 - β) + 1)
  have hpr : w * p ≤ r := le_max_left _ _
  have hr : 0 < r := (mul_pos hw (by linarith)).trans_le hpr
  have hlarge : (m : ℝ) * w / (w / 2 - β) < r :=
    lt_of_lt_of_le (by linarith) (le_max_right (w * p) _)
  let t : ℝ := w / r
  have ht : 0 < t := div_pos hw hr
  have hmt : (m : ℝ) * t < w / 2 - β := by
    change (m : ℝ) * (w / r) < w / 2 - β
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hr).2
    calc
      (m : ℝ) * w < r * (w / 2 - β) := (div_lt_iff₀ hgap).1 hlarge
      _ = (w / 2 - β) * r := mul_comm _ _
  have hrt : (r / 2) * t = w / 2 := by
    dsimp only [t]
    field_simp [hr.ne']
  let s : ℝ := β + (m : ℝ) * t + w / 2
  let δ : ℝ := w - s
  have hδ : 0 < δ := by
    dsimp only [δ, s]
    linarith only [hmt]
  obtain ⟨C, B, hC, hB, hgrid⟩ := h r hpr
  let D : ℝ := C * (2 * B) ^ t

  have hgrow : Tendsto (fun k : ℕ => (k : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp hgrow (D + 1)
  let k : ℕ := max 1 k₀
  have hk : 0 < k := (show 0 < (1 : ℕ) by decide).trans_le (le_max_left _ _)
  let N : ℕ := 2 ^ k
  let x : ℝ := k
  let y : ℝ := N
  have hlargePower : D < x ^ δ :=
    lt_of_lt_of_le (show D < D + 1 by linarith) (hk₀ k (le_max_right _ _))
  have hx1 : 1 ≤ x := Nat.one_le_cast.mpr (le_max_left 1 k₀)
  have hx : 0 < x := zero_lt_one.trans_le hx1
  have hN : 0 < N := pow_pos (by decide : 0 < (2 : ℕ)) _
  have hy : 0 < y := Nat.cast_pos.mpr hN

  have hbase : (2 * y * x) ^ w ≤ C * x ^ β *
      (((x ^ m + 1) * B * (x * ((N ^ 2 : ℕ) : ℝ)) ^ (r / 2)) ^ t) :=
    hgrid k hk
  rw [Nat.cast_pow N 2] at hbase
  change (2 * y * x) ^ w ≤ C * x ^ β *
    (((x ^ m + 1) * B * (x * y ^ 2) ^ (r / 2)) ^ t) at hbase

  have hxm : 1 ≤ x ^ m := one_le_pow₀ hx1
  have hBbase : (x ^ m + 1) * B ≤ (2 * B) * x ^ m := by
    calc
      _ ≤ (2 * x ^ m) * B := mul_le_mul_of_nonneg_right (by linarith only [hxm]) hB.le
      _ = _ := by ring
  have hfactor : (((x ^ m + 1) * B) * (x * y ^ 2) ^ (r / 2)) ^ t ≤
      (2 * B) ^ t * (x ^ ((m : ℝ) * t) * (x ^ (w / 2) * y ^ w)) := by
    have hxy : 0 ≤ x * y ^ 2 := mul_nonneg hx.le (sq_nonneg y)
    calc
      _ = ((x ^ m + 1) * B) ^ t * ((x * y ^ 2) ^ (r / 2)) ^ t :=
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hxy _)
      _ ≤ ((2 * B) * x ^ m) ^ t * ((x * y ^ 2) ^ (r / 2)) ^ t :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity) hBbase ht.le) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (show 0 ≤ 2 * B by positivity) (pow_nonneg hx.le m),
          ← Real.rpow_natCast x m, ← Real.rpow_mul hx.le (m : ℝ) t,
          ← Real.rpow_mul hxy (r / 2) t, hrt, Real.mul_rpow hx.le (sq_nonneg y),
          ← Real.rpow_two y, ← Real.rpow_mul hy.le (2 : ℝ) (w / 2),
          show (2 : ℝ) * (w / 2) = w by ring, mul_assoc]

  have hupper : (2 * y * x) ^ w ≤ D * (y ^ w * x ^ s) := by
    calc
      _ ≤ _ := hbase
      _ ≤ C * x ^ β * ((2 * B) ^ t * (x ^ ((m : ℝ) * t) * (x ^ (w / 2) * y ^ w))) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
      _ = _ := by
        dsimp only [D, s]
        rw [Real.rpow_add hx, Real.rpow_add hx]
        ring

  have hcancel : (y ^ w * x ^ s) * x ^ δ ≤ (y ^ w * x ^ s) * D := by
    calc
      _ = y ^ w * x ^ w := by
        rw [mul_assoc, ← Real.rpow_add hx, show s + δ = w by dsimp only [δ]; ring]
      _ ≤ (2 : ℝ) ^ w * (y ^ w * x ^ w) := by
        exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) hw.le)
      _ = (2 * y * x) ^ w := by
        rw [Real.mul_rpow (show 0 ≤ 2 * y by positivity) hx.le,
          Real.mul_rpow (show (0 : ℝ) ≤ 2 by norm_num) hy.le, mul_assoc]
      _ ≤ D * (y ^ w * x ^ s) := hupper
      _ = _ := mul_comm _ _
  exact (not_le_of_gt hlargePower)
    (le_of_mul_le_mul_left hcancel (mul_pos (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)))

end Snowflake
