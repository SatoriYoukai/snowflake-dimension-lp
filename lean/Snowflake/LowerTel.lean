import Snowflake.Basic

/-! A finite translation argument. No regularity or measurability of the map is used. -/

namespace Snowflake
open Finset

section

variable {V : Type*} [AddCommGroup V] {W : Type*} [NormedAddCommGroup W]

/-- A finite sum of translation differences of bounded functions cannot be
uniformly positive. Sum along one orbit and eliminate its direction. -/
private theorem translation_nonpos {I : Type*} (v : I → V) (s : Finset I)
    (g : I → V → ℝ) (A c : ℝ) (hg : ∀ i x, 0 ≤ g i x ∧ g i x ≤ A)
    (hc : ∀ x, c ≤ ∑ i ∈ s, (g i (x + v i) - g i x)) : c ≤ 0 := by
  classical
  induction s using Finset.induction_on generalizing g A c with
  | empty => simpa using hc 0
  | @insert i s hi ih =>
    by_contra! hpos
    obtain ⟨L, hL⟩ := exists_nat_gt (A / c)
    have hlt : 0 < (L : ℝ) * c - A := sub_pos.mpr ((div_lt_iff₀ hpos).mp hL)
    let G : I → V → ℝ := fun j x => ∑ k ∈ range L, g j (x + k • v i)
    apply hlt.not_ge
    refine ih G ((L : ℝ) * A) ((L : ℝ) * c - A) ?_ ?_
    · intro j x
      constructor
      · exact sum_nonneg fun k _ => (hg j (x + k • v i)).1
      · calc
          G j x ≤ ∑ _k ∈ range L, A := sum_le_sum fun k _ => (hg j (x + k • v i)).2
          _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    intro x
    have htel :
        (∑ k ∈ range L, (g i (x + k • v i + v i) - g i (x + k • v i))) ≤ A := by
      calc
        _ = ∑ k ∈ range L,
            (g i (x + (k + 1) • v i) - g i (x + k • v i)) := by
              simp only [succ_nsmul, add_assoc]
        _ = g i (x + L • v i) - g i (x + (0 : ℕ) • v i) :=
          sum_range_sub (fun k => g i (x + k • v i)) L
        _ ≤ A := (sub_le_self _ (hg i _).1).trans (hg i _).2
    have hconst : (L : ℝ) * c = ∑ _k ∈ range L, c := by
      rw [sum_const, card_range, nsmul_eq_mul]
    rw [sub_le_iff_le_add', hconst]
    calc
      _ ≤ ∑ k ∈ range L, ∑ j ∈ insert i s,
            (g j (x + k • v i + v j) - g j (x + k • v i)) :=
        sum_le_sum fun k _ => hc (x + k • v i)
      _ ≤ _ := by
        simp only [sum_insert hi, sum_add_distrib]
        refine add_le_add htel (le_of_eq ?_)
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        dsimp [G]
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by rw [add_right_comm x (k • v i) (v j)]

/-- The centers of the short symmetric increments in a single long segment. -/
private def shiftCenter (N k : ℕ) (v : V) : V :=
  -(N • v) + k • (v + v) + v

private theorem segment_sum (H : V → W) (N : ℕ) (x v : V) :
    ‖H (x + N • v) - H (x - N • v)‖ ≤
      ∑ k ∈ range N, ‖H (x + shiftCenter N k v + v) - H (x + shiftCenter N k v - v)‖ := by
  let y : ℕ → V := fun k => x - N • v + k • (v + v)
  have h0 : y 0 = x - N • v := by simp [y]
  have hN : y N = x + N • v := by
    dsimp [y]
    rw [nsmul_add]
    abel
  calc
    _ = dist (H (y 0)) (H (y N)) := by rw [h0, hN, dist_comm, dist_eq_norm]
    _ ≤ ∑ k ∈ range N, dist (H (y k)) (H (y (k + 1))) :=
      dist_le_range_sum_dist (fun k => H (y k)) N
    _ = _ := by
      refine sum_congr rfl fun k _ => ?_
      have hk : y k = x + shiftCenter N k v - v := by
        unfold y shiftCenter
        abel
      have hs : y (k + 1) = x + shiftCenter N k v + v := by
        unfold y shiftCenter
        rw [succ_nsmul]
        abel
      rw [hk, hs, dist_comm, dist_eq_norm]

end

/-- A uniform weighted bound on short increments controls any common lower bound
on the longer increments. Directions and weights may repeat or vanish. -/
theorem weighted_telescope {U : Type*} [Fintype U] {V : Type*} [AddCommGroup V]
    {W : Type*} [NormedAddCommGroup W] (H : V → W) (N : ℕ) (a : U → ℝ) (v : U → V)
    (c D : ℝ) (ha : ∀ u, 0 ≤ a u) (ha1 : ∑ u, a u = 1)
    (hlong : ∀ x u, c ≤ ‖H (x + N • v u) - H (x - N • v u)‖)
    (hshort : ∀ x, ∑ u, a u * ‖H (x + v u) - H (x - v u)‖ ≤ D) :
    c ≤ (N : ℝ) * D := by
  classical
  let d : U → V → ℝ := fun u x => a u * ‖H (x + v u) - H (x - v u)‖
  have hd (u : U) (x : V) : 0 ≤ d u x := mul_nonneg (ha u) (norm_nonneg _)
  have hb (u : U) (x : V) : d u x ≤ D := by
    exact (single_le_sum (f := fun j => d j x) (fun j _ => hd j x) (mem_univ u)).trans
      (hshort x)
  let t : U × ℕ → V := fun i => shiftCenter N i.2 (v i.1)
  let s : Finset (U × ℕ) := univ ×ˢ range N
  apply sub_nonpos.mp
  refine translation_nonpos t s (fun i => d i.1) D (c - (N : ℝ) * D)
    (fun i x => ⟨hd i.1 x, hb i.1 x⟩) ?_
  intro x
  rw [sum_sub_distrib]
  apply sub_le_sub
  · unfold s
    rw [sum_product]
    calc
      c = ∑ u, a u * c := by rw [← sum_mul, ha1, one_mul]
      _ ≤ _ := by
        refine sum_le_sum fun u _ => ?_
        have h := mul_le_mul_of_nonneg_left
          ((hlong x u).trans (segment_sum H N x (v u))) (ha u)
        rw [mul_sum] at h
        exact h
  · unfold s
    rw [sum_product_right]
    calc
      _ ≤ ∑ _k ∈ range N, D := sum_le_sum fun _ _ => hshort x
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

end Snowflake
