import Snowflake.LowerDefs

/-! Conditioning one bit per row, followed by averaging its position. -/

noncomputable section
namespace Snowflake
open Finset

variable {k n : ℕ} {W : Type} [AddCommGroup W] [Module ℝ W]

/-- Fix the bit in column `z` precisely in the rows belonging to `s`. -/
private def partialWalk (z : Fin n) (v : Fin k → ℝ) (s : Finset (Fin k))
    (e : Bits k n) (i : Fin k) : ℝ :=
  if i ∈ s then walk (univ.erase z) e i + v i else walk univ e i

private def flipBit (i : Fin k) (z : Fin n) : Equiv.Perm (Bits k n) :=
  Function.Involutive.toPerm
    (fun (e : Bits k n) r j => if r = i then (if j = z then !(e r j) else e r j) else e r j)
    (by
      intro e
      funext r j
      by_cases hr : r = i <;> by_cases hj : j = z <;> simp [hr, hj])

private def swapInRow (i : Fin k) (z j : Fin n) : Equiv.Perm (Bits k n) :=
  Function.Involutive.toPerm
    (fun (e : Bits k n) r c => if r = i then e r (Equiv.swap z j c) else e r c)
    (by
      intro e
      funext r c
      by_cases hr : r = i <;> simp [hr, Equiv.swap_apply_self])

private theorem flipBit_apply (i : Fin k) (z : Fin n) (e : Bits k n) (r : Fin k) (j : Fin n) :
    flipBit i z e r j = if r = i then (if j = z then !(e r j) else e r j) else e r j := rfl

private theorem swapInRow_apply (i : Fin k) (z j : Fin n) (e : Bits k n) (r : Fin k) (c : Fin n) :
    swapInRow i z j e r c = if r = i then e r (Equiv.swap z j c) else e r c := rfl

private theorem partialWalk_flip (z : Fin n) (v : Fin k → ℝ) (s : Finset (Fin k))
    (i : Fin k) (hi : i ∈ s) (e : Bits k n) :
    partialWalk z v s (flipBit i z e) = partialWalk z v s e := by
  funext r
  by_cases hr : r = i
  · subst r
    simp only [partialWalk, if_pos hi, add_left_inj, walk]
    refine sum_congr rfl ?_
    intro j hj
    simp [flipBit_apply, (mem_erase.mp hj).1]
  · simp [partialWalk, walk, flipBit_apply, hr]

private theorem partialWalk_swap (z : Fin n) (v : Fin k → ℝ) (s : Finset (Fin k))
    (i : Fin k) (hi : i ∉ s) (j : Fin n) (e : Bits k n) :
    partialWalk z v s (swapInRow i z j e) = partialWalk z v s e := by
  funext r
  by_cases hr : r = i
  · subst r
    simpa [partialWalk, walk, swapInRow_apply, hi] using
      Equiv.sum_comp (Equiv.swap z j) (fun c => sgn (e i c))
  · simp [partialWalk, walk, swapInRow_apply, hr]

/-- A flip-invariant function is unchanged in the mean by the single-bit weight. -/
private theorem sum_flip_weight (i : Fin k) (z : Fin n) (a : ℝ) (g : Bits k n → W)
    (hg : ∀ e, g (flipBit i z e) = g e) :
    (∑ e, g e) = ∑ e : Bits k n, (1 + a * sgn (e i z)) • g e := by
  let t (e : Bits k n) := (a * sgn (e i z)) • g e
  have ht : (∑ e, t e) = -(∑ e, t e) := by
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv (flipBit i z) _ _ ?_
    intro e
    have he : sgn (flipBit i z e i z) = -sgn (e i z) := by
      simp [flipBit_apply]
      cases e i z <;> norm_num
    simp [t, hg e, he]
  have hzero : (∑ e, t e) = 0 := by
    apply (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr ht
  simp only [add_smul, one_smul, sum_add_distrib]
  exact (congrArg ((∑ e, g e) + ·) hzero |>.trans (add_zero _)).symm

/-- If the function ignores the order of row `i`, average the weight over the row. -/
private theorem sum_row_weight (i : Fin k) (z : Fin n) (a : ℝ) (g : Bits k n → W)
    (hg : ∀ j e, g (swapInRow i z j e) = g e) :
    (∑ e : Bits k n, (1 + a * sgn (e i z)) • g e) =
      ∑ e : Bits k n, (1 + a * walk univ e i / (n : ℝ)) • g e := by
  have hn' : 0 < n := lt_of_le_of_lt (Nat.zero_le z.val) z.isLt
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hn'.ne'
  have hj (j : Fin n) :
      (∑ e : Bits k n, (1 + a * sgn (e i z)) • g e) =
        ∑ e : Bits k n, (1 + a * sgn (e i j)) • g e := by
    refine Fintype.sum_equiv (swapInRow i z j) _ _ ?_
    intro e
    rw [hg j e]
    simp [swapInRow_apply]
  apply (smul_right_inj hn).mp
  calc
    _ = ∑ _j : Fin n, ∑ e : Bits k n, (1 + a * sgn (e i z)) • g e := by
      rw [sum_const, card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    _ = ∑ j : Fin n, ∑ e : Bits k n, (1 + a * sgn (e i j)) • g e :=
      sum_congr rfl (fun j _ => hj j)
    _ = _ := by
      rw [sum_comm, smul_sum]
      refine sum_congr rfl ?_
      intro e _
      rw [walk, ← sum_smul, smul_smul, sum_add_distrib, ← mul_sum, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_add, mul_one,
        mul_div_cancel₀ _ hn]

private theorem partialWalk_insert (z : Fin n) (v : Fin k → ℝ) (s : Finset (Fin k))
    (i : Fin k) (hi : i ∉ s) (e : Bits k n) (he : v i = sgn (e i z)) :
    partialWalk z v (insert i s) e = partialWalk z v s e := by
  funext r
  by_cases hr : r = i
  · subst r
    simp only [partialWalk, mem_insert_self, if_true, if_neg hi, he, walk]
    exact sum_erase_add univ (fun j => sgn (e i j)) (mem_univ z)
  · simp [partialWalk, hr]

private theorem sum_partialWalk (z : Fin n) (v : Fin k → ℝ) (hv : ∀ i, |v i| = 1)
    (s : Finset (Fin k)) (f : (Fin k → ℝ) → W) :
    (∑ e : Bits k n, f (partialWalk z v s e)) =
      ∑ e : Bits k n, (∏ i ∈ s, (1 + v i * walk univ e i / (n : ℝ))) • f (walk univ e) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have h (e : Bits k n) : partialWalk z v ∅ e = walk univ e := by
      funext i
      simp [partialWalk]
    simp [h]
  | @insert i s hi ih =>
    let F (x : Fin k → ℝ) := (1 + v i * x i / (n : ℝ)) • f x
    calc
      _ = ∑ e : Bits k n, (1 + v i * sgn (e i z)) • f (partialWalk z v (insert i s) e) :=
        sum_flip_weight i z (v i) (fun e => f (partialWalk z v (insert i s) e))
          (fun e => congrArg f (partialWalk_flip z v _ i (mem_insert_self i s) e))
      _ = ∑ e : Bits k n, (1 + v i * sgn (e i z)) • f (partialWalk z v s e) := by
        refine sum_congr rfl ?_
        intro e _
        have hs : (v i)^2 = (sgn (e i z))^2 :=
          (sq_eq_sq_iff_abs_eq_abs _ _).mpr ((hv i).trans (abs_sgn _).symm)
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
        · rw [partialWalk_insert z v s i hi e he]
        · have hw : 1 + v i * sgn (e i z) = 0 := by
            rw [he, neg_mul, ← sq, sgn_sq, add_neg_cancel]
          rw [hw, zero_smul, zero_smul]
      _ = ∑ e : Bits k n, (1 + v i * walk univ e i / (n : ℝ)) • f (partialWalk z v s e) :=
        sum_row_weight i z (v i) (fun e => f (partialWalk z v s e))
          (fun j e => congrArg f (partialWalk_swap z v s i hi j e))
      _ = ∑ e : Bits k n, F (partialWalk z v s e) := by
        refine sum_congr rfl ?_
        intro e _
        have h : partialWalk z v s e i = walk univ e i := by simp [partialWalk, hi]
        simp only [F, h]
      _ = ∑ e : Bits k n, (∏ r ∈ s, (1 + v r * walk univ e r / (n : ℝ))) • F (walk univ e) :=
        ih F
      _ = _ := by
        refine sum_congr rfl ?_
        intro e _
        unfold F
        rw [prod_insert hi, smul_smul, mul_comm (∏ r ∈ s, (1 + v r * walk univ e r / (n : ℝ)))]

/-- Replacing one column by fixed signs has the same effect on the mean of a
function of the row sums as weighting by the product of the row likelihoods. -/
theorem lowerShift (z : Fin n) (v : Fin k → ℝ) (hv : ∀ i, |v i| = 1)
    (f : (Fin k → ℝ) → W) :
    lowerAvg (fun e : Bits k n => f (walk (univ.erase z) e + v)) =
      lowerAvg (fun e : Bits k n => kernel v e • f (walk univ e)) := by
  have h (e : Bits k n) : partialWalk z v univ e = walk (univ.erase z) e + v := by
    funext i
    simp [partialWalk]
  unfold lowerAvg
  exact congrArg ((Fintype.card (Bits k n) : ℝ)⁻¹ • ·)
    (by simpa only [h, kernel] using sum_partialWalk z v hv univ f)

end Snowflake
