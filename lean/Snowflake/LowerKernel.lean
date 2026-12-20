import Snowflake.LowerDefs
import Snowflake.RadSquare

open scoped BigOperators
open Finset

namespace Snowflake

noncomputable section

variable {k : ℕ} {A : Type} [Fintype A] [Nonempty A]

/-- The uniform law on a full product factors, including for a subfamily of rows. -/
private theorem kernel_prod (s : Finset (Fin k)) (f : Fin k → A → ℝ) :
    (𝔼 e : (Fin k → A), ∏ i ∈ s, f i (e i)) = ∏ i ∈ s, 𝔼 a, f i a := by
  let g (i : Fin k) (a : A) := if i ∈ s then f i a else 1
  have full : (𝔼 e : (Fin k → A), ∏ i, g i (e i)) = ∏ i, 𝔼 a, g i a := by
    simp_rw [Fintype.expect_eq_sum_div_card]
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => A) g, Finset.prod_div_distrib, Fintype.card_fun,
      Nat.cast_pow, Finset.prod_const, Finset.card_univ]
  have hg (i : Fin k) : (𝔼 a, g i a) = if i ∈ s then (𝔼 a, f i a) else 1 := by
    by_cases hi : i ∈ s <;> simp [g, hi]
  simp_rw [hg] at full
  simpa only [g, Fintype.prod_ite_mem] using full

private def kernelSets (k : ℕ) : Finset (Finset (Fin k)) :=
  (univ : Finset (Fin k)).powerset.filter (fun s => 2 ≤ s.card)

private theorem kernel_expansion (f : Fin k → ℝ) :
    (∏ i, (1 + f i)) - 1 - (∑ i, f i) =
      ∑ s ∈ kernelSets k, ∏ i ∈ s, f i := by
  let P := (univ : Finset (Fin k)).powerset
  let F := fun s : Finset (Fin k) => ∏ i ∈ s, f i
  have small (m : ℕ) : P.filter (fun s => s.card = m) = univ.powersetCard m := by
    ext s
    simp [P]
  have part : (∑ s ∈ P, F s) =
      (∑ s ∈ P.filter (fun s => s.card = 0), F s) +
      (∑ s ∈ P.filter (fun s => s.card = 1), F s) +
      (∑ s ∈ kernelSets k, F s) := by
    unfold kernelSets P
    simp only [sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rcases Nat.eq_zero_or_pos s.card with hs | hs
    · simp [hs]
    by_cases ht : s.card = 1
    · simp [ht]
    simp only [if_neg hs.ne', if_neg ht, if_pos (show 2 ≤ s.card by omega), zero_add]
  rw [small, small, powersetCard_zero, powersetCard_one, sum_singleton, sum_map] at part
  simp only [F, Function.Embedding.coeFn_mk, prod_empty, prod_singleton] at part
  rw [Finset.prod_one_add, show (univ : Finset (Fin k)).powerset = P from rfl, part]
  ring

private theorem kernel_tail (f : Fin k → A → ℝ) (d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hf : ∀ i, (𝔼 a, (f i a)^2) = d) :
    (𝔼 e : (Fin k → A), ((∏ i, (1 + f i (e i))) - 1 - (∑ i, f i (e i)))^2)
      ≤ ((2 : ℝ)^k)^2 * d^2 := by
  let S := kernelSets k
  let F := fun (e : Fin k → A) (s : Finset (Fin k)) => ∏ i ∈ s, f i (e i)
  have hm (s : Finset (Fin k)) (hs : s ∈ S) :
      (𝔼 e, (F e s)^2) ≤ d^2 := by
    simp only [F, ← Finset.prod_pow]
    rw [kernel_prod s (fun i a => (f i a)^2)]
    simp_rw [hf]
    rw [prod_const]
    exact pow_le_pow_of_le_one hd hd' (mem_filter.mp hs).2
  have hS : (S.card : ℝ) ≤ (2 : ℝ)^k := by
    have h : S.card ≤ 2^k := by
      simpa [S, kernelSets] using (card_filter_le (univ : Finset (Fin k)).powerset (fun s => 2 ≤ s.card))
    exact_mod_cast h
  have hc (e : Fin k → A) :
      (∑ s ∈ S, F e s)^2 ≤ (S.card : ℝ) * ∑ s ∈ S, (F e s)^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (F e)
  simp_rw [kernel_expansion]
  calc
    (𝔼 e, (∑ s ∈ S, F e s)^2) ≤ 𝔼 e, (S.card : ℝ) * ∑ s ∈ S, (F e s)^2 :=
      expect_le_expect fun e _ => hc e
    _ = (S.card : ℝ) * ∑ s ∈ S, 𝔼 e, (F e s)^2 := by
      rw [← mul_expect, expect_sum_comm]
    _ ≤ (S.card : ℝ) * ∑ _s ∈ S, d^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum hm) (by positivity)
    _ = (S.card : ℝ)^2 * d^2 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hS 2) (sq_nonneg d)

/-- Flatten the independent bits to get the covariance identity for the normalized walk. -/
theorem stdWalk_orth {k n N : ℕ} (hN : N = 2^k) (hn : n = N^2) (c : Fin k → ℝ) :
    (𝔼 e : Bits k n, (∑ i, stdWalk N i e * c i)^2) = ∑ i, (c i)^2 := by
  have hpos : (0 : ℝ) < N := by rw [hN]; positivity
  let a := fun ij : Fin k × Fin n => c ij.1 / (N : ℝ)
  calc
    _ = 𝔼 b : (Fin k × Fin n → Bool), (∑ ij, sgn (b ij) * a ij)^2 := by
      refine Fintype.expect_equiv (Equiv.curry (Fin k) (Fin n) Bool).symm _ _ ?_
      intro e
      rw [Fintype.sum_prod_type]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      unfold stdWalk walk
      rw [Finset.sum_div, Finset.sum_mul]
      refine sum_congr rfl fun j _ => ?_
      change sgn (e i j) / (N : ℝ) * c i = sgn (e i j) * (c i / (N : ℝ))
      ring
    _ = ∑ ij, (a ij)^2 := rad_sq a
    _ = ∑ i, (c i)^2 := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [a, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hn, Nat.cast_pow]
      field_simp

/-- Squared error of the scaled first-order approximation to the conditioning kernel. -/
theorem kernel_err {k n N : ℕ} (hN : N = 2^k) (hn : n = N^2) (v : Fin k → ℝ)
    (hv : ∀ i, |v i| = 1) :
    (𝔼 e : Bits k n, (linKernel N v e - ∑ i, v i * stdWalk N i e)^2) ≤ 1 := by
  have hN' : (0 : ℝ) < N := by rw [hN]; positivity
  have hn' : (n : ℝ) = (N : ℝ)^2 := by rw [hn, Nat.cast_pow]
  have hp : 0 < n := by rw [hn, hN]; positivity
  have hp' : (0 : ℝ) < n := by exact_mod_cast hp
  let f := fun (i : Fin k) (a : Fin n → Bool) => v i * (∑ j, sgn (a j)) / (n : ℝ)
  have hsq : (𝔼 a : (Fin n → Bool), (∑ j, sgn (a j))^2) = (n : ℝ) := by
    simpa using rad_sq (fun _ : Fin n => (1 : ℝ))
  have hf (i : Fin k) : (𝔼 a, (f i a)^2) = 1 / (n : ℝ) := by
    have hv' : (v i)^2 = 1 := by rw [← sq_abs, hv, one_pow]
    simp only [f, div_pow, mul_pow, hv', one_mul]
    rw [← Finset.expect_div, hsq]
    field_simp
  have hsmall : 1 / (n : ℝ) ≤ 1 := by
    rw [div_le_iff₀ hp', one_mul]
    exact_mod_cast (show 1 ≤ n from hp)
  have hu := kernel_tail f (1 / (n : ℝ)) (by positivity) hsmall hf
  have hlin (e : Bits k n) :
      linKernel N v e - (∑ i, v i * stdWalk N i e) =
        (N : ℝ) * ((∏ i, (1 + f i (e i))) - 1 - (∑ i, f i (e i))) := by
    rw [mul_sub, Finset.mul_sum]
    unfold linKernel kernel
    congr 1
    refine sum_congr rfl fun i _ => ?_
    unfold stdWalk walk f
    rw [hn']
    field_simp
  simp_rw [hlin, mul_pow]
  rw [← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg (N : ℝ))).trans ?_
  have hNcast : (2 : ℝ)^k = (N : ℝ) := by exact_mod_cast hN.symm
  rw [hNcast, hn']
  field_simp
  exact le_rfl

end
end Snowflake
