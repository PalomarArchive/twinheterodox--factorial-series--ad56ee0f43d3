module

public import PrimeSigns.Independence
public import Mathlib.LinearAlgebra.Vandermonde

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem chi_growth (t : ℤ) :
    ∃ C : ℝ, ∀ n : ℕ, (chi (fun _ => t) n : ℝ)^2 ≤ C * n := by
  let T := t.natAbs^2
  let c := (T:ℝ) + 1
  have hc : 1 ≤ c := by unfold c; simp
  have ht : (t:ℝ)^2 = T := by simp [T]
  let loss (p : ℕ) : ℝ := if p ≤ T then c else 1
  refine ⟨c^(T+1),fun n => ?_⟩
  unfold chi
  split
  next he =>
    have hb : (∏ p ∈ n.primeFactors, loss p) ≤ c^(T+1) := by
      let S := n.primeFactors.filter (fun p => p ≤ T)
      have hs : S ⊆ range (T+1) := fun p h =>
        mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)
      have hh : S.card ≤ T+1 := by simpa using card_le_card hs
      unfold loss
      rw [← prod_filter,prod_const]
      exact pow_le_pow_right₀ hc hh
    rw [Int.cast_prod,← prod_pow]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, loss p * (p:ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun p hp => ?_)
        have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
        rw [ht]
        unfold loss
        split
        · exact (show (T:ℝ) ≤ c by unfold c; linarith).trans (le_mul_of_one_le_right (by linarith) h1)
        · rename_i h
          rw [one_mul]
          exact_mod_cast le_of_not_ge h
      _ ≤ _ := by
        rw [prod_mul_distrib,← Nat.cast_prod,he]
        exact mul_le_mul_of_nonneg_right hb (by positivity)
  next =>
    have hc0 : 0 < c := by linarith
    simp
    positivity

theorem chi_small (t : ℤ) : sublinear (chi (fun _ => t)) := by
  obtain ⟨C,hC⟩ := chi_growth t
  have hl : Tendsto (fun n : ℕ => ((chi (fun _ => t) n : ℝ) / n)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_
      (tendsto_const_nhds (x := C) |>.div_atTop tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (0:ℝ) < n := by positivity
    rw [div_pow]
    field_simp
    rw [mul_comm (n : ℝ) C]
    exact hC n
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hl.sqrt

variable {r : ℕ}
def parameters (t : Fin r → ℤ) (i : Fin r) : ℕ → ℤ := fun _ => t i

theorem small_combo (t : Fin r → ℤ) (a : ℤ) (u : Fin r → ℤ) :
    sublinear (coeff (parameters t) a 0 u) := by
  have hl := tendsto_finsetSum univ fun i _ => sub_mul (chi_small (t i)) (u i)
  have ha := tendsto_const_nhds (x := (a : ℝ)) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simp only [sublinear,coeff,ite_self,add_zero, Int.cast_add,Int.cast_sum,add_div,sum_div]
  simpa only [sum_const_zero,add_zero] using! ha.add hl

theorem moments (t : Fin r → ℤ) (hd : Function.Injective t) (a : ℤ) (u : Fin r → ℤ)
    (hc : ∀ d > 0, coeff (parameters t) a 0 u d = 0) :
    a = 0 ∧ u = 0 := by
  have ha : a = 0 := by
    simpa [coeff,chi_sq Nat.prime_two] using hc (2*2) (by decide)
  refine ⟨ha,Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hd (fun j => ?_)⟩
  obtain ⟨S,hS,hj⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq j.val
  have hp : ∀ p ∈ S, Nat.Prime p := fun _ h => hS h
  have he := hc (∏ p ∈ S, p) (prod_pos fun _ h => (hp _ h).pos)
  simpa only [coeff,ite_self,ha,add_zero,zero_add,chi_prod hp,parameters,prod_const,hj] using he

end PrimeSigns
