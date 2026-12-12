module

public import PrimeSigns.Parameter
public import PrimeSigns.Kernels

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem parameter_sum {r : ℕ} (t : Fin r → ℤ) (a : ℤ) (u : Fin r → ℤ) :
    factorialSum (fun n => (F (coeff (parameters t) a 0 u) n : ℝ)) =
      (a : ℝ) * factorialSum (fun n => σ 1 n) +
      ∑ i, (u i : ℝ) * factorialSum (signed (fun _ => t i)) := by
  have hσ : HasSum (ft fun n => σ 1 n) (factorialSum fun n => σ 1 n) := by
    simpa only [F_one] using has_F (c := fun _ => 1) (of_bounded (C := 1) (by simp))
  have hε (i) : HasSum (ft (signed (fun _ => t i))) (factorialSum (signed (fun _ => t i))) := by
    have he : signed (fun _ => t i) = fun n => (F (chi (fun _ => t i)) n : ℝ) := funext (expand_sign _)
    rw [he]
    exact has_F (chi_small (t i))
  have H := (hσ.mul_left (a:ℝ)).add (hasSum_sum (s := univ)
    (fun i _ => (hε i).mul_left (u i : ℝ)))
  unfold factorialSum
  apply HasSum.tsum_eq
  refine H.congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp [ft,hn]
  · simp only [ft,ite_eq_right hn,F_linear,Int.cast_zero,zero_mul,add_zero,add_div,sum_div]
    simp_rw [mul_div_assoc]
    rfl

theorem integer_parameters (r : ℕ) (t : Fin r → ℤ) (hd : Function.Injective t)
    (a : ℚ) (u : Fin r → ℚ) (c : ℚ)
    (he : (c:ℝ) + (a : ℝ) * factorialSum (fun n => σ 1 n) +
      (∑ i, (u i : ℝ) * factorialSum (signed (fun _ => t i))) = 0) :
    c = 0 ∧ a = 0 ∧ u = 0 := by
  let D := a.den * ∏ i, (u i).den
  have hp : 0 < D := mul_pos a.pos (prod_pos fun i _ => (u i).pos)
  have hd' : (D : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  obtain ⟨A,hA⟩ := int_clear a (D := D) (dvd_mul_right _ _)
  choose U hU using fun i => int_clear (u i) (D := D)
    (dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j => (u j).den) (mem_univ i)) _)
  have hz : ∀ d > 0, coeff (parameters t) A 0 U d = 0 := by
    intro d hd
    by_contra hn
    have H := irrational_F _ (small_combo t A U) ⟨d,hd,hn⟩
    rw [parameter_sum] at H
    apply H.ne_rat (-((D : ℚ)*c))
    simp only [hA,hU,Rat.cast_neg,Rat.cast_mul,Rat.cast_natCast,mul_assoc,← mul_sum]
    linear_combination (D : ℝ) * he
  obtain ⟨ha,hu⟩ := moments t hd A U hz
  have he1 : a = 0 := by simpa [ha,hd'] using hA.symm
  have he2 : u = 0 := by
    funext i
    simpa [hu,hd'] using (hU i).symm
  exact ⟨by simpa [he1,he2] using he,he1,he2⟩

theorem sigma_psi :
    Irrational (factorialSum (fun n => σ 1 n) - factorialSum (signed (fun _ => 1))) := by
  by_contra hr
  let ε (_ : Fin 1) (_ : ℕ) : ℤ := 1
  have hs : ∀ i, signs (ε i) := fun _ _ _ => Or.inr rfl
  have hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have h := (rational_relation ε hs hd 0 sublinear_zero 1 0 0 (fun _ => -1)).mp
    (by simpa [ε,sub_eq_add_neg] using hr)
  exact one_ne_zero h.1

end PrimeSigns
