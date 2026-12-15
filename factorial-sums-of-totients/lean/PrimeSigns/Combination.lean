module

public import PrimeSigns.Algebra
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section
noncomputable section
namespace PrimeSigns
open FactorialTail Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {r : ℕ} {ε : Fin r → ℕ → ℤ} {h : ℕ → ℤ}

theorem combination (hs : ∀ i, signs (ε i)) (hh : sublinear h) (a b z : ℤ) (u : Fin r → ℤ) :
    factorialSum (fun n => (F (coeff ε a b u) n : ℝ) + ((z * h n : ℤ) : ℝ)) =
      (a : ℝ) * factorialSum (fun n => σ 1 n) + (b : ℝ) * Real.exp 1 +
      (∑ i, (u i : ℝ) * factorialSum (signed (ε i))) + (z : ℝ) * factorialSum (fun n => h n) := by
  have hσ : HasSum (ft fun n => σ 1 n) (factorialSum fun n => σ 1 n) := by
    simpa only [F_one] using has_F (c := fun _ => 1) (of_bounded (C := 1) (by simp))
  have hε (i) : HasSum (ft (signed (ε i))) (factorialSum (signed (ε i))) := by
    have he : signed (ε i) = fun n => (F (chi (ε i)) n : ℝ) := funext (expand_sign _)
    rw [he]
    exact has_F (of_bounded (chi_bound (hs i)))
  have H := (((hσ.mul_left (a:ℝ)).add (has_e.mul_left (b:ℝ))).add
    (hasSum_sum (s := univ) (fun i _ => (hε i).mul_left (u i : ℝ)))).add
    ((has_h hh).mul_left (z:ℝ))
  unfold factorialSum
  apply HasSum.tsum_eq
  refine H.congr_fun fun n => ?_
  by_cases hn : n = 0
  · simp [ft,hn]
  · simp only [ft,ite_eq_right hn,F_linear,Int.cast_mul,add_div,sum_div]
    simp_rw [mul_div_assoc]

theorem remaining (b : ℤ) {a : ℤ} (ha : a = 0) {u : Fin r → ℤ} (hu : u = 0) {n : ℕ} (hn : 0 < n) :
    B (coeff ε a b u) n = b := by
  rw [B,sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hn.ne')]
  · simp [coeff,ha,hu]
  · intro d _ hd
    simp [coeff,ha,hu,hd]

theorem rational_relation (ε : Fin r → ℕ → ℤ) (hs : ∀ i, signs (ε i))
    (hd : ∀ i j, i ≠ j → ∃ p, Nat.Prime p ∧ ε i p ≠ ε j p)
    (h : ℕ → ℤ) (hh : sublinear h) (a b z : ℤ) (u : Fin r → ℤ) :
    (¬ Irrational ((a : ℝ) * factorialSum (fun n => σ 1 n) + (b : ℝ) * Real.exp 1 +
      (∑ i, (u i : ℝ) * factorialSum (signed (ε i))) + (z : ℝ) * factorialSum (fun n => h n))) ↔
      a = 0 ∧ u = 0 ∧ ∀ᶠ n in atTop, z * h n = -b := by
  rw [← combination hs hh, rational_iff _ _ (sub_coeff hs a b u) (sub_mul hh z)]
  constructor
  · rintro ⟨hd',_,he⟩
    obtain ⟨ha,hu⟩ := identify hs hd hd'
    refine ⟨ha,hu,?_⟩
    filter_upwards [he] with n hn
    rw [remaining b ha hu (Nat.succ_pos _)] at hn
    exact_mod_cast hn
  · rintro ⟨ha,hu,he⟩
    refine ⟨?_,?_,?_⟩
    · filter_upwards [eventually_gt_atTop 1] with d hd'
      simp [coeff,ha,hu,hd'.ne']
    · intro d _
      by_cases ht : d = 1 <;> simp [coeff,ha,hu,ht]
    · filter_upwards [he] with n hn
      rw [remaining b ha hu (Nat.succ_pos _),hn,Int.cast_neg]

end PrimeSigns
