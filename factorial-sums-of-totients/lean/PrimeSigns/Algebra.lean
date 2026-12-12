module

public import PrimeSigns.Orthogonal

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {r : ℕ} {ε : Fin r → ℕ → ℤ} {h : ℕ → ℤ}

theorem of_bounded {c : ℕ → ℤ} {C : ℝ} (hb : ∀ n, ‖(c n : ℝ)‖ ≤ C) : sublinear c := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (tendsto_const_nhds (x := C) |>.div_atTop tendsto_natCast_atTop_atTop)
  rw [norm_div,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right (hb n) (by positivity)

theorem sub_coeff (hs : ∀ i, signs (ε i)) (a b : ℤ) (u : Fin r → ℤ) :
    sublinear (coeff ε a b u) := by
  refine of_bounded (C := ‖(a : ℝ)‖ + ‖(b : ℝ)‖ + ∑ i, ‖(u i : ℝ)‖) fun n => ?_
  simp only [coeff,Int.cast_add,Int.cast_sum,Int.cast_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · split <;> simp
  · refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (chi_bound (hs i) n)

theorem sub_mul (hh : sublinear h) (z : ℤ) : sublinear (fun n => z * h n) := by
  simpa only [sublinear,Int.cast_mul,mul_div_assoc,mul_zero] using hh.const_mul (z : ℝ)

def delta (n : ℕ) : ℤ := if n = 1 then 1 else 0

theorem F_one (n : ℕ) : (F (fun _ => 1) n : ℝ) = (σ 1 n : ℝ) := by
  have he := Nat.sum_div_divisors n (fun d => (d : ℝ))
  simpa only [F,ArithmeticFunction.sigma_apply, pow_one,Int.cast_sum,Int.cast_mul, Int.cast_one,
    mul_one,Int.cast_natCast,Nat.cast_sum] using he

theorem F_delta (n : ℕ) : (F delta n : ℝ) = n := by
  by_cases hn : n = 0
  · simp [F,hn]
  rw [F,sum_eq_single_of_mem 1 (Nat.one_mem_divisors.mpr hn)]
  · simp [delta]
  · intro d _ hd
    simp [delta,hd]

theorem F_linear (ε : Fin r → ℕ → ℤ) (a b : ℤ) (u : Fin r → ℤ) (n : ℕ) :
    (F (coeff ε a b u) n : ℝ) =
      (a : ℝ) * σ 1 n + (b : ℝ) * n + ∑ i, (u i : ℝ) * signed (ε i) n := by
  have hδ (d : ℕ) : (if d = 1 then b else 0) = b * delta d := by simp [delta]
  rw [← F_one, ← F_delta n]
  simp only [expand_sign,F,coeff,hδ, Int.cast_sum,Int.cast_mul, Int.cast_add, Int.cast_one,
    Int.cast_natCast,mul_add,mul_sum,sum_add_distrib]
  rw [sum_comm (s := univ)]
  simp only [mul_one]
  congr 1
  · congr 1 <;> refine sum_congr rfl fun d _ => ?_ <;> ring
  · exact sum_congr rfl fun d _ => sum_congr rfl fun i _ => by ring

def ft (f : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else f n / n.factorial

theorem has_F {c : ℕ → ℤ} (hc : sublinear c) :
    HasSum (ft fun n => F c n) (factorialSum fun n => F c n) := by
  have hs := summable (pert_quiet hc sublinear_zero)
  have ht : Summable (ft fun n => F c n) := by
    refine hs.congr fun n => ?_
    by_cases hn : n = 0 <;> simp [geometricTerm,pert,ft,hn,F]
  exact ht.hasSum

theorem has_h (hh : sublinear h) :
    HasSum (ft fun n => h n) (factorialSum fun n => h n) := by
  have hs := summable (pert_quiet sublinear_zero hh)
  have ht : Summable (ft fun n => h n) := by
    refine hs.congr fun n => ?_
    by_cases hn : n = 0 <;> simp [geometricTerm,pert,ft,hn,F]
  exact ht.hasSum

theorem has_e : HasSum (ft fun n => n) (Real.exp 1) := by
  have he : Real.exp 1 = ∑' n : ℕ, 1 / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    simp
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one,ft,ite_true,sub_zero,he]
  refine exp_summable.hasSum.congr_fun fun n => ?_
  rw [ite_eq_right (Nat.succ_ne_zero n),Nat.factorial_succ,Nat.cast_mul]
  field_simp

end PrimeSigns
