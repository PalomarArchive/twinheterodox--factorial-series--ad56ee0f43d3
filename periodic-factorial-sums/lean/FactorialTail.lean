module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace FactorialTail
open Finset Filter
open scoped Topology

def summand (a : ℕ → ℤ) (j : ℕ) : ℝ := (a j : ℝ) / j.factorial

def remainder (a : ℕ → ℤ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ) * ((∑' j, summand a j) - ∑ j ∈ range (n+1), summand a j)

theorem tail_sum (a : ℕ → ℤ) (hs : Summable (summand a)) (n : ℕ) :
    HasSum (fun j : ℕ => (a (n+(j+1)) : ℝ) / (n+1).ascFactorial (j+1)) (remainder a n) := by
  unfold remainder
  rw [← hs.sum_add_tsum_nat_add (n+1), add_sub_cancel_left]
  refine (((summable_nat_add_iff (n+1)).mpr hs).hasSum.mul_left (n.factorial : ℝ)).congr_fun ?_
  intro j
  rw [summand, show j+(n+1) = n+(j+1) by omega, ← Nat.factorial_mul_ascFactorial, Nat.cast_mul]
  rw [← div_div, mul_div_assoc', mul_div_cancel₀ _ (by positivity : (n.factorial : ℝ) ≠ 0)]

private theorem clear_factor {d m : ℕ} (hd : 0 < d) (h : d ∣ m) (a : ℤ) :
    (m : ℝ) * ((a : ℝ) / d) = ((↑(m / d : ℕ) * a : ℤ) : ℝ) := by
  simp only [Int.cast_mul, Int.cast_natCast]
  have he : ((m / d : ℕ) : ℝ) * d = m := by exact_mod_cast Nat.div_mul_cancel h
  rw [← he, mul_assoc, mul_div_cancel₀ _ (by positivity : (d : ℝ) ≠ 0)]

theorem eventually_integer (a : ℕ → ℤ) (hr : ¬ Irrational (∑' j, summand a j)) :
    ∀ᶠ n in atTop, ∃ z : ℤ, remainder a n = z := by
  rw [Irrational, not_not] at hr
  obtain ⟨q,hq⟩ := hr
  filter_upwards [eventually_ge_atTop q.den] with n hn
  refine ⟨(↑(n.factorial / q.den : ℕ) : ℤ) * q.num -
    ∑ j ∈ range (n+1), (↑(n.factorial / j.factorial : ℕ) : ℤ) * a j, ?_⟩
  rw [remainder, ← hq, Rat.cast_def, mul_sub, mul_sum, Int.cast_sub, Int.cast_sum,
    clear_factor q.den_pos (Nat.dvd_factorial q.den_pos hn)]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  exact clear_factor (Nat.factorial_pos j) (Nat.factorial_dvd_factorial
    (Nat.le_of_lt_succ (mem_range.mp hj))) (a j)

theorem zero_of_discrete_limit {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0))
    (hint : ∀ᶠ n in atTop, ∃ z : ℤ, x n = z) : ∀ᶠ n in atTop, x n = 0 := by
  filter_upwards [hint, hx.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    hx.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with n h hu hl
  obtain ⟨z,hz⟩ := h
  rw [hz] at hu hl ⊢
  have hup : z < 1 := by exact_mod_cast hu
  have hlo : -1 < z := by exact_mod_cast hl
  exact_mod_cast (show z = 0 by omega)

end FactorialTail
