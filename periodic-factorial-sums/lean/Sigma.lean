module
public import DivisorDensity
public import FactorialTail
public import PeriodicFactorial.Defs

@[expose] public section
noncomputable section
namespace FactorialTail
open Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem sigma_series (k : ℕ) :
    Summable (fun n : ℕ => (σ k n : ℝ) / n.factorial) := by
  refine (Real.summable_pow_div_factorial (2^(k+1))).of_norm_bounded fun n => ?_
  rw [Real.norm_of_nonneg (by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hp : n ≤ 2^n := (Nat.lt_two_pow_self).le
  rw [← pow_mul, mul_comm, pow_mul]
  exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ k n).trans (Nat.pow_le_pow_left hp (k+1))

def normalized (k n : ℕ) : ℝ := (σ k n : ℝ) / (n : ℝ)^k

theorem normalized_decay (k : ℕ) :
    Tendsto (fun n : ℕ => normalized k n / n) atTop (𝓝 0) := by
  apply squeeze_zero (fun n => by unfold normalized; positivity) _ divisor_density
  intro n
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  by_cases h : n = 0
  · simp [normalized,h]
  have hb : σ k n ≤ #n.divisors * n^k := by
    rw [ArithmeticFunction.sigma_apply]
    calc
      _ ≤ ∑ _d ∈ n.divisors, n^k :=
        sum_le_sum fun _ hd => Nat.pow_le_pow_left (Nat.divisor_le hd) k
      _ = _ := by simp
  rw [normalized, div_le_iff₀ (by positivity : 0 < (n:ℝ)^k)]
  exact_mod_cast hb

end FactorialTail
