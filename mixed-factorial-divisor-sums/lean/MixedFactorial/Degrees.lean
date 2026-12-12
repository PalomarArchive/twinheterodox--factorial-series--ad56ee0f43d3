module

public import MixedFactorial.Weights

@[expose] public section
noncomputable section
namespace MixedFactorial
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem classes (k m : ℕ) (hm : 0 < m) (a : ℕ → Fin m → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1), ∑ i : Fin m, (a h i : ℝ) * classSum h m i) = 0 ↔
      c = 0 ∧ ∀ h ≤ k, a h = 0 := by
  have he (h : ℕ) : tab hm (a h) = 0 ↔ a h = 0 :=
    ⟨fun hy => Classical.byContradiction fun hn => tab_ne hm hn hy, fun hy => by simp [hy, tab, funext_iff]⟩
  simpa only [regroup, he] using
    relation k m (fun h => tab hm (a h)) hm (fun h _ => tab_periodic hm (a h)) c

theorem degrees (k : ℕ) (a : ℕ → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1), (a h : ℝ) *
      ∑' n : ℕ, (σ h n : ℝ) / n.factorial) = 0 ↔ c = 0 ∧ ∀ h ≤ k, a h = 0 := by
  have hp (h : ℕ) : Function.Periodic (fun _ : ℕ => a h) 1 := fun _ => rfl
  have he (h : ℕ) : (fun _ : ℕ => a h) = 0 ↔ a h = 0 := by simp [funext_iff]
  have hs (h : ℕ) : weighted h (fun _ => a h) =
      (a h : ℝ) * ∑' n : ℕ, (σ h n : ℝ) / n.factorial := tsum_mul_left
  simpa only [hs,he] using relation k 1 (fun h _ => a h) one_pos (fun h _ => hp h) c

theorem polynomial (p : Polynomial ℚ) (hp : p ≠ 0) :
    Irrational (∑' n : ℕ, (∑ d ∈ n.divisors, ((p.eval (d : ℚ) : ℚ) : ℝ)) / n.factorial) := by
  let w (h _n : ℕ) := p.coeff h
  have hn : ∃ h ≤ p.natDegree, w h ≠ 0 := by
    refine ⟨p.natDegree,le_rfl,fun hz => ?_⟩
    have hh := congrFun hz 0
    exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (by simpa [w] using hh)
  have he (n : ℕ) : (∑ d ∈ n.divisors, ((p.eval (d : ℚ) : ℚ) : ℝ)) =
      ∑ h ∈ range (p.natDegree+1), (w h n : ℝ) * σ h n := by
    simp only [Polynomial.eval_eq_sum_range, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow,
      Rat.cast_natCast, ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow, w, mul_sum]
    rw [sum_comm]
  simp_rw [he]
  exact irrational_weighted_series p.natDegree 1 w one_pos (fun _ _ _ => rfl) hn

theorem example_sum :
    Irrational (∑' n : ℕ, ((σ 5 n : ℝ) + σ 2 n) / n.factorial) := by
  let w (h _n : ℕ) : ℚ := if h = 5 ∨ h = 2 then 1 else 0
  have he (n : ℕ) : (σ 5 n : ℝ) + σ 2 n =
      ∑ h ∈ range (5+1), (w h n : ℝ) * σ h n := by
    norm_num [sum_range_succ,w,add_comm]
  simp_rw [he]
  exact irrational_weighted_series 5 1 w one_pos (fun _ _ _ => rfl)
    ⟨5,le_rfl,fun hz => by simpa [w] using congrFun hz 0⟩

end MixedFactorial
