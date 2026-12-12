module

public import MixedFactorial.Degrees

@[expose] public section
noncomputable section
namespace MixedFactorial
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem residue_polynomial (m : ℕ) (hm : 0 < m) (p : Fin m → Polynomial ℚ) (hp : p ≠ 0) :
    Irrational (∑' n : ℕ, (∑ d ∈ n.divisors,
      (((p ⟨n % m, Nat.mod_lt n hm⟩).eval (d : ℚ) : ℚ) : ℝ)) / n.factorial) := by
  let k := ∑ i, (p i).natDegree
  let a (h : ℕ) (i : Fin m) := (p i).coeff h
  let w (h : ℕ) := tab hm (a h)
  have hd (i) : (p i).natDegree ≤ k := single_le_sum (f := fun t => (p t).natDegree)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  have hn : ∃ h ≤ k, w h ≠ 0 := by
    refine ⟨_,hd i,tab_ne hm (fun hz => ?_)⟩
    apply Polynomial.leadingCoeff_ne_zero.mpr (show p i ≠ 0 from hi)
    simpa [a] using congrFun hz i
  have he (n : ℕ) : (∑ d ∈ n.divisors,
      (((p ⟨n % m, Nat.mod_lt n hm⟩).eval (d : ℚ) : ℚ) : ℝ)) =
      ∑ h ∈ range (k+1), (w h n : ℝ) * σ h n := by
    let j : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
    change (∑ d ∈ n.divisors, (((p j).eval (d : ℚ) : ℚ) : ℝ)) = _
    simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hd j)),
      Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, ArithmeticFunction.sigma_apply,
      Nat.cast_sum, Nat.cast_pow, w, a, tab, mul_sum]
    rw [sum_comm]
  simp_rw [he]
  exact irrational_weighted_series k m w hm (fun h _ => tab_periodic hm (a h)) hn

theorem alternating (k : ℕ) (a b : ℕ → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1),
      ((a h : ℝ) * (∑' n : ℕ, (σ h n : ℝ) / n.factorial) +
       (b h : ℝ) * (∑' n : ℕ, (-1 : ℝ)^n * ((σ h n : ℝ) / n.factorial)))) = 0 ↔
      c = 0 ∧ ∀ h ≤ k, a h = 0 ∧ b h = 0 := by
  let w (h n : ℕ) := a h + b h * (-1 : ℚ)^n
  have hp (h : ℕ) : Function.Periodic (w h) 2 := by
    intro n
    simp [w,pow_add]
  have hs (h : ℕ) : weighted h (w h) =
      (a h : ℝ) * (∑' n : ℕ, (σ h n : ℝ) / n.factorial) +
       (b h : ℝ) * (∑' n : ℕ, (-1 : ℝ)^n * ((σ h n : ℝ) / n.factorial)) := by
    have ht := convergence h 2 (fun n => (-1 : ℚ)^n) (by decide) (by intro n; simp [pow_add])
    push_cast at ht
    refine HasSum.tsum_eq ?_
    refine (((summable_sigma_factorial h).hasSum.mul_left (a h : ℝ)).add
      (ht.hasSum.mul_left (b h : ℝ))).congr_fun fun n => ?_
    unfold w
    push_cast
    ring
  have hz (h : ℕ) : w h = 0 ↔ a h = 0 ∧ b h = 0 := by
    constructor
    · intro he
      have h0 := congrFun he 0
      have h1 := congrFun he 1
      simp [w] at h0 h1
      constructor <;> linarith
    · rintro ⟨ha,hb⟩
      simp [w,ha,hb,funext_iff]
  simpa only [hs,hz] using relation k 2 w (by decide) (fun h _ => hp h) c

end MixedFactorial
