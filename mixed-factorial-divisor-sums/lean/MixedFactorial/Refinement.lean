module

public import MixedFactorial.Weights

@[expose] public section
noncomputable section
namespace MixedFactorial
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem refinement (k l M : ℕ) (hm : 0 < M) (d a : Fin l → ℕ) (hd : ∀ i, d i ∣ M)
    (b : ℕ → Fin l → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ h ∈ range (k+1), ∑ i, (b h i : ℝ) * classSum h (d i) (a i)) = 0 ↔
      c = 0 ∧ ∀ h ≤ k, ∀ t < M, (∑ i, if t % d i = a i then b h i else 0) = 0 := by
  let w (h n : ℕ) := ∑ i, if n % d i = a i then b h i else 0
  have hw (h : ℕ) : Function.Periodic (w h) M := by
    intro n
    unfold w
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨v,hv⟩ := hd i
    rw [hv, Nat.add_mul_mod_self_left]
  have hs (h : ℕ) : weighted h (w h) = ∑ i, (b h i : ℝ) * classSum h (d i) (a i) := by
    have H := hasSum_sum (s := univ) fun i _ =>
      (class_convergence h (d i) (a i)).hasSum.mul_left (b h i : ℝ)
    unfold weighted
    apply HasSum.tsum_eq
    refine H.congr_fun fun n => ?_
    simp only [w, Rat.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  have hz (h : ℕ) : w h = 0 ↔ ∀ t < M, w h t = 0 := by
    constructor
    · intro he t _
      exact congrFun he t
    · intro he
      funext n
      rw [← (hw h).map_mod_nat n]
      exact he _ (Nat.mod_lt n hm)
  have hr := relation k M w hm (fun h _ => hw h) c
  simp only [hs,hz] at hr
  exact hr

end MixedFactorial
