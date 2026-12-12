module

public import JordanSums.Degrees

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem refinement (k l M : ℕ) (hm : 0 < M) (d a : Fin l → ℕ) (hd : ∀ i, d i ∣ M)
    (b : Bool → ℕ → Fin l → ℚ) (c : ℚ) :
    (c : ℝ) + (∑ s, ∑ h ∈ range (k+1), ∑ i, (b s h i : ℝ) * classValue s h (d i) (a i)) = 0 ↔
      c = 0 ∧ ∀ s, ∀ h ≤ k, ∀ t < M, (∑ i, if t % d i = a i then b s h i else 0) = 0 := by
  let w (s : Bool) (h n : ℕ) := ∑ i, if n % d i = a i then b s h i else 0
  have hw (s : Bool) (h : ℕ) : Function.Periodic (w s h) M := by
    intro n
    unfold w
    refine sum_congr rfl fun i _ => ?_
    obtain ⟨v,hv⟩ := hd i
    rw [hv, Nat.add_mul_mod_self_left]
  have hs (s : Bool) (h : ℕ) : series s h (w s h) = ∑ i, (b s h i : ℝ) * classValue s h (d i) (a i) := by
    have H := hasSum_sum (s := univ) fun i _ =>
      (class_conv s h (d i) (a i)).hasSum.mul_left (b s h i : ℝ)
    unfold series
    apply HasSum.tsum_eq
    refine H.congr_fun fun n => ?_
    simp only [w, Rat.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  have hz (s : Bool) (h : ℕ) : w s h = 0 ↔ ∀ t < M, w s h t = 0 := by
    constructor
    · intro he t _
      exact congrFun he t
    · intro he
      funext n
      rw [← (hw s h).map_mod_nat n]
      exact he _ (Nat.mod_lt n hm)
  have hr := relation k M w hm (fun s h _ => hw s h) c
  simp only [hs,hz] at hr
  exact hr

end JordanSums
