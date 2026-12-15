module

public import MixedFactorial.Limit

@[expose] public section
noncomputable section
namespace MixedFactorial
open PeriodicFactorial Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m r : ℕ}

def blocks (k : ℕ) (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ range (k+1), FactorialTail.series h (w h) n

theorem obstruction (hk : 0 < k) (hm : 0 < m) {w : ℕ → ℕ → ℝ}
    (hb : ∀ h ≤ k, ∀ j, ‖w h j‖ ≤ 1) (hw : w k k ≠ 0) {C : ℝ} (hc : C ≠ 0)
    (hi : ∀ᶠ n : ℕ in atTop, n ≡ r [MOD m] → ∃ z : ℤ, C * blocks k w n = z) :
    False := by
  obtain ⟨u, ⟨e,he⟩,hu⟩ := kernel k m
  let v : Vertex k → ℝ := fun e => u e
  obtain ⟨Q,A,hQ,ha⟩ := progression (dim k) r hm
  let x (t : ℕ) := Q*t+A
  let F (n : ℕ) := ∑ h ∈ range (k+1), FactorialTail.polynomialPart h (w h) n
  let E (n : ℕ) := blocks k w n - F n
  let U (t : ℕ) := mix m v (blocks k w) (x t)
  have hx : Tendsto x atTop atTop := grows A hQ
  have hsplit : ∀ᶠ t in atTop, U t = small m v (w k) (x t) + mix m v E (x t) := by
    have hoff : ∀ᶠ t in atTop, ∀ e : Vertex k, offset m (embed e) ≤ x t :=
      eventually_all.mpr fun e => hx.eventually (eventually_ge_atTop _)
    filter_upwards [hoff] with t ht
    change mix m v _ (Q*t+A) = small m v _ (Q*t+A) + mix m v E (Q*t+A)
    rw [← reduce (ha t) ht hu w]
    simp only [E, F, v, mix, mul_sub, sum_sub_distrib, add_sub_cancel]
  have hE : Tendsto (fun t => (x t : ℝ) * mix m v E (x t)) atTop (𝓝 0) := by
    apply error hQ ha
    simp only [E, blocks, F, ← sum_sub_distrib, mul_sum]
    simpa only [sum_const_zero] using tendsto_finsetSum (range (k+1)) fun h hh =>
      FactorialTail.weighted_estimate h (fun _ => w h) (fun _ => hb h (Nat.le_of_lt_succ (mem_range.mp hh)))
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := ((shrinks m v (w k)).comp hx).add (unscale hx hE)
    rw [zero_add] at h
    exact h.congr' (hsplit.mono fun _ h => h.symm)
  have hCU : Tendsto (fun t => C * U t) atTop (𝓝 0) := by simpa using hU.const_mul C
  have hz := FactorialTail.zero_of_discrete_limit hCU (integer hQ ha u hi)
  apply survives hk hm (u := v) (e := e) (Int.cast_ne_zero.mpr he) hw hQ A
  have h := (((scaled m v (w k)).comp hx).add hE).neg
  rw [zero_add, neg_zero] at h
  refine h.congr' ?_
  filter_upwards [hz, hsplit] with t ht hs
  have hv := (mul_eq_zero.mp ht).resolve_left hc
  rw [hs] at hv
  simp only [Function.comp_apply, show Q*t+A = x t from rfl]
  rw [eq_neg_of_add_eq_zero_left hv]
  ring

end MixedFactorial
