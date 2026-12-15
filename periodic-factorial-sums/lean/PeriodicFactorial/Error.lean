module

public import PeriodicFactorial.Limit

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open DigitGrid FactorialTail Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k m Q A r : ℕ}

theorem grows (A : ℕ) (hQ : 0 < Q) : Tendsto (fun t : ℕ => Q*t+A) atTop atTop := by
  exact (tendsto_add_atTop_nat A).comp (tendsto_id.const_mul_atTop' hQ)

theorem unscale {f : ℕ → ℝ} {x : ℕ → ℕ} (hx : Tendsto x atTop atTop)
    (h : Tendsto (fun t => (x t : ℝ) * f t) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  refine (h.div_atTop (tendsto_natCast_atTop_atTop.comp hx)).congr' ?_
  filter_upwards [hx.eventually (eventually_gt_atTop 0)] with t ht
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr ht.ne')

theorem vertex_limit (hQ : 0 < Q) (ha : ∀ t, Aligned k m r (Q*t+A)) (e : Point k)
    {E : ℕ → ℝ} (hE : Tendsto (fun n : ℕ => ((n : ℝ)+1) * E n) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => ((Q*t+A : ℕ) : ℝ) * E (idx m (Q*t+A) e)) atTop (𝓝 0) := by
  have hE' : Tendsto E atTop (𝓝 0) := unscale (tendsto_add_atTop_nat 1) (by simpa using hE)
  have hs := (idx_limit m e).comp (grows A hQ)
  have h := ((hE.comp hs).const_mul (slope m e : ℝ)).add
    ((hE'.comp hs).const_mul ((offset m e : ℝ) - slope m e))
  simp only [mul_zero, add_zero, Function.comp_apply] at h
  refine h.congr' ?_
  filter_upwards [(grows A hQ).eventually (eventually_ge_atTop (offset m e))] with t ht
  have hcast : (slope m e : ℝ) * idx m (Q*t+A) e + offset m e = ((Q*t+A : ℕ) : ℝ) := by
    exact_mod_cast factored (ha t) e ht
  rw [← hcast]
  ring

theorem error_limit (hQ : 0 < Q) (ha : ∀ t, Aligned k m r (Q*t+A)) {E : ℕ → ℝ}
    (hE : Tendsto (fun n : ℕ => ((n : ℝ)+1) * E n) atTop (𝓝 0)) :
    Tendsto (fun t : ℕ => ((Q*t+A : ℕ) : ℝ) * combine k m E (Q*t+A)) atTop (𝓝 0) := by
  have h := tendsto_finsetSum univ fun e _ =>
    (vertex_limit hQ ha e hE).const_mul ((weight k e : ℝ) * (σ k (slope m e) : ℝ))
  simp only [combine, mul_sum]
  simpa only [mul_zero, zero_mul, sum_const_zero, mul_assoc, mul_left_comm, mul_comm] using h

theorem integral_limit (hQ : 0 < Q) (ha : ∀ t, Aligned k m r (Q*t+A))
    {T : ℕ → ℝ} {C : ℝ}
    (hi : ∀ᶠ n : ℕ in atTop, n ≡ r [MOD m] → ∃ z : ℤ, C * T n = z) :
    ∀ᶠ t : ℕ in atTop, ∃ z : ℤ, C * combine k m T (Q*t+A) = z := by
  classical
  have hz : ∀ᶠ t : ℕ in atTop, ∀ e : Point k, ∃ z : ℤ, C * T (idx m (Q*t+A) e) = z := by
    refine eventually_all.mpr fun e => ?_
    filter_upwards [(grows A hQ).eventually (eventually_ge_atTop (offset m e)),
      ((idx_limit m e).comp (grows A hQ)).eventually hi] with t ht ht'
    exact ht' (idx_mod (ha t) e ht)
  filter_upwards [hz] with t ht
  choose z he using ht
  refine ⟨∑ e : Point k, weight k e * σ k (slope m e) * z e, ?_⟩
  simp only [combine, mul_sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast, ← he]
  exact sum_congr rfl fun e _ => by ring

end PeriodicFactorial
