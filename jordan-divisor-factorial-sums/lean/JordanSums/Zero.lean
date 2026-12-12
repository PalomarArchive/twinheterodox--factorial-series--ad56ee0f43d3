module

public import JordanSums.Series

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

theorem tau_grows {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    σ 0 n < σ 0 (n*(m+1)) := by
  rw [ArithmeticFunction.sigma_zero_apply,ArithmeticFunction.sigma_zero_apply]
  have h : n < n*(m+1) := lt_mul_of_one_lt_right hn (by omega)
  apply card_lt_card
  constructor
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (dvd_mul_right _ _),by omega⟩
  · intro hs
    have h' := Nat.dvd_of_mem_divisors (hs (Nat.mem_divisors_self (n*(m+1)) (by omega)))
    exact h.not_ge (Nat.le_of_dvd hn h')

theorem base_case (m : ℕ) (w : Bool → ℕ → ℕ → ℚ) (hm : 0 < m)
    (hw : ∀ b, ∀ h ≤ 0, Function.Periodic (w b h) m)
    (hr : ¬ Irrational (∑ b, ∑ h ∈ range (0+1), series b h (w b h))) :
    ∀ b, w b 0 = 0 := by
  obtain ⟨D,a,hd,he⟩ := clear_all hm hw
  obtain ⟨M,hM,hb⟩ := bound_all hm hw
  have ha : PrimeSigns.sublinear a := by
    have ht (b : Bool) : Tendsto (fun n : ℕ => (w b 0 n : ℝ) * term b 0 n / n) atTop (𝓝 0) := by
      have lim := (divided_phi b 0 0).const_mul M
      simp only [phi,add_zero,pow_zero,div_one,mul_zero] at lim
      refine squeeze_zero_norm (fun n => ?_) lim
      rw [mul_div_assoc,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (term b 0 n : ℝ) / n)]
      exact mul_le_mul_of_nonneg_right (hb b 0 le_rfl n) (by positivity)
    have H := (tendsto_finsetSum univ fun b _ => ht b).const_mul (D:ℝ)
    simpa only [PrimeSigns.sublinear,he,Nat.zero_add,sum_range_one,mul_div_assoc,sum_div,sum_const_zero,mul_zero] using H
  have hs : PrimeSigns.factorialSum (fun n => (PrimeSigns.F 0 n : ℝ) + a n) =
      (D:ℝ) * ∑ b, ∑ h ∈ range (0+1), series b h (w b h) := by
    refine HasSum.tsum_eq (((sum_formula hm hw).mul_left (D:ℝ)).congr_fun fun n => ?_)
    by_cases hn : n = 0
    · simp [hn,term_zero]
    simp [PrimeSigns.F,hn,he,mul_div_assoc]
  have hz := (PrimeSigns.rational_iff 0 a PrimeSigns.sublinear_zero ha).mp (by
    rw [hs]; exact fun hi => hr (Irrational.of_natCast_mul D hi))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hz.2.2
  have eq (n : ℕ) (hn : N < n) : (w true 0 n : ℝ) + (w false 0 n : ℝ) * σ 0 n = 0 := by
    have h := hN n hn.le
    rw [he] at h
    have he' : (D:ℝ) * ((w true 0 n : ℝ) + (w false 0 n : ℝ) * σ 0 n) = 0 := by
      simpa [PrimeSigns.B,Fintype.sum_bool,term,show n ≠ 0 by omega] using h
    exact (mul_eq_zero.mp he').resolve_left (by positivity)
  intro b
  funext r
  let n := r + (N+1)*m
  have hn : N < n := by have := Nat.le_mul_of_pos_right (N+1) hm;unfold n;omega
  have hp : 0 < n := by omega
  have h₁ := eq n hn
  have h₂ := eq (n*(m+1)) (hn.trans_le (Nat.le_mul_of_pos_right _ (by omega)))
  have per (s : Bool) : w s 0 (n*(m+1)) = w s 0 n := by
    have hv := hw s 0 le_rfl
    rw [← hv.map_mod_nat (n*(m+1)),← hv.map_mod_nat n]
    simp [mul_add,add_comm]
  rw [per true,per false] at h₂
  have hdif : (σ 0 n : ℝ) < (σ 0 (n*(m+1)) : ℝ) := by exact_mod_cast tau_grows hp hm
  have h0 : (w false 0 n : ℝ) = 0 :=
    (mul_eq_zero.mp (show (w false 0 n : ℝ) * (↑(σ 0 n) - ↑(σ 0 (n*(m+1)))) = 0 by linarith)).resolve_right
      (sub_ne_zero.mpr hdif.ne)
  have hv := hw b 0 le_rfl
  have hn' : w b 0 r = w b 0 n := by
    rw [← hv.map_mod_nat r,← hv.map_mod_nat n]
    simp [n]
  rw [hn',Pi.zero_apply]
  apply Rat.cast_injective (α := ℝ)
  rw [Rat.cast_zero]
  rw [h0,zero_mul,add_zero] at h₁
  cases b
  · exact h0
  · exact h₁

end JordanSums
