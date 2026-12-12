module

public import PrimeSigns.Primes

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {c h : ℕ → ℤ}

theorem sublinear_zero : sublinear 0 := by
  simp [sublinear]

theorem rational_iff (c h : ℕ → ℤ) (hc : sublinear c) (hh : sublinear h) :
    (¬ Irrational (factorialSum (fun n => (F c n : ℝ) + h n))) ↔
      (∀ᶠ d in atTop, c d = 0) ∧ (∀ d : ℕ, 0 < d → (d : ℤ) ∣ c d) ∧
      (∀ᶠ n in atTop, (h n : ℝ) = -B c (n+1)) := by
  rw [as_sum]
  have eq (hi : ∀ n, ∃ z : ℤ, B c n = z) :
      (¬ Irrational (∑' n, geometricTerm (pert c h) 1 n)) ↔
      (∀ᶠ n in atTop, (h n : ℝ) = -B c (n+1)) := by
    rw [criterion (pert_quiet hc hh) (close c hh) hi]
    constructor <;> intro H <;> filter_upwards [H, eventually_gt_atTop 0] with n hn hp
    · rw [pert,ite_eq_right hp.ne',Int.cast_add,formula] at hn
      linarith
    · rw [pert,ite_eq_right hp.ne',Int.cast_add,formula,hn,sub_eq_add_neg]
  constructor
  · intro hr
    have hi := integral_B hc hh hr
    have hd := integral_c hi
    refine ⟨?_,?_,(eq hi).mp hr⟩
    · filter_upwards [eventually_zero_of_int hc (Eventually.of_forall hd), eventually_gt_atTop 0]
        with n hn hp
      exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp hn).resolve_right (Nat.cast_ne_zero.mpr hp.ne'))
    · intro d hp
      obtain ⟨z,hz⟩ := hd d
      refine ⟨z,?_⟩
      rw [div_eq_iff (Nat.cast_ne_zero.mpr hp.ne'), mul_comm] at hz
      exact_mod_cast hz
  · rintro ⟨_,hd,he⟩
    suffices hi : ∀ n, ∃ z : ℤ, B c n = z from (eq hi).mpr he
    intro n
    apply sum_int
    intro d hd'
    have hp := Nat.pos_of_mem_divisors hd'
    obtain ⟨z,hz⟩ := hd d hp
    exact ⟨z,by rw [hz,Int.cast_mul,Int.cast_natCast,mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hp.ne')]⟩

theorem recover_zero (hz : ∀ᶠ n in atTop, c n = 0) (hb : ∀ᶠ n in atTop, B c (n+1) = 0)
    (m : ℕ) (hm : 0 < m) : B c m = 0 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hz
  obtain ⟨L,hL⟩ := eventually_atTop.1 hb
  obtain ⟨p,hp,h⟩ := Nat.exists_infinite_primes (N + L + m + 1)
  have ht := Nat.le_mul_of_pos_left p hm
  have he := hL (m*p-1) (by omega)
  rw [Nat.sub_add_cancel (by omega),prime_formula c hm h (by omega)] at he
  have h0 : ∑ d ∈ m.divisors, (c (d*p) : ℝ) / (d*p : ℕ) = 0 := by
    refine sum_eq_zero fun d hd => ?_
    have := Nat.le_mul_of_pos_left p (Nat.pos_of_mem_divisors hd)
    simp [hN (d*p) (by omega)]
  rwa [h0,add_zero] at he

theorem irrational_F (c : ℕ → ℤ) (hc : sublinear c) (hn : ∃ d > 0, c d ≠ 0) :
    Irrational (factorialSum (fun n => (F c n : ℝ))) := by
  by_contra H
  have hr := (rational_iff c 0 hc sublinear_zero).mp (by simpa using H)
  have hb : ∀ᶠ n in atTop, B c (n+1) = 0 := by simpa using hr.2.2
  suffices hz : ∀ d, 0 < d → c d = 0 by
    obtain ⟨d,hd,h⟩ := hn
    exact h (hz _ hd)
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    have he := recover_zero hr.1 hb d hd
    unfold B at he
    rw [sum_eq_single_of_mem d (Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩)] at he
    · exact Int.cast_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right (Nat.cast_ne_zero.mpr hd.ne'))
    · intro a ha hne
      have h := ih a (lt_of_le_of_ne (Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors ha)) hne)
        (Nat.pos_of_mem_divisors ha)
      simp [h]

end PrimeSigns
