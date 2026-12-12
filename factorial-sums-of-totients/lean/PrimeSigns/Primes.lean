module

public import PrimeSigns.Growth

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {c h : ℕ → ℤ} {p m : ℕ}

theorem split (hm : 0 < m) (hp : p.Prime) :
    (m*p).divisors = m.divisors ∪ m.divisors.image (fun d => d*p) := by
  have hp0 := hp.pos
  ext d
  simp only [mem_union, mem_image, Nat.mem_divisors]
  constructor
  · rintro ⟨hd,_⟩
    by_cases hh : p ∣ d
    · obtain ⟨e,he⟩ := hh
      rw [he, mul_comm p] at hd
      exact Or.inr ⟨e, ⟨Nat.dvd_of_mul_dvd_mul_right hp0 hd,hm.ne'⟩, (mul_comm e p).trans he.symm⟩
    · have hc : d.Coprime p := (hp.coprime_iff_not_dvd.mpr hh).symm
      exact Or.inl ⟨hc.dvd_of_dvd_mul_right hd,hm.ne'⟩
  · rintro (⟨hd,_⟩|⟨e,⟨he,_⟩,rfl⟩)
    · exact ⟨hd.trans (dvd_mul_right _ _), by positivity⟩
    · exact ⟨mul_dvd_mul_right he p, by positivity⟩

theorem prime_formula (c : ℕ → ℤ) (hm : 0 < m) (hp : p.Prime) (hlt : m < p) :
    B c (m*p) = B c m + ∑ d ∈ m.divisors, (c (d*p) : ℝ) / (d*p : ℕ) := by
  have hd : Disjoint m.divisors (m.divisors.image (fun d => d*p)) := by
    refine disjoint_left.mpr fun a ha hb => ?_
    obtain ⟨d,h,rfl⟩ := mem_image.mp hb
    have := Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors ha)
    have := Nat.le_mul_of_pos_left p (Nat.pos_of_mem_divisors h)
    omega
  rw [B,split hm hp, sum_union hd, sum_image]
  · rfl
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp.pos h

theorem integral_B (hc : sublinear c) (hh : sublinear h)
    (hr : ¬ Irrational (∑' n, geometricTerm (pert c h) 1 n)) (m : ℕ) :
    ∃ z : ℤ, B c m = z := by
  rcases m.eq_zero_or_pos with hm|hm
  · exact ⟨0,by simp [hm,B]⟩
  choose P hP hp using fun n : ℕ => Nat.exists_infinite_primes (n+m+1)
  have ht : Tendsto P atTop atTop := tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => by have := hP n; omega) tendsto_id
  have hx (d : ℕ) (hd : 0 < d) : Tendsto (fun n => d*P n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ hd) ht
  refine subsequence (pert_quiet hc hh) (close c hh) hr (hx m hm) ?_
  have hs := tendsto_finsetSum m.divisors fun d hd =>
    hc.comp (hx d (Nat.pos_of_mem_divisors hd))
  simp only [sum_const_zero, Function.comp_apply] at hs
  have hl := hs.const_add (B c m)
  rw [add_zero] at hl
  exact hl.congr fun n => (prime_formula c hm (hp n) (by have := hP n; omega)).symm

theorem sum_int {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ d ∈ s, ∃ z : ℤ, f d = z) :
    ∃ z : ℤ, (∑ d ∈ s, f d) = z := by
  classical
  choose! z hz using hf
  exact ⟨∑ d ∈ s, z d, by rw [Int.cast_sum]; exact sum_congr rfl hz⟩

theorem integral_c (hi : ∀ n, ∃ z : ℤ, B c n = z) (n : ℕ) :
    ∃ z : ℤ, (c n : ℝ)/n = z := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · exact ⟨0,by simp [hn]⟩
    have hd : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hn⟩
    obtain ⟨z,hz⟩ := hi n
    obtain ⟨a,ha⟩ := sum_int (s := n.divisors.erase n) (f := fun d => (c d : ℝ)/d)
      (fun d h => ih d (lt_of_le_of_ne
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors (mem_erase.mp h).2))
        (mem_erase.mp h).1))
    unfold B at hz
    rw [← add_sum_erase _ _ hd, ha] at hz
    exact ⟨z-a,by rw [Int.cast_sub]; linarith⟩

end PrimeSigns
