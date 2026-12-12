module

public import PrimeSigns.Divisor
public import Mathlib.Data.Nat.Squarefree

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

def chi (ε : ℕ → ℤ) (d : ℕ) : ℤ :=
  if (∏ p ∈ d.primeFactors, p) = d then ∏ p ∈ d.primeFactors, ε p else 0

theorem unit_sign {ε : ℕ → ℤ} (h : signs ε) {p : ℕ} (hp : p.Prime) : ‖(ε p : ℝ)‖ = 1 := by
  rcases h p hp with he|he <;> simp [he]

theorem chi_bound {ε : ℕ → ℤ} (h : signs ε) (d : ℕ) : ‖(chi ε d : ℝ)‖ ≤ 1 := by
  unfold chi
  split
  · rw [Int.cast_prod, norm_prod, prod_eq_one (fun p hp => unit_sign h (Nat.prime_of_mem_primeFactors hp))]
  · simp

theorem chi_prod {s : Finset ℕ} (hs : ∀ p ∈ s, Nat.Prime p) (ε : ℕ → ℤ) :
    chi ε (∏ p ∈ s, p) = ∏ p ∈ s, ε p := by
  simp [chi,Nat.primeFactors_prod hs]

theorem chi_sq {p : ℕ} (hp : p.Prime) (ε : ℕ → ℤ) : chi ε (p*p) = 0 := by
  have ht : p ≠ p*p := (lt_mul_of_one_lt_right hp.pos hp.one_lt).ne
  simp [chi,Nat.primeFactors_mul hp.ne_zero hp.ne_zero,hp.primeFactors,ht]

theorem expand_sign (ε : ℕ → ℤ) (n : ℕ) : signed ε n = F (chi ε) n := by
  rw [formula, signed]
  by_cases hn : n = 0
  · simp [hn]
  congr 1
  rw [prod_one_add, B]
  let g (d : ℕ) := (chi ε d : ℝ) / d
  let s := n.divisors.filter (fun d => (∏ p ∈ d.primeFactors, p) = d)
  have hf : ∑ d ∈ n.divisors, g d = ∑ d ∈ s, g d := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro d hd hh
    have he : (∏ p ∈ d.primeFactors, p) ≠ d := fun h => hh (mem_filter.mpr ⟨hd,h⟩)
    simp [g,chi,he]
  change _ = ∑ d ∈ n.divisors, g d
  rw [hf]
  have hp (t : Finset ℕ) (ht : t ∈ n.primeFactors.powerset) :
      ∀ p ∈ t, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h)
  refine sum_bij' (fun t _ => ∏ p ∈ t, p) (fun d _ => d.primeFactors) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    have hd : (∏ p ∈ t, p) ∣ n :=
      (prod_dvd_prod_of_subset t n.primeFactors (fun p => p) (mem_powerset.mp ht)).trans (Nat.prod_primeFactors_dvd n)
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn⟩, by rw [Nat.primeFactors_prod (hp t ht)]⟩
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn)
  · exact fun t ht => Nat.primeFactors_prod (hp t ht)
  · exact fun d hd => (mem_filter.mp hd).2
  · intro t ht
    simp only [g,chi_prod (hp t ht),prod_div_distrib, Int.cast_prod, Nat.cast_prod]

end PrimeSigns
