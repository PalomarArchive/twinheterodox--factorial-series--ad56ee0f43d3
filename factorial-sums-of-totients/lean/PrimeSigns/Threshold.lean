module

public import PrimeSigns.Kernels
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section
noncomputable section
namespace PrimeSigns
open Erdos252 Erdos252.Generalizations Filter Finset
open scoped Topology ArithmeticFunction.sigma

open ArithmeticFunction
open scoped ArithmeticFunction.zeta

def spikes (M d : ℕ) : ℤ :=
  if M ∣ d then ((d/M : ℕ) : ℤ) * moebius (d/M) else 0

theorem spike_eq {M : ℕ} (hm : 0 < M) (u : ℕ) :
    F (spikes M) (M*u) = if M*u = M then 1 else 0 := by
  let f (d : ℕ) := (((M*u)/d : ℕ) : ℤ) * spikes M d
  let s := (M*u).divisors.filter (fun d => M ∣ d)
  have hs : F (spikes M) (M*u) = ∑ d ∈ s, f d := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro d hd he
    have hnd : ¬ M ∣ d := fun h => he (mem_filter.mpr ⟨hd,h⟩)
    simp [spikes,hnd]
  have hu : ∑ d ∈ s, f d = ∑ t ∈ u.divisors, (u : ℤ)*moebius t := by
    refine sum_bij' (fun d _ => d/M) (fun t _ => M*t) ?_ ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd,hM⟩ := mem_filter.mp hd
      obtain ⟨h1,h2⟩ := Nat.mem_divisors.mp hd
      refine Nat.mem_divisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_left hm ?_,right_ne_zero_of_mul h2⟩
      rwa [Nat.mul_div_cancel' hM]
    · intro t ht
      obtain ⟨hd,hu⟩ := Nat.mem_divisors.mp ht
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_left M hd,mul_ne_zero hm.ne' hu⟩,
        dvd_mul_right _ _⟩
    · exact fun d hd => Nat.mul_div_cancel' (mem_filter.mp hd).2
    · exact fun t _ => Nat.mul_div_cancel_left _ hm
    · intro d hd
      obtain ⟨h1,h2⟩ := mem_filter.mp hd
      have hh : M*u/d * (d/M) = u := by
        apply Nat.eq_of_mul_eq_mul_right hm
        rw [mul_assoc,Nat.div_mul_cancel h2,Nat.div_mul_cancel (Nat.dvd_of_mem_divisors h1),mul_comm]
      unfold f
      rw [spikes,ite_eq_left h2,← mul_assoc,← Nat.cast_mul,hh]
  rw [hs,hu,← mul_sum]
  have hh : ∑ t ∈ u.divisors, moebius t = if u = 1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  rw [hh]
  by_cases h : u = 1
  · simp [h]
  have hn : M*u ≠ M := fun he => h (Nat.eq_of_mul_eq_mul_left hm (he.trans (mul_one _).symm))
  simp [h,hn]

theorem spike_value (M : ℕ) (hm : 0 < M) (n : ℕ) :
    F (spikes M) n = if n = M then 1 else 0 := by
  by_cases hz : M ∣ n
  · obtain ⟨u,rfl⟩ := hz
    exact spike_eq hm u
  have hn : n ≠ M := fun e => hz (e ▸ dvd_refl _)
  rw [ite_eq_right hn,F]
  refine sum_eq_zero fun d hd => ?_
  have h : ¬ M ∣ d := fun h => hz (h.trans (Nat.dvd_of_mem_divisors hd))
  simp [spikes,h]

theorem sharp (M : ℕ) (hm : 0 < M) :
    ∃ c : ℕ → ℤ, (∀ d : ℕ, |c d| * (M:ℤ) ≤ d) ∧
      (∀ p : ℕ, p.Prime → |c (M*p)| = (p:ℤ)) ∧
      HasSum (fun d => if d = 0 then 0 else (c d : ℝ) * K d) (1 / (M.factorial : ℝ)) := by
  have hb (d : ℕ) : |spikes M d| * (M : ℤ) ≤ d := by
    unfold spikes
    split
    · rename_i hd
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((d/M : ℕ) : ℤ))]
      refine (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        abs_moebius_le_one) (by positivity : (0 : ℤ) ≤ M)).trans ?_
      rw [← Nat.cast_mul,Nat.div_mul_cancel hd]
    · simp
  refine ⟨spikes M,hb,?_,?_⟩
  · intro p hp
    rw [spikes,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hm,moebius_apply_prime hp]
    simp
  have hl : limited (spikes M) := by
    refine ⟨1,fun d => ?_⟩
    by_cases hd : d = 0
    · simp [hd]
    have h := (le_mul_of_one_le_right (abs_nonneg (spikes M d))
      (show 1 ≤ (M : ℤ) by exact_mod_cast hm)).trans (hb d)
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ d),
      div_le_one (by positivity)]
    exact_mod_cast h
  have he : factorialSum (fun n => (F (spikes M) n : ℝ)) = 1 / (M.factorial : ℝ) := by
    rw [factorialSum,tsum_eq_single M]
    · simp [hm.ne',spike_value M hm]
    · intro n hn
      simp [spike_value M hm,hn]
  rw [← he]
  exact collect_limited _ hl

end PrimeSigns
