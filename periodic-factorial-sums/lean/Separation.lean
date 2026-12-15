module
public import PrimeStep
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

@[expose] public section
noncomputable section
namespace FactorialTail
open Finset Filter
open scoped Topology

theorem separation {ι : Type} [Fintype ι] {k : ℕ} (hk : 0 < k)
    (r : ι → ℕ) (c : ι → ℝ) (z : ι) (q a : ℕ) (hq : 0 < q)
    (hr : ∀ i, 0 < r i) (hu : ∀ i, r i = r z → i = z) (hc : c z ≠ 0) :
    ¬Tendsto (fun t : ℕ => ∑ i, c i * normalized k (q*t+a+r i)) atTop (𝓝 0) := by
  intro h
  obtain ⟨p,v,hp,hm,hv⟩ := select r z q a hq hr
  have hq' := Nat.mul_pos hq hp.pos
  have eq (w : ℕ) : ∑ i, c i * baseline k (q*p) (q*w+(a+r i)) = 0 := by
    have hx : Tendsto (fun t : ℕ => p*t+w) atTop atTop :=
      (tendsto_add_atTop_nat w).comp (tendsto_id.const_mul_atTop' hp.pos)
    have hf : Tendsto Nat.factorial atTop atTop :=
      tendsto_atTop_mono Nat.self_le_factorial tendsto_id
    have hl := ((h.comp hx).cesaro).comp hf
    have ht := tendsto_finsetSum univ fun i _ =>
      (baseline_limit hk hq' (show 0 < q*w+(a+r i) by have := hr i; omega)).const_mul (c i)
    apply tendsto_nhds_unique ht
    refine hl.congr fun n => ?_
    simp only [Function.comp_apply,mul_add,← mul_assoc,add_assoc,← mul_div_assoc,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun t _ => by ring
  have e₀ : ∑ i, c i * baseline k (q*p) (a+r i) = 0 := by simpa using eq 0
  have jump := sub_eq_zero.mpr ((eq v).trans e₀.symm)
  rw [← sum_sub_distrib,sum_eq_single z] at jump
  · rw [← mul_sub] at jump
    exact (hit hk hq (show 0 < a+r z by have := hr z; omega) hp (hm z)
      ((hv z).mpr rfl)).ne ((sub_eq_zero.mp ((mul_eq_zero.mp jump).resolve_left hc)).symm)
  · intro i _ hi
    rw [miss hp q k v (hm i) (fun hd => hi (hu i ((hv i).mp hd))),sub_self]
  · simp

end FactorialTail
