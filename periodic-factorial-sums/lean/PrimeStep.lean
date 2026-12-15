module
public import Means
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section
noncomputable section
namespace FactorialTail
open Finset Filter
open scoped Topology

theorem avg_miss {p a d : ℕ} (h : ¬p ∣ a) (hd : p ∣ d) (q k : ℕ) :
    avg k (q*p) a d d = 0 := by
  have hm (i : ℕ) : ¬ d ∣ q*p*i+a :=
    fun hh => h ((Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) i)).mp (hd.trans hh))
  simp [avg,visit,hm]

theorem miss {p a : ℕ} (hp : p.Prime) (q k v : ℕ) (h₀ : ¬p ∣ a) (hv : ¬p ∣ q*v+a) :
    baseline k (q*p) (q*v+a) = baseline k (q*p) a := by
  refine tsum_congr fun d => ?_
  by_cases hd : p ∣ d
  · rw [avg_miss hv hd,avg_miss h₀ hd]
  · have h := (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [avg_reindex h]
    simpa using (avg_reindex h k q a 0).symm

theorem hit {k p a q v : ℕ} (hk : 0 < k) (hq : 0 < q) (ha : 0 < a) (hp : p.Prime)
    (h₀ : ¬p ∣ a) (hv : p ∣ q*v+a) :
    baseline k (q*p) a < baseline k (q*p) (q*v+a) := by
  have hq' := Nat.mul_pos hq hp.pos
  have h1 := avg_series hk hq' ha
  have h2 := avg_series hk hq' (show 0 < q*v+a by omega)
  apply lt_of_sub_pos
  rw [baseline,baseline, ← h2.tsum_sub h1]
  refine (h2.sub h1).tsum_pos (fun d => sub_nonneg.mpr ?_) p ?_
  · by_cases hd : p ∣ d
    · rw [avg_miss h₀ hd]
      unfold avg
      exact div_nonneg (sum_nonneg fun i _ => by unfold visit; split <;> positivity) (by positivity)
    · have h := (hp.coprime_iff_not_dvd.mpr hd).symm
      rw [avg_reindex h]
      exact le_of_eq (by simpa using avg_reindex h k q a 0)
  · rw [avg_miss h₀ (dvd_refl p),sub_zero,avg]
    have hh := hp.pos
    refine div_pos (sum_pos (fun i _ => ?_) (nonempty_range_iff.mpr hp.ne_zero)) (by positivity)
    rw [visit,ite_eq_left ⟨hh,dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) hv⟩]
    positivity

variable {ι : Type} [Fintype ι]

theorem select (r : ι → ℕ) (z : ι) (q a : ℕ) (hq : 0 < q) (hr : ∀ i, 0 < r i) :
    ∃ p v : ℕ, p.Prime ∧ (∀ i, ¬ p ∣ a+r i) ∧ (∀ i, p ∣ q*v+(a+r i) ↔ r i = r z) := by
  obtain ⟨p,hm,hp⟩ := Nat.exists_infinite_primes (q+a+(∑ i, r i)+1)
  have h (i : ι) : a+r i < p := by
    have hle : r i ≤ ∑ b, r b := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  let e := permute (Nat.coprime_of_lt_prime hq.ne' (show q < p by omega) hp) (a+r z) hp.pos
  let zero : Fin p := ⟨0,hp.pos⟩
  let v := (e.symm zero).val
  have hv : p ∣ q*v+(a+r z) := Nat.dvd_of_mod_eq_zero (congrArg Fin.val (e.apply_symm_apply zero))
  refine ⟨p,v,hp,fun i hi => (h i).not_ge (Nat.le_of_dvd (by have := hr i; omega) hi),fun i => ?_⟩
  constructor
  · intro hi
    have he := (Nat.modEq_zero_iff_dvd.mpr hi).trans (Nat.modEq_zero_iff_dvd.mpr hv).symm
    exact Nat.add_left_cancel ((Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) he).eq_of_lt_of_lt (h i) (h z))
  · intro he
    exact he.symm ▸ hv

end FactorialTail
