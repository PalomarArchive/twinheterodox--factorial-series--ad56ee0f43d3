module
public import Weighted
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Nat.ModEq

@[expose] public section
noncomputable section
namespace FactorialTail
open Filter Finset
open scoped Topology ArithmeticFunction.sigma

def visit (k d n : ℕ) : ℝ := if 0 < d ∧ d ∣ n then 1 / (d : ℝ)^k else 0

theorem normalized_sum (k : ℕ) {n : ℕ} (hn : 0 < n) :
    HasSum (fun d => visit k d n) (normalized k n) := by
  have hs : HasSum (fun d => visit k d n) (∑ d ∈ n.divisors, visit k d n) := by
    refine hasSum_sum_of_ne_finset_zero fun d hd => ?_
    exact ite_eq_right (fun h => hd (Nat.mem_divisors.mpr ⟨h.2,hn.ne'⟩))
  convert hs using 1
  rw [normalized, ArithmeticFunction.sigma_apply, ← Nat.sum_div_divisors n (fun d => d^k),
    Nat.cast_sum, Finset.sum_div]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hv := Nat.dvd_of_mem_divisors hd
  rw [visit, ite_eq_left ⟨hp,hv⟩, Nat.cast_pow, Nat.cast_div hv (by positivity : (d:ℝ) ≠ 0), div_pow]
  field_simp

def avg (k q a d N : ℕ) : ℝ := (∑ i ∈ range N, visit k d (q*i+a)) / N

theorem avg_factorial (k q a d : ℕ) :
    ∀ᶠ n : ℕ in atTop, avg k q a d n.factorial = avg k q a d d := by
  by_cases hd : d = 0
  · simp [hd,avg,visit]
  let f (i : ℕ) := visit k d (q*i+a)
  have he (m : ℕ) : ∑ i ∈ range (m*d), f i = m * ∑ i ∈ range d, f i := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ,add_mul, one_mul]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have h : q*(m*d+i)+a ≡ q*i+a [MOD d] :=
        (((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left d m)).add_right i).mul_left q).add_right a
          |>.trans (by rw [zero_add])
      simp only [f,visit,h.dvd_iff (dvd_refl d)]
  filter_upwards [eventually_ge_atTop d] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero hd) hn
  rw [mul_comm] at hm
  have hm' : m ≠ 0 := by intro h; simp [h] at hm; exact (Nat.factorial_pos n).ne' hm
  unfold avg
  rw [hm,he,Nat.cast_mul,mul_div_mul_left _ _ (by positivity : (m:ℝ) ≠ 0)]

theorem avg_bound {q a : ℕ} (k d N : ℕ) (hq : 0 < q) (ha : 0 < a) :
    ‖avg k q a d N‖ ≤ ((q+a:ℕ):ℝ) / (d:ℝ)^(k+1) := by
  by_cases hd : d = 0
  · simp [avg, visit,hd]
  by_cases hN : N = 0
  · rw [avg,hN]; simp; positivity
  let I := (range N).filter (fun i => d ∣ q*i+a)
  have count : #I ≤ (q+a)*N/d := by
    have hc : #I ≤ #(Icc 1 ((q+a)*N/d)) := by
      apply card_le_card_of_injOn (fun i => (q*i+a)/d)
      · intro i hi
        obtain ⟨hi,h⟩ := mem_filter.mp hi
        refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h) (by omega),?_⟩
        apply Nat.div_le_div_right
        rw [add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (mem_range.mp hi).le)
          (Nat.le_mul_of_pos_right _ (by omega))
      · intro i hi j hj he
        have t := congrArg (· * d) he
        dsimp at t
        rw [Nat.div_mul_cancel (mem_filter.mp hi).2, Nat.div_mul_cancel (mem_filter.mp hj).2] at t
        exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_right_cancel t)
    simpa using hc
  have hc : (#I : ℝ) * d ≤ ((q+a:ℕ):ℝ) * N := by
    exact_mod_cast (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hd)).mp count
  unfold avg
  simp only [visit, Nat.pos_of_ne_zero hd, true_and, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [Real.norm_of_nonneg (by positivity),pow_succ]
  change (#I:ℝ) * (1 / (d:ℝ)^k) / N ≤ _
  field_simp
  linarith


def baseline (k q a : ℕ) : ℝ := ∑' d, avg k q a d d

theorem avg_series {k q a : ℕ} (hk : 0 < k) (hq : 0 < q) (ha : 0 < a) :
    Summable (fun d => avg k q a d d) := by
  have hs : Summable (fun d : ℕ => ((q+a:ℕ):ℝ) / (d:ℝ)^(k+1)) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k+1)).mul_left ((q+a:ℕ):ℝ)
  exact hs.of_norm_bounded fun d => avg_bound _ _ _ hq ha

theorem baseline_limit {k q a : ℕ} (hk : 0 < k) (hq : 0 < q) (ha : 0 < a) :
    Tendsto (fun n : ℕ => (∑ i ∈ range n.factorial, normalized k (q*i+a)) /
      (n.factorial:ℝ)) atTop (𝓝 (baseline k q a)) := by
  have hs : Summable (fun d : ℕ => ((q+a:ℕ):ℝ) / (d:ℝ)^(k+1)) := by
    simpa only [mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by omega : 1 < k+1)).mul_left ((q+a:ℕ):ℝ)
  refine (tendsto_tsum_of_dominated_convergence (f := fun n : ℕ => fun d => avg k q a d n.factorial)
    (g := fun d => avg k q a d d) hs (fun d => tendsto_const_nhds.congr'
      ((avg_factorial k q a d).mono fun _ h => h.symm)) (.of_forall fun n d => avg_bound _ _ _ hq ha)).congr ?_
  intro n
  exact ((hasSum_sum (s := range n.factorial) fun i _ =>
    normalized_sum k (show 0 < q*i+a by omega)).div_const (n.factorial:ℝ)).tsum_eq

def permute {p d : ℕ} (h : d.Coprime p) (v : ℕ) (hd : 0 < d) : Fin d ≃ Fin d :=
  let f : Fin d → Fin d := fun i => ⟨(p*i.val+v)%d,Nat.mod_lt _ hd⟩
  have hf : Function.Injective f := by
    intro i j he
    have hu : p*i.val+v ≡ p*j.val+v [MOD d] := congrArg Fin.val he
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime h
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl v) hu)).eq_of_lt_of_lt i.isLt j.isLt)
  Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩

theorem avg_reindex {p d : ℕ} (h : d.Coprime p) (k q a v : ℕ) :
    avg k (q*p) (q*v+a) d d = avg k q a d d := by
  by_cases hd : d = 0
  · simp [avg,hd]
  let e := permute h v (Nat.pos_of_ne_zero hd)
  unfold avg
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have he : (e i).val ≡ p*i.val+v [MOD d] := Nat.mod_modEq _ _
  have hu := (he.mul_left q).add_right a
  rw [mul_add,← mul_assoc,add_assoc] at hu
  simp only [visit,hu.dvd_iff (dvd_refl d)]

end FactorialTail
