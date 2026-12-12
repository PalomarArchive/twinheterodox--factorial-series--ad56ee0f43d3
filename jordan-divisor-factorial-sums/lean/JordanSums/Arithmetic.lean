module

public import PrimeSigns.Expansion

@[expose] public section
noncomputable section
namespace JordanSums
open PrimeSigns Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k n : ℕ}

def prodPhase (ε : ℕ → ℤ) (k n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + (ε p : ℝ) / (p : ℝ)^k)

def jordan (k n : ℕ) : ℕ :=
  (∑ d ∈ n.divisors, chi (fun _ => -1) d * ((n/d : ℕ) : ℤ)^k).toNat

theorem expand_prod (ε : ℕ → ℤ) (k : ℕ) (hn : 0 < n) :
    prodPhase ε k n = ∑ d ∈ n.divisors, (chi ε d : ℝ) / (d : ℝ)^k := by
  rw [prodPhase, prod_one_add]
  let g (d : ℕ) := (chi ε d : ℝ) / (d : ℝ)^k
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
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩, by rw [Nat.primeFactors_prod (hp t ht)]⟩
  · intro d hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn.ne')
  · exact fun t ht => Nat.primeFactors_prod (hp t ht)
  · exact fun d hd => (mem_filter.mp hd).2
  · intro t ht
    simp only [g,chi_prod (hp t ht),prod_div_distrib, Int.cast_prod, Nat.cast_prod, prod_pow]


theorem factor_pos (hp : n.Prime) (hk : 0 < k) :
    0 < 1 - 1 / (n : ℝ)^k := by
  have h : 1 < (n : ℝ)^k := one_lt_pow₀ (by exact_mod_cast hp.one_lt) hk.ne'
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)< (n:ℝ)^k)).mpr h)

theorem jordan_formula (hk : 0 < k) (hn : 0 < n) :
    (jordan k n : ℝ) = (n : ℝ)^k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)^k) := by
  have hp : 0 < (n : ℝ)^k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)^k) :=
    mul_pos (by positivity) (prod_pos fun _ h => factor_pos (Nat.prime_of_mem_primeFactors h) hk)
  have he : ((∑ d ∈ n.divisors, chi (fun _ => -1) d * ((n/d : ℕ) : ℤ)^k : ℤ) : ℝ) =
      (n : ℝ)^k * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)^k) := by
    have h := expand_prod (fun _ => -1) k hn
    simp only [prodPhase, Int.cast_neg, Int.cast_one, neg_div, ← sub_eq_add_neg] at h
    rw [Int.cast_sum,h,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_div_charZero (Nat.dvd_of_mem_divisors hd),div_pow]
    ring
  rw [jordan, ← he, ← Int.cast_natCast, Int.toNat_of_nonneg (by exact_mod_cast (he.symm ▸ hp).le)]


/-- The two rows are divisor sums and Jordan totients. The Jordan row
at degree zero represents the constant sequence on positive arguments. -/
def term (b : Bool) (k n : ℕ) : ℕ :=
  if b then if k = 0 then if n = 0 then 0 else 1 else jordan k n else σ k n

theorem term_zero (b : Bool) (k : ℕ) : term b k 0 = 0 := by
  simp [term,jordan]

theorem term_pos (b : Bool) (k : ℕ) (hn : 0 < n) : 0 < term b k n := by
  cases b
  · exact ArithmeticFunction.sigma_pos k _ hn.ne'
  by_cases hk : k = 0
  · simp [term,hk,hn.ne']
  rw [term,ite_eq_left rfl,ite_eq_right hk, ← Nat.cast_pos (α := ℝ),jordan_formula (Nat.pos_of_ne_zero hk) hn]
  exact mul_pos (by positivity) (prod_pos fun _ h => factor_pos (Nat.prime_of_mem_primeFactors h) (by omega))

theorem term_bound (b : Bool) (k n : ℕ) : term b k n ≤ σ k n := by
  cases b
  · exact le_rfl
  by_cases hn : n = 0
  · simp [hn,term_zero]
  by_cases hk : k = 0
  · rw [term,ite_eq_left rfl,ite_eq_left hk,ite_eq_right hn]; exact ArithmeticFunction.sigma_pos k n hn
  apply le_trans _ (show n^k ≤ σ k n from by
    rw [ArithmeticFunction.sigma_apply]
    exact single_le_sum (f := fun i => i^k) (by intros;omega) (Nat.mem_divisors_self n hn))
  rw [term,ite_eq_left rfl,ite_eq_right hk, ← Nat.cast_le (α := ℝ), jordan_formula (by omega) (by omega),Nat.cast_pow]
  refine mul_le_of_le_one_right (by positivity) (prod_le_one₀ ?_ ?_)
  · exact fun _ h => (factor_pos (Nat.prime_of_mem_primeFactors h) (by omega)).le
  · exact fun _ _ => sub_le_self _ (by positivity)

theorem term_mul (b : Bool) (k : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    term b k (x*y) = term b k x * term b k y := by
  cases b
  · exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
  by_cases hk : k = 0
  · simp [term,hk,hx.ne',hy.ne']
  have hp : 0 < k := by omega
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul]
  simp only [term,ite_true,ite_eq_right hk]
  rw [jordan_formula hp (Nat.mul_pos hx hy),jordan_formula hp hx,jordan_formula hp hy,
    Nat.primeFactors_mul hx.ne' hy.ne',prod_union hc.disjoint_primeFactors,Nat.cast_mul,mul_pow]
  ring
end JordanSums
