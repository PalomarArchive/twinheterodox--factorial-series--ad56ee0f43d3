module

public import JordanSums.Mean

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k Q A L B a : ℕ}

/-- Mean over a progression avoiding the fresh prime. The residue for the
base modulus may be divided by any power of that prime. -/
theorem away (b : Bool) (k : ℕ) (hp : L.Prime) (_hc : Q.Coprime L)
    {A' : ℕ} (hb' : ¬ L ∣ A') (he' : A' ≡ A [MOD Q])
    (ha : 0 < a) (hb : ¬ L ∣ B) {x : ℕ} (hx : Q.Coprime x)
    (he : x * B ≡ A [MOD Q]) :
    mean b k (Q*L^a) B = mean b k (Q*L) A' := by
  unfold mean
  refine tsum_congr fun d => ?_
  have aux {j n : ℕ} (hj : 0 < j) (hn : ¬ L ∣ n) :
      meanTerm k (Q*L^j) n d = if L ∣ d then 0 else meanTerm k Q n d := by
    by_cases hd : L ∣ d
    · have hv := Nat.dvd_gcd hd (dvd_mul_of_dvd_right (dvd_pow_self L hj.ne') Q)
      simp [meanTerm,hd,show ¬ Nat.gcd d (Q*L^j) ∣ n from fun h => hn (hv.trans h)]
    · have h := ((hp.coprime_iff_not_dvd.mpr hd).pow_left j).gcd_mul_right_cancel Q
      simp [meanTerm,hd,Nat.gcd_comm d (Q*L^j),h,Nat.gcd_comm Q d]
  have h : Nat.gcd d Q ∣ B ↔ Nat.gcd d Q ∣ A' := by
    rw [← (he.trans he'.symm).dvd_iff (Nat.gcd_dvd_right d Q)]
    exact (hx.gcd_left d).dvd_mul_left.symm
  rw [aux ha hb,show Q*L = Q*L^1 by simp,aux one_pos hb']
  simp only [meanTerm,h]

theorem locate (hp : L.Prime) (hc : Q.Coprime L) (A a : ℕ) (hA : 0 < A) :
    ∃ v B : ℕ, Q*v + A = L^a * B ∧ 0 < B ∧ ¬ L ∣ B := by
  obtain ⟨v,_,B,hB⟩ := affine_exists_residue (A := A) (pow_pos hp.pos a) (hc.pow_right a)
  have h : 0 < B := Nat.pos_of_ne_zero fun h => by simp [h] at hB;omega
  by_cases hd : L ∣ B
  · refine ⟨v+L^a,B+Q,?_,by omega,?_⟩
    · rw [mul_add,add_right_comm,hB];ring
    · exact fun h => (hp.coprime_iff_not_dvd.mp hc.symm) ((Nat.dvd_add_iff_right hd).mpr h)
  · exact ⟨v,B,hB,h,hd⟩

theorem phi_mul (b : Bool) (k : ℕ) {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hc : x.Coprime y) :
    phi b k (x*y) = phi b k x * phi b k y := by
  rw [phi,phi,phi,term_mul b k hx hy hc,Nat.cast_mul,Nat.cast_mul,mul_pow,mul_div_mul_comm]

theorem p_jordan (hk : 0 < k) (hp : L.Prime) (ha : 0 < a) :
    phi true k (L^a) = 1 - 1 / (L:ℝ)^k := by
  have hL := hp.pos
  simp [phi,term,hk.ne',jordan_formula hk (pow_pos hp.pos a),
    Nat.primeFactors_pow L ha.ne',hp.primeFactors,mul_div_cancel_left₀ _ (by positivity : ((L:ℝ)^a)^k ≠ 0)]

theorem p_sigma (k : ℕ) (hp : L.Prime) (a : ℕ) :
    phi false k (L^a) = ∑ j ∈ range (a+1), 1 / ((L^j:ℕ):ℝ)^k := by
  change phase k (L^a) = _
  rw [← (hasSum_divTerm k (pow_pos hp.pos a)).tsum_eq]
  unfold divTerm
  rw [tsum_eq_sum (s := (L^a).divisors) (fun d hd =>
    ite_eq_right fun h => hd (Nat.mem_divisors.mpr ⟨h,(pow_pos hp.pos a).ne'⟩)),
    Nat.divisors_prime_pow hp, sum_map]
  exact sum_congr rfl fun j hj => ite_eq_left (pow_dvd_pow L (Nat.le_of_lt_succ (mem_range.mp hj)))


theorem hit_limit (b : Bool) (hk : 0 < k) (hp : L.Prime) (hc : Q.Coprime L)
    (hQ : 0 < Q) (_hA : 0 < A) {v₀ : ℕ} (hmiss : ¬ L ∣ Q*v₀+A)
    {v : ℕ} (he : Q*v+A = L^a * B) (hB : 0 < B) (hb : ¬ L ∣ B) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, phi b k (Q*(L^(a+1)*n+v)+A)) / (N:ℝ)) atTop
      (𝓝 (phi b k (L^a) * mean b k (Q*L) (Q*v₀+A))) := by
  have ha : L^a * B ≡ A [MOD Q] := by rw [← he]; simp [Nat.ModEq]
  have ht := mean_limit b hk (Nat.mul_pos hQ hp.pos) hB
  have eq := away b k hp hc hmiss (A := A) (by simp [Nat.ModEq]) (a := 1) one_pos hb (hc.pow_right a) ha
  rw [pow_one] at eq
  rw [eq] at ht
  refine (ht.const_mul (phi b k (L^a))).congr fun N => ?_
  rw [← mul_div_assoc,mul_sum]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl fun n _ => ?_)
  have h : ¬ L ∣ Q*L*n+B := fun h => hb ((Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (dvd_mul_left L Q) n)).mpr h)
  rw [show Q*(L^(a+1)*n+v)+A = L^a*(Q*L*n+B) by rw [mul_add,add_assoc,he,pow_succ];ring,
    phi_mul b k (pow_pos hp.pos a) (by omega) ((hp.coprime_iff_not_dvd.mpr h).pow_left a)]

end JordanSums
