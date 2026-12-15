module
public import JordanSums.Mean

@[expose] public section
noncomputable section
namespace JordanSums
open FactorialTail Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k Q A L B a : ℕ}

/-- A change of variables in one complete period. -/
theorem unit_scale {x d : ℕ} (hc : d.Coprime x) (k Q B : ℕ) :
    avg k Q (x*B) d d = avg k Q B d d := by
  by_cases hd : d = 0
  · simp [avg,hd]
  let e := permute hc 0 (Nat.pos_of_ne_zero hd)
  unfold avg
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  congr 1
  symm
  refine Fintype.sum_equiv e _ _ fun i => ?_
  have he : (e i).val ≡ x*i.val+0 [MOD d] := Nat.mod_modEq _ _
  rw [add_zero] at he
  have hu := (he.mul_left Q).add_right (x*B)
  rw [mul_left_comm Q x, ← mul_add] at hu
  simp only [visit,hu.dvd_iff (dvd_refl d),hc.dvd_mul_left]

theorem away (b : Bool) (k : ℕ) (hp : L.Prime) (h₀ : ¬ L ∣ A) (ha : 0 < a)
    {v : ℕ} (hv : ¬ L ∣ Q*v+A) :
    mean b k (Q*L^a) (Q*v+A) = mean b k (Q*L) A := by
  unfold mean
  refine tsum_congr fun d => congrArg (coeff b d * ·) ?_
  by_cases hd : L ∣ d
  · have hm : ¬ L ∣ Q*v+A := hv
    have hr : ∀ i, ¬ d ∣ Q*L^a*i+(Q*v+A) := fun i h => hm ((Nat.dvd_add_right
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self L ha.ne') Q) i)).mp (hd.trans h))
    rw [avg_miss h₀ hd]
    simp [avg,visit,hr]
  · have h := (hp.coprime_iff_not_dvd.mpr hd).symm
    rw [avg_reindex (h.pow_right a)]
    simpa using (avg_reindex h k Q A 0).symm

theorem scaled_away (b : Bool) (k : ℕ) (hp : L.Prime) (h₀ : ¬ L ∣ A)
    {v : ℕ} (he : Q*v+A = L^a * B) (hb : ¬ L ∣ B) :
    mean b k (Q*L) B = mean b k (Q*L) A := by
  unfold mean
  refine tsum_congr fun d => ?_
  by_cases hd : L ∣ d
  · rw [avg_miss hb hd,avg_miss h₀ hd]
  · have h := (hp.coprime_iff_not_dvd.mpr hd).symm
    have e : avg k (Q*L) B d d = avg k (Q*L) A d d := calc
      _ = avg k Q B d d := by simpa using avg_reindex h k Q B 0
      _ = avg k Q (L^a*B) d d := (unit_scale (h.pow_right a) k Q B).symm
      _ = avg k Q A d d := by rw [← he]; simpa using avg_reindex (Nat.coprime_one_right d) k Q A v
      _ = avg k (Q*L) A d d := by simpa using (avg_reindex h k Q A 0).symm
    rw [e]

theorem locate (hp : L.Prime) (hc : Q.Coprime L) (A a : ℕ) (hA : 0 < A) :
    ∃ v B : ℕ, Q*v + A = L^a * B ∧ 0 < B ∧ ¬ L ∣ B := by
  let e := permute (hc.pow_right a).symm A (pow_pos hp.pos a)
  let z : Fin (L^a) := ⟨0,pow_pos hp.pos a⟩
  let v := (e.symm z).val
  have hd : L^a ∣ Q*v+A := Nat.dvd_of_mod_eq_zero (congrArg Fin.val (e.apply_symm_apply z))
  obtain ⟨B,hB⟩ := hd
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
  change normalized k (L^a) = _
  rw [← (normalized_sum k (pow_pos hp.pos a)).tsum_eq]
  unfold visit
  rw [tsum_eq_sum (s := (L^a).divisors) (fun d hd =>
    ite_eq_right fun h => hd (Nat.mem_divisors.mpr ⟨h.2,(pow_pos hp.pos a).ne'⟩)),
    Nat.divisors_prime_pow hp, sum_map]
  exact sum_congr rfl fun j hj => by rw [ite_eq_left ⟨pow_pos hp.pos _,pow_dvd_pow L (Nat.le_of_lt_succ (mem_range.mp hj))⟩]; rfl


theorem hit_limit (b : Bool) (hk : 0 < k) (hp : L.Prime) (_hc : Q.Coprime L)
    (hQ : 0 < Q) (_hA : 0 < A) (hmiss : ¬ L ∣ A)
    {v : ℕ} (he : Q*v+A = L^a * B) (hB : 0 < B) (hb : ¬ L ∣ B) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N.factorial, phi b k (Q*(L^(a+1)*n+v)+A)) / (N.factorial:ℝ)) atTop
      (𝓝 (phi b k (L^a) * mean b k (Q*L) A)) := by
  have ht := mean_limit b hk (Nat.mul_pos hQ hp.pos) hB
  rw [scaled_away b k hp hmiss he hb] at ht
  refine (ht.const_mul (phi b k (L^a))).congr fun N => ?_
  rw [← mul_div_assoc,mul_sum]
  refine congrArg (· / (N.factorial:ℝ)) (sum_congr rfl fun n _ => ?_)
  have h : ¬ L ∣ Q*L*n+B := fun h => hb ((Nat.dvd_add_iff_right
    (dvd_mul_of_dvd_left (dvd_mul_left L Q) n)).mpr h)
  rw [show Q*(L^(a+1)*n+v)+A = L^a*(Q*L*n+B) by rw [mul_add,add_assoc,he,pow_succ];ring,
    phi_mul b k (pow_pos hp.pos a) (by omega) ((hp.coprime_iff_not_dvd.mpr h).pow_left a)]

end JordanSums
