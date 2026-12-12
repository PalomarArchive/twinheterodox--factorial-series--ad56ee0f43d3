module

public import JordanSums.Grid
public import JordanSums.Arithmetic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace JordanSums
open Erdos252 PeriodicFactorial Filter Finset
open scoped Topology ArithmeticFunction.sigma

variable {k : ℕ}

def ratio (b : Bool) (m h i : ℕ) (e : Vertex k) : ℚ :=
  (slope m (embed e) : ℚ) ^ (i+1) / (term b h (slope m (embed e)) : ℚ)

def Kills (m : ℕ) (u : Vertex k → ℝ) : Prop :=
  ∀ b, ∀ h ≤ k, ∀ i < k, ∀ j < k, ∀ g : ℕ → ℝ,
    ∑ e, u e * (ratio b m h i e : ℝ) * g (shift m (embed e) j) = 0

theorem clear_vec {α : Type} [Fintype α] (q : α → ℚ) :
    ∃ (D : ℕ) (u : α → ℤ), 0 < D ∧ ∀ e, (u e : ℚ) = D * q e := by
  let D := ∏ i, (q i).den
  have hd (i : α) : (q i).den ∣ D := dvd_prod_of_mem (fun j => (q j).den) (mem_univ _)
  choose d he using hd
  refine ⟨D, fun i => d i * (q i).num, prod_pos (fun i _ => (q i).pos), fun i => ?_⟩
  rw [he i]
  push_cast
  rw [← (q i).den_mul_eq_num]
  ring

abbrev Side (n : ℕ) := Fin n → Fin (width (n+1))
abbrev Eqn (n : ℕ) := (Bool × Fin (n+2)) × (Fin (n+1) × Fin (n+1)) × Side n
def eraseAt {n : ℕ} (j : Fin (n+1)) (e : Vertex (n+1)) : Side n := fun t => e (j.succAbove t)

theorem more (n : ℕ) : Fintype.card (Eqn n) < Fintype.card (Vertex (n+1)) := by
  simp only [Eqn, Vertex, Side, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
  rw [pow_succ (width _) n, mul_comm (_ ^ n), ← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (by unfold width; omega) _)

theorem kernel (k m : ℕ) : ∃ u : Vertex k → ℤ, (∃ e, u e ≠ 0) ∧ Kills m (fun e => (u e : ℝ)) := by
  classical
  cases k with
  | zero =>
    exact ⟨fun _ => 1, ⟨Fin.elim0, one_ne_zero⟩, fun _ _ _ _ hi => False.elim (by omega)⟩
  | succ n =>
    let col (e : Vertex (n+1)) (p : Eqn n) : ℚ :=
      if eraseAt p.2.1.2 e = p.2.2 then ratio p.1.1 m p.1.2.val p.2.1.1.val e else 0
    have dep : ¬ LinearIndependent ℚ col := by
      intro h
      have hl := h.fintype_card_le_finrank
      rw [Module.finrank_pi] at hl
      exact (more n).not_ge hl
    obtain ⟨q,hq,e,he⟩ := Fintype.not_linearIndependent_iff.mp dep
    obtain ⟨D,u,hD,hu⟩ := clear_vec q
    have hn : (u e : ℚ) ≠ 0 := by rw [hu]; exact mul_ne_zero (by positivity) he
    refine ⟨u, ⟨e, by exact_mod_cast hn⟩, ?_⟩
    intro a₀ h hh i hi j hj g
    let a : Fin (n+1) := ⟨j, hj⟩
    rw [← Finset.sum_fiberwise univ (eraseAt a)]
    refine sum_eq_zero fun b _ => ?_
    have eq := congrFun hq ((a₀,⟨h,by omega⟩), (⟨i,hi⟩, a), b)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, col, mul_ite,
      mul_zero, ← sum_filter] at eq
    have hz : ∑ t ∈ univ.filter (fun t => eraseAt a t = b), (u t : ℚ) * ratio a₀ m h i t = 0 := by
      simp_rw [hu, mul_assoc]
      rw [← mul_sum, eq, mul_zero]
    have hz' : ∑ t ∈ univ.filter (fun t => eraseAt a t = b), (u t : ℝ) * ratio a₀ m h i t = 0 := by
      exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) hz
    by_cases hex : ∃ t, eraseAt a t = b
    · obtain ⟨r,hr⟩ := hex
      rw [← zero_mul (g (shift m (embed r) j)), ← hz', sum_mul]
      refine sum_congr rfl fun t ht => ?_
      have hy : eraseAt a t = eraseAt a r := (mem_filter.mp ht).2.trans hr.symm
      have hh' := line (e := t) (f := r) (j := a) (fun l hl => by
        obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hl
        exact congrFun hy v) m
      change shift m (embed t) j = shift m (embed r) j at hh'
      rw [hh']
    · push Not at hex
      simp [hex]

end JordanSums
