module

public import PeriodicFactorial.Defs
public import PeriodicFactorial.Obstruction

@[expose] public section

noncomputable section
namespace PeriodicFactorial
open Erdos252 Filter Finset Erdos252.Generalizations
open scoped Topology ArithmeticFunction.sigma

variable {m : ℕ} {w : ℕ → ℚ}

theorem bounded (hm : 0 < m) (hw : Function.Periodic w m) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ‖(w n : ℝ)‖ ≤ M := by
  refine ⟨(∑ i ∈ range m, ‖(w i : ℝ)‖) + 1,
    add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => norm_nonneg _) one_pos, fun n => ?_⟩
  rw [← hw.map_mod_nat n]
  exact (single_le_sum (f := fun i => ‖(w i : ℝ)‖) (fun i _ => norm_nonneg _)
    (mem_range.mpr (Nat.mod_lt n hm))).trans (le_add_of_nonneg_right zero_le_one)

theorem clear (k : ℕ) (hm : 0 < m) (hw : Function.Periodic w m) :
    ∃ (D : ℕ) (a : ℕ → ℤ), 0 < D ∧
      ∀ n, (a n : ℝ) = D * (w n : ℝ) * (σ k n : ℝ) := by
  let D := ∏ i ∈ range m, (w i).den
  have hd (n : ℕ) : (w n).den ∣ D := by
    rw [← hw.map_mod_nat n]
    exact dvd_prod_of_mem (fun i => (w i).den) (mem_range.mpr (Nat.mod_lt _ hm))
  choose d he using hd
  refine ⟨D, fun n => d n * (w n).num * σ k n, prod_pos (fun i _ => (w i).pos), fun n => ?_⟩
  have h : ((w n).den : ℝ) * w n = (w n).num := by
    exact_mod_cast (w n).den_mul_eq_num
  rw [he n]
  push_cast
  rw [← h]
  ring

theorem convergence (k m : ℕ) (w : ℕ → ℚ) (hm : 0 < m) (hw : Function.Periodic w m) :
    Summable (fun n : ℕ => (w n : ℝ) * ((σ k n : ℝ) / n.factorial)) := by
  obtain ⟨M, _, hb⟩ := bounded hm hw
  refine ((summable_sigma_factorial k).mul_left M).of_norm_bounded fun n => ?_
  rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (σ k n : ℝ) / n.factorial)]
  exact mul_le_mul_of_nonneg_right (hb n) (by positivity)

theorem block_identity (k n : ℕ) {a : ℕ → ℤ} (hs : Summable (geometricTerm a 1))
    {C : ℝ} {u : ℕ → ℝ}
    (he : ∀ j, (a (n+(j+1)) : ℝ) = C * u j * (σ k (n+(j+1)) : ℝ)) :
    geometricTail a 1 n = C * weightedBlockTail k u n := by
  rw [weightedBlockTail, ← tsum_mul_left, ← (hasSum_geometricBlock a one_ne_zero hs n).tsum_eq]
  refine tsum_congr fun j => ?_
  rw [he, blockTerm, show n + 1 + j = n + (j+1) by omega]
  simp only [Int.cast_one, inv_one, one_pow, one_mul]
  ring

theorem choose_shift (k : ℕ) (hm : 0 < m) (hw : Function.Periodic w m) (hn : w ≠ 0) :
    ∃ r, w (r+(k+1)) ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hn
  have h := Nat.le_mul_of_pos_right (k+1) hm
  refine ⟨a + (k+1)*m - (k+1), ?_⟩
  rw [Nat.sub_add_cancel (by omega)]
  have hper := hw.nat_mul (k+1) a
  rw [Nat.cast_id] at hper
  rw [hper]
  exact ha

end PeriodicFactorial
