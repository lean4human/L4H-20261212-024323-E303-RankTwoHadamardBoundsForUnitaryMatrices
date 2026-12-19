import WeightedKernel

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

theorem neg_sum_entries_le_norm {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    -(∑ i, ∑ j, A i j) ≤ (m : ℝ) * ‖A‖ := by
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun _ => 1)
  let T := Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) A
  have hx : ‖x‖^2 = m := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x]
  have hinner : inner ℝ x (T x) = ∑ i, ∑ j, A i j := by
    rw [PiLp.inner_apply]
    simp [x, T, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct]
  calc
    _ = -inner ℝ x (T x) := by rw [hinner]
    _ ≤ |inner ℝ x (T x)| := neg_le_abs _
    _ ≤ ‖x‖ * ‖T x‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (T.le_opNorm x) (norm_nonneg _)
    _ = _ := by
      rw [show ‖x‖ * (‖T‖ * ‖x‖) = ‖x‖^2 * ‖T‖ by ring, hx]
      rfl

theorem sum_paired_le_norm (m : ℕ) :
    (∑ p : Fin m × Fin m, paired m p.1 p.2) ≤ 2 * (m : ℝ) * ‖weightedKernel m‖ := by
  rw [Fintype.sum_prod_type']
  unfold paired
  simp only [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin m, ∑ j : Fin m, weightedKernel m j i) =
      ∑ i : Fin m, ∑ j : Fin m, weightedKernel m i j := Finset.sum_comm
  rw [hswap]
  linarith [neg_sum_entries_le_norm (weightedKernel m)]

def takePairs (k : ℕ) (p : Fin (2*k) × Fin k) : Fin (4*k) × Fin (4*k) :=
  (⟨p.1.val + (2*p.2.val+1), by omega⟩, ⟨p.1.val, by omega⟩)

theorem takePairs_injective (k : ℕ) : Function.Injective (takePairs k) := by
  intro p q h
  have h₁ := congrArg (fun x : Fin (4*k) × Fin (4*k) => x.1.val) h
  have h₂ := congrArg (fun x : Fin (4*k) × Fin (4*k) => x.2.val) h
  change p.1.val + (2*p.2.val+1) = q.1.val + (2*q.2.val+1) at h₁
  change p.1.val = q.1.val at h₂
  exact Prod.ext (Fin.ext h₂) (Fin.ext (by omega))

theorem weighted_growth (k : ℕ) (hk : 0 < k) :
    (∑ j : Fin k, 1 / (6 * Real.pi * (2*(j.val : ℝ)+1))) ≤ 4 * ‖weightedKernel (4*k)‖ := by
  let f : Fin (2*k) × Fin k → ℝ := fun p => 1 / (6 * Real.pi * (2*(p.2.val : ℝ)+1))
  let g : Fin (4*k) × Fin (4*k) → ℝ := fun p => paired (4*k) p.1 p.2
  have hsum : (∑ p, f p) ≤ ∑ p, g p := by
    apply Finset.sum_le_sum_of_injOn (takePairs k) (takePairs_injective k).injOn
      (Finset.subset_univ _)
    · intro p _
      have h := paired_lower (4*k) (by omega) (takePairs k p).1 (takePairs k p).2
        (2*p.2.val+1) (by simp [takePairs]) (by omega) (by omega) ⟨p.2.val,rfl⟩
      simpa [f,g,Nat.cast_add,Nat.cast_mul] using h
    · intro p _ _
      exact paired_nonneg (4*k) (by omega) p.1 p.2
  rw [Fintype.sum_prod_type] at hsum
  have hsum' : (∑ p : Fin (2*k), ∑ j : Fin k, f (p,j)) =
      (2*(k:ℝ)) * ∑ j : Fin k, 1 / (6 * Real.pi * (2*(j.val : ℝ)+1)) := by
    simp [f, Finset.sum_const, nsmul_eq_mul]
  rw [hsum'] at hsum
  have hh := hsum.trans (sum_paired_le_norm (4*k))
  push_cast at hh
  have hk' : (0:ℝ) < 2*(k:ℝ) := by positivity
  apply (mul_le_mul_iff_of_pos_left hk').mp
  nlinarith

end ZhangLiRankTwo
