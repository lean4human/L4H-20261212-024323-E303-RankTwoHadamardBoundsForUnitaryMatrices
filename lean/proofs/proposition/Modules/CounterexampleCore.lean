import NormOneDilation
import WeightExtension
import Complexify
import EmbeddingNorm
import Mathlib.LinearAlgebra.Matrix.Hadamard

open Matrix
open scoped Matrix.Norms.L2Operator Matrix

namespace ZhangLiRankTwo

theorem normalized_weighted (m : ℕ) (h : 0 < ‖weightedKernel m‖) :
    ‖(‖weightedKernel m‖⁻¹ • weightedKernel m)‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ h.ne']

theorem weighted_product (m : ℕ) :
    (weightedKernel m ⊙ weights m) = kernelMatrix m := by
  ext i j
  change kernelMatrix m i j / weights m i j * weights m i j = kernelMatrix m i j
  exact div_mul_cancel₀ _ (by linarith [weights_one_le m i j])

theorem small_left_block (m : ℕ) (hm : 0 < m) (h : 0 < ‖weightedKernel m‖) :
    ‖((‖weightedKernel m‖⁻¹ • weightedKernel m) ⊙ weights m).map Complex.ofReal‖ ≤
      ‖weightedKernel m‖⁻¹ := by
  rw [complexify_norm]
  have he : (‖weightedKernel m‖⁻¹ • weightedKernel m) ⊙ weights m =
      ‖weightedKernel m‖⁻¹ • kernelMatrix m := by
    rw [← weighted_product m]
    ext i j
    simp [hadamard_apply, mul_assoc]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (kernelMatrix_norm m hm)

theorem extend_hadamard (m : ℕ) {β : Type*} [Fintype β] [DecidableEq β]
    (W : Matrix (Fin m ⊕ β) (Fin m ⊕ β) ℂ) :
    W ⊙ extendWeights 0 =
      inclusion (Function.Embedding.inl) *
        (W.submatrix Sum.inl Sum.inl ⊙ (weights m).map Complex.ofReal) *
          (inclusion (Function.Embedding.inl))ᴴ := by
  ext i j
  cases i <;> cases j <;>
    simp [hadamard_apply, extendWeights,scale,baseRow,baseCol,weights,inclusion,
      conjTranspose_apply, mul_apply, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),
      zpow_natCast, div_eq_mul_inv, eq_comm]

theorem complex_dilation {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (hA : ‖A‖ = 1) :
    ∃ i : ι, ∃ W : Matrix (ι ⊕ {j : ι // j ≠ i}) (ι ⊕ {j : ι // j ≠ i}) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ r s, W (Sum.inl r) (Sum.inl s) = (A r s : ℂ)) := by
  obtain ⟨i,W,hW₁,hW₂,hcol⟩ := norm_one_dilation A hA
  let C := W.map Complex.ofReal
  have hstar : Cᴴ = Wᵀ.map Complex.ofReal := by ext r s; simp [C]
  have hmap (B D : Matrix (ι ⊕ {j : ι // j ≠ i}) (ι ⊕ {j : ι // j ≠ i}) ℝ) :
      (B*D).map Complex.ofReal = B.map Complex.ofReal * D.map Complex.ofReal := by
    exact Matrix.map_mul (f := Complex.ofRealHom)
  have h_one : ((1 : Matrix (ι ⊕ {j : ι // j ≠ i}) (ι ⊕ {j : ι // j ≠ i}) ℝ).map Complex.ofReal) = 1 := by
    ext r s
    by_cases h : r=s <;> simp [Matrix.one_apply,h]
  refine ⟨i,C,?_,?_,?_⟩
  · rw [hstar, ← hmap, hW₁,h_one]
  · rw [hstar, ← hmap, hW₂,h_one]
  · intro r s
    exact congrArg Complex.ofReal (hcol r s)

theorem perm_cost_lower {m : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (hcard : Fintype.card β < m) (σ : Equiv.Perm (Fin m ⊕ β)) :
    1 ≤ ‖σ.permMatrix ℂ ⊙ (extendWeights (m := m) 0)‖ := by
  obtain ⟨i,j,hij⟩ := perm_hits_left (α := Fin m) (by simpa using hcard) σ
  have hp : σ.permMatrix ℂ (Sum.inl i) (Sum.inl j) = 1 := by
    simp [Equiv.toPEquiv_apply, hij]
  have hentry := norm_entry_le (σ.permMatrix ℂ ⊙ extendWeights 0) (Sum.inl i) (Sum.inl j)
  rw [hadamard_apply,hp,one_mul,extendWeights_left,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith [weights_one_le m i j])] at hentry
  exact (weights_one_le m i j).trans hentry

theorem counterexample_sum (ε : ℝ) (hε : 0 < ε) :
    ∃ m : ℕ, ∃ i : Fin m, ∃ W G : Matrix (Fin m ⊕ {j : Fin m // j ≠ i}) (Fin m ⊕ {j : Fin m // j ≠ i}) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ G.rank = 2 ∧
      (∀ r s, star (G r s) = G r s) ∧
      ‖W ⊙ G‖ < ε ∧ (∀ σ : Equiv.Perm _, 1 ≤ ‖σ.permMatrix ℂ ⊙ G‖) := by
  obtain ⟨k,hk,hgrowth⟩ := weighted_norm_unbounded ε⁻¹
  let m := 4*k
  have hm : 0 < m := by dsimp [m]; omega
  have hY : 0 < ‖weightedKernel m‖ := (by positivity : 0 < ε⁻¹).trans hgrowth
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let A := ‖weightedKernel m‖⁻¹ • weightedKernel m
  obtain ⟨i,W,hW₁,hW₂,hcol⟩ := complex_dilation A (normalized_weighted m hY)
  let G : Matrix (Fin m ⊕ {j : Fin m // j ≠ i}) _ ℂ := extendWeights 0
  refine ⟨m,i,W,G,hW₁,hW₂,extendWeights_rank (by dsimp [m]; omega) 0,
    extendWeights_real 0,?_,?_⟩
  · have hblock : W.submatrix Sum.inl Sum.inl ⊙ (weights m).map Complex.ofReal =
        (A ⊙ weights m).map Complex.ofReal := by
      ext r s
      simp [hadamard_apply,hcol]
    change ‖W ⊙ extendWeights 0‖ < ε
    rw [extend_hadamard,hblock]
    have hnorm := extend_norm_le ((A ⊙ weights m).map Complex.ofReal)
      (Function.Embedding.inl : Fin m ↪ Fin m ⊕ {j : Fin m // j ≠ i})
    apply hnorm.trans_lt
    have hsmall := small_left_block m hm hY
    change ‖(A ⊙ weights m).map Complex.ofReal‖ ≤ ‖weightedKernel m‖⁻¹ at hsmall
    apply hsmall.trans_lt
    rw [← one_div]
    apply (div_lt_iff₀ hY).2
    have h := (div_lt_iff₀ hε).1 (show 1/ε < ‖weightedKernel m‖ by simpa [one_div] using hgrowth)
    simpa [mul_comm] using h
  · intro σ
    apply perm_cost_lower _ σ
    have hcard := Fintype.card_subtype_compl (fun j : Fin m => j = i)
    rw [show Fintype.card {j : Fin m // j = i} = 1 by simp] at hcard
    change Fintype.card {j : Fin m // j ≠ i} = Fintype.card (Fin m) - 1 at hcard
    rw [Fintype.card_fin] at hcard
    omega

end ZhangLiRankTwo
