import CounterexampleCore

open Matrix
open scoped Matrix.Norms.L2Operator Matrix

namespace ZhangLiRankTwo

theorem counterexample_fin (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ W G : Matrix (Fin n) (Fin n) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ G.rank = 2 ∧
      (∀ r s, star (G r s) = G r s) ∧
      ‖W ⊙ G‖ < ε ∧ (∀ σ : Equiv.Perm _, 1 ≤ ‖σ.permMatrix ℂ ⊙ G‖) := by
  classical
  obtain ⟨m,i,W,G,hW₁,hW₂,hG,hreal,hsmall,hperm⟩ := counterexample_sum ε hε
  let α := Fin m ⊕ {j : Fin m // j ≠ i}
  have : Nonempty α := ⟨Sum.inl i⟩
  let n := Fintype.card α
  have hn : 0 < n := Fintype.card_pos
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let e : Fin n ≃ α := (Fintype.equivFin α).symm
  let V := W.submatrix e e
  let H := G.submatrix e e
  refine ⟨n,hn,V,H,?_,?_,?_,?_,?_,?_⟩
  · change (W.submatrix e e)ᴴ * (W.submatrix e e) = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv _ _ _ e _, hW₁, submatrix_one_equiv]
  · change (W.submatrix e e) * (W.submatrix e e)ᴴ = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv _ _ _ e _, hW₂, submatrix_one_equiv]
  · change (G.submatrix e e).rank = 2
    rwa [Matrix.rank_submatrix]
  · intro r s
    exact hreal (e r) (e s)
  · change ‖(W ⊙ G).submatrix e e‖ < ε
    rwa [reindex_norm_eq]
  · intro σ
    let τ : Equiv.Perm α := e.permCongr σ
    have h : (τ.permMatrix ℂ).submatrix e e = σ.permMatrix ℂ := by
      ext r s
      simp [τ, Equiv.toPEquiv_apply, Equiv.permCongr_apply]
    have he : (τ.permMatrix ℂ ⊙ G).submatrix e e = σ.permMatrix ℂ ⊙ H := by
      ext r s
      have hr := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A r s) h
      exact congrArg (fun z : ℂ => z * H r s) hr
    rw [← he,reindex_norm_eq]
    exact hperm τ

end ZhangLiRankTwo
