import OrthonormalSupport

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem common_support_of_constant_difference (w : κ → ℝ) (x y : κ → ι → ℂ)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hx : ∀ k, inner (x k) (x k) = 1) (hy : ∀ k, inner (y k) (y k) = 1)
    (A B : Matrix ι ι ℂ) (ha : (∑ k, (w k : ℂ) • proj (x k)) = A)
    (hb : (∑ k, (w k : ℂ) • proj (y k)) = B)
    (hd : ∀ k, 0 < w k → proj (x k) - proj (y k) = A - B) :
    A = B ∨ ∃ u v : ι → ℂ, inner u u = 1 ∧ inner v v = 1 ∧ inner u v = 0 ∧
      let P := proj u + proj v
      P * A * P = A ∧ P * B * P = B := by
  by_cases hAB : A = B
  · exact Or.inl hAB
  have hneq : A-B ≠ 0 := sub_ne_zero.mpr hAB
  have hpos : ∃ k, 0 < w k := by
    by_contra! h
    have hz : ∀ k, w k = 0 := fun k => le_antisymm (h k) (hw k)
    simp [hz] at hs
  obtain ⟨k,hk⟩ := hpos
  have hneqk : proj (x k) - proj (y k) ≠ 0 := by rw [hd k hk]; exact hneq
  obtain ⟨z,hzz,hxz,hR0⟩ := orthonormal_pair_support (x k) (y k) (hx k) (hy k) hneqk
  let R := proj (x k) + proj z
  have hR : R*(A-B) = A-B := by
    rw [← hd k hk]
    exact hR0
  have hRH : R.conjTranspose = R := by simp [R,Matrix.conjTranspose_add,proj_hermitian]
  have hAH : A.conjTranspose = A := by rw [← ha]; exact weighted_hermitian w _ (fun k => proj_hermitian _)
  have hBH : B.conjTranspose = B := by rw [← hb]; exact weighted_hermitian w _ (fun k => proj_hermitian _)
  have hRA : R*A = A := by
    rw [← ha,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases (hw j).eq_or_lt with hj | hj
    · simp [← hj]
    · have hn : proj (x j) - proj (y j) ≠ 0 := by rw [hd j hj]; exact hneq
      have hRj : R*(proj (x j) - proj (y j)) = proj (x j) - proj (y j) := by
        rw [hd j hj]; exact hR
      rw [Matrix.mul_smul,supported_by_difference _ _ (hx j) (hy j) R hn hRj]
  have hRB : R*B = B := by
    rw [← hb,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases (hw j).eq_or_lt with hj | hj
    · simp [← hj]
    · have hdiff : proj (y j) - proj (x j) = -(A-B) := by rw [← hd j hj]; abel
      have hn : proj (y j) - proj (x j) ≠ 0 := by rw [hdiff]; exact neg_ne_zero.mpr hneq
      have hRj : R*(proj (y j) - proj (x j)) = proj (y j) - proj (x j) := by
        rw [hdiff,mul_neg,hR]
      rw [Matrix.mul_smul,supported_by_difference _ _ (hy j) (hx j) R hn hRj]
  have hAR : A*R = A := by
    have hh := congrArg Matrix.conjTranspose hRA
    simpa [Matrix.conjTranspose_mul,hRH,hAH] using hh
  have hBR : B*R = B := by
    have hh := congrArg Matrix.conjTranspose hRB
    simpa [Matrix.conjTranspose_mul,hRH,hBH] using hh
  exact Or.inr ⟨x k,z,hx k,hzz,hxz,by change R*A*R=A ∧ R*B*R=B; rw [hRA,hRB,hAR,hBR]; exact ⟨rfl,rfl⟩⟩

end TsallisEquality
