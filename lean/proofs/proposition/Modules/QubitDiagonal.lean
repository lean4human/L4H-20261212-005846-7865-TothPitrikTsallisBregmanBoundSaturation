import QubitEnsemble

open scoped BigOperators ComplexOrder

namespace TsallisEquality

lemma compressed_density {d : ℕ} (U : EmbeddingMat d) (hU : U.conjTranspose*U=1)
    (A : Mat d) (hA : density A) (hS : (U*U.conjTranspose)*A*(U*U.conjTranspose)=A) :
    density (compress U A) := by
  refine ⟨compress_psd U A hA.1,?_⟩
  rw [← trace_embed U hU (compress U A),embed_compress U A hS]
  exact hA.2

lemma compressed_purity {d : ℕ} (U : EmbeddingMat d) (hU : U.conjTranspose*U=1)
    (A : Mat d) (hS : (U*U.conjTranspose)*A*(U*U.conjTranspose)=A) :
    (Matrix.trace (compress U A*compress U A)).re=(Matrix.trace (A*A)).re := by
  rw [← trace_embed U hU (compress U A*compress U A),embed_mul U hU,embed_compress U A hS]

lemma compress_sub {d : ℕ} (U : EmbeddingMat d) (A B : Mat d) : compress U (A-B)=compress U A-compress U B := by
  rw [compress,compress,compress,Matrix.mul_sub,Matrix.sub_mul]

theorem qubit_constant_ensemble (A B : Mat 2) (hA : density A) (hB : density B) (hne : A≠B)
    (hpur : (Matrix.trace (A*A)).re=(Matrix.trace (B*B)).re) :
    ∃ (x y : Fin 2 → Fin 2 → ℂ),
      (∀ k, inner (x k) (x k)=1) ∧ (∀ k, inner (y k) (y k)=1) ∧
      (∑ k, ((1/2:ℝ):ℂ) • proj (x k))=A ∧ (∑ k, ((1/2:ℝ):ℂ) • proj (y k))=B ∧
      (∀ k, proj (x k)-proj (y k)=A-B) := by
  let D := A-B
  have hD : D.IsHermitian := by
    change (A-B).conjTranspose=A-B
    rw [Matrix.conjTranspose_sub,show A.conjTranspose=A from hA.1.isHermitian,
      show B.conjTranspose=B from hB.1.isHermitian]
  let U : EmbeddingMat 2 := hD.eigenvectorUnitary
  have hUL : U.conjTranspose*U=1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have hUR : U*U.conjTranspose=1 := mul_eq_one_comm.mp hUL
  have hSA : (U*U.conjTranspose)*A*(U*U.conjTranspose)=A := by simp [hUR]
  have hSB : (U*U.conjTranspose)*B*(U*U.conjTranspose)=B := by simp [hUR]
  let A' := compress U A
  let B' := compress U B
  have hA' : density A' := compressed_density U hUL A hA hSA
  have hB' : density B' := compressed_density U hUL B hB hSB
  have hne' : A'≠B' := by
    intro h
    apply hne
    have hh := congrArg (embed U) h
    simpa [A',B',embed_compress U A hSA,embed_compress U B hSB] using hh
  have hpur' : (Matrix.trace (A'*A')).re=(Matrix.trace (B'*B')).re := by
    change (Matrix.trace (compress U A*compress U A)).re=(Matrix.trace (compress U B*compress U B)).re
    rw [compressed_purity U hUL A hSA,compressed_purity U hUL B hSB,hpur]
  have hdiag : compress U D = Matrix.diagonal (fun i => (hD.eigenvalues i:ℂ)) := by
    have h := hD.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h
    exact h
  have hoff : A' 0 1=B' 0 1 := by
    have hh := congrArg (fun M : Mat 2 => M 0 1) hdiag
    change compress U (A-B) 0 1 = _ at hh
    rw [compress_sub] at hh
    simp [Matrix.diagonal_apply] at hh
    exact sub_eq_zero.mp hh
  obtain ⟨a,z,ha,ha',hz,haq,hbq⟩ := qubit_swapped A' B' hA' hB' hne' hpur' hoff
  obtain ⟨x,y,hx,hy,hxsum,hysum,hdiff⟩ := swapped_ensemble a z ha ha' hz
  have hsumA : (∑ k, ((1/2:ℝ):ℂ) • proj (x k))=A' := hxsum.trans haq.symm
  have hsumB : (∑ k, ((1/2:ℝ):ℂ) • proj (y k))=B' := hysum.trans hbq.symm
  have hdiff' : ∀ k, (0:ℝ)<1/2 → proj (x k)-proj (y k)=A'-B' := by
    intro k _
    rw [haq,hbq,hdiff]
  obtain ⟨hX,hY,hXA,hYB,hXY⟩ := lift_ensemble U hUL A' B' (fun _ => (1/2:ℝ)) x y hx hy hsumA hsumB hdiff'
  have hEA : embed U A'=A := embed_compress U A hSA
  have hEB : embed U B'=B := embed_compress U B hSB
  refine ⟨fun k => U.mulVec (x k),fun k => U.mulVec (y k),hX,hY,?_,?_,?_⟩
  · simpa only [hEA] using hXA
  · simpa only [hEB] using hYB
  · intro k
    simpa only [hEA,hEB] using hXY k (by norm_num)

end TsallisEquality
