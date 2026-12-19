import Attainment

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {d : ℕ}

abbrev EmbeddingMat (d : ℕ) := Matrix (Fin d) (Fin 2) ℂ

def twoColumns (u v : Fin d → ℂ) : EmbeddingMat d := fun i j => if j=0 then u i else v i

lemma twoColumns_isometry (u v : Fin d → ℂ) (hu : inner u u=1) (hv : inner v v=1) (huv : inner u v=0) :
    (twoColumns u v).conjTranspose * twoColumns u v = 1 := by
  have hvu : inner v u=0 := by rw [← inner_symm u v,huv,star_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Matrix.conjTranspose_apply,twoColumns]
  · exact hu
  · exact huv
  · exact hvu
  · exact hv

lemma twoColumns_proj (u v : Fin d → ℂ) : twoColumns u v * (twoColumns u v).conjTranspose = proj u+proj v := by
  ext i j
  simp [Matrix.mul_apply,Matrix.conjTranspose_apply,twoColumns,Fin.sum_univ_two,proj,Matrix.vecMulVec_apply]

noncomputable def compress (U : EmbeddingMat d) (A : Mat d) : Mat 2 := U.conjTranspose*A*U
noncomputable def embed (U : EmbeddingMat d) (A : Mat 2) : Mat d := U*A*U.conjTranspose

lemma embed_compress (U : EmbeddingMat d) (A : Mat d) (hA : (U*U.conjTranspose)*A*(U*U.conjTranspose)=A) :
    embed U (compress U A)=A := by
  unfold embed compress
  simpa only [Matrix.mul_assoc] using hA

lemma compress_psd (U : EmbeddingMat d) (A : Mat d) (hA : A.PosSemidef) : (compress U A).PosSemidef :=
  hA.conjTranspose_mul_mul_same U

lemma trace_embed (U : EmbeddingMat d) (hU : U.conjTranspose*U=1) (A : Mat 2) :
    Matrix.trace (embed U A)=Matrix.trace A := by
  rw [embed,Matrix.trace_mul_cycle,hU,Matrix.one_mul]

lemma embed_mul (U : EmbeddingMat d) (hU : U.conjTranspose*U=1) (A B : Mat 2) :
    embed U (A*B)=embed U A*embed U B := by
  unfold embed
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U.conjTranspose U,hU,Matrix.one_mul]

lemma embed_sub (U : EmbeddingMat d) (A B : Mat 2) : embed U (A-B)=embed U A-embed U B := by
  rw [embed,embed,embed,Matrix.mul_sub,Matrix.sub_mul]

lemma embed_average {n : ℕ} (U : EmbeddingMat d) (w : Fin n → ℝ) (A : Fin n → Mat 2) :
    embed U (∑ k,(w k : ℂ) • A k)=∑ k,(w k : ℂ) • embed U (A k) := by
  unfold embed
  simp [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]

lemma embed_proj (U : EmbeddingMat d) (x : Fin 2 → ℂ) : embed U (proj x)=proj (U.mulVec x) := by
  unfold embed proj
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  congr 1
  ext i
  simp only [Matrix.vecMul,Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Pi.star_apply,star_sum,star_mul]

lemma embed_unit (U : EmbeddingMat d) (hU : U.conjTranspose*U=1) (x : Fin 2 → ℂ) (hx : inner x x=1) :
    inner (U.mulVec x) (U.mulVec x)=1 := by
  have h := trace_embed U hU (proj x)
  rw [embed_proj,trace_proj x hx] at h
  have htrace (v : Fin d → ℂ) : Matrix.trace (proj v)=inner v v := by
    simp only [proj,Matrix.trace_vecMulVec,dotProduct,inner,Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [htrace] at h
  exact h

theorem lift_ensemble (U : EmbeddingMat d) (hU : U.conjTranspose*U=1) (A B : Mat 2)
    {n : ℕ} (w : Fin n → ℝ) (x y : Fin n → Fin 2 → ℂ)
    (hx : ∀ k, inner (x k) (x k)=1) (hy : ∀ k, inner (y k) (y k)=1)
    (ha : (∑ k,(w k : ℂ) • proj (x k))=A) (hb : (∑ k,(w k : ℂ) • proj (y k))=B)
    (hd : ∀ k, 0 < w k → proj (x k)-proj (y k)=A-B) :
    let X := fun k => U.mulVec (x k)
    let Y := fun k => U.mulVec (y k)
    (∀ k, inner (X k) (X k)=1) ∧ (∀ k, inner (Y k) (Y k)=1) ∧
      (∑ k,(w k : ℂ) • proj (X k))=embed U A ∧
      (∑ k,(w k : ℂ) • proj (Y k))=embed U B ∧
      (∀ k, 0 < w k → proj (X k)-proj (Y k)=embed U A-embed U B) := by
  dsimp only
  refine ⟨fun k => embed_unit U hU (x k) (hx k),fun k => embed_unit U hU (y k) (hy k),?_,?_,?_⟩
  · rw [← ha,embed_average]; simp_rw [embed_proj]
  · rw [← hb,embed_average]; simp_rw [embed_proj]
  · intro k hk
    rw [← embed_proj,← embed_proj,← embed_sub,hd k hk,embed_sub]

end TsallisEquality
