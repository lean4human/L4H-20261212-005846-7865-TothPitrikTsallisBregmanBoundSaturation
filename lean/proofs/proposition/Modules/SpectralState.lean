import ShiftedGap

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {d : ℕ}

structure SpectralState (d : ℕ) where
  v : Fin d → Fin d → ℂ
  e : Fin d → ℝ
  orthonormal : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0
  nonneg : ∀ i, 0 ≤ e i

namespace SpectralState

noncomputable def mat (P : SpectralState d) : Mat d := ∑ i, (P.e i : ℂ) • proj (P.v i)
noncomputable def powMat (P : SpectralState d) (q : ℝ) : Mat d := ∑ i, (Real.rpow (P.e i) q : ℂ) • proj (P.v i)

lemma hermitian (P : SpectralState d) : P.mat.conjTranspose = P.mat :=
  weighted_hermitian P.e _ (fun _ => proj_hermitian _)

lemma spectralPower (P : SpectralState d) (q : ℝ) : TsallisEquality.spectralPower P.mat q (P.powMat q) :=
  ⟨P.v,P.e,P.orthonormal,P.nonneg,rfl,rfl⟩

noncomputable def ofPSD (A : Mat d) (hA : A.PosSemidef) : SpectralState d where
  v i := ⇑(hA.isHermitian.eigenvectorBasis i)
  e := hA.isHermitian.eigenvalues
  orthonormal := by
    intro i j
    have h := orthonormal_iff_ite.mp hA.isHermitian.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm] at h
    exact h
  nonneg := hA.eigenvalues_nonneg

lemma ofPSD_mat (A : Mat d) (hA : A.PosSemidef) : (ofPSD A hA).mat=A := by
  rw [mat,spectral_sum_matrix]
  have h := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have hV : basisMat (ofPSD A hA).v = (hA.isHermitian.eigenvectorUnitary : Mat d) := by
    ext i j
    rfl
  rw [hV]
  exact h.symm

lemma proj_posSemidef (v : Fin d → ℂ) : (proj v).PosSemidef := by
  exact Matrix.posSemidef_vecMulVec_self_star v

noncomputable def divergence (q : ℝ) (P Q : SpectralState d) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (inner (P.v i) (Q.v j)) * g q (P.e i) (Q.e j)

lemma divergence_is_scaled (q : ℝ) (P Q : SpectralState d) :
    scaledBregman P.mat Q.mat q (divergence q P Q) := by
  refine ⟨P.powMat q,Q.powMat q,Q.powMat (q-1),P.spectralPower q,Q.spectralPower q,Q.spectralPower (q-1),?_⟩
  exact (trace_bregman_modes P.v Q.v P.e Q.e q P.orthonormal Q.orthonormal).symm

lemma divergence_eq_scaled (q : ℝ) (P Q : SpectralState d) (z : ℝ)
    (hz : scaledBregman P.mat Q.mat q z) : z = divergence q P Q := by
  obtain ⟨Aq,Bq,Bqm,hA,hB,hBqm,hz⟩ := hz
  obtain ⟨a,e,ha,_,ha0,haq⟩ := hA
  obtain ⟨b,f,hb,_,hb0,hbq⟩ := hB
  obtain ⟨b',f',hb',_,hb0',hbqm⟩ := hBqm
  have h1 := spectral_functions_unique a P.v e P.e ha P.orthonormal ha0.symm (fun r => (Real.rpow r q : ℂ))
  have h2 := spectral_functions_unique b Q.v f Q.e hb Q.orthonormal hb0.symm (fun r => (Real.rpow r q : ℂ))
  have h3 := spectral_functions_unique b' Q.v f' Q.e hb' Q.orthonormal hb0'.symm (fun r => (Real.rpow r (q-1) : ℂ))
  rw [hz,haq,hbq,hbqm,h1,h2,h3]
  exact trace_bregman_modes P.v Q.v P.e Q.e q P.orthonormal Q.orthonormal

end SpectralState

end TsallisEquality
