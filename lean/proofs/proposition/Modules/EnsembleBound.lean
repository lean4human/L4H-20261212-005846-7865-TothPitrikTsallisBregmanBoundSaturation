import PureDivergence

open scoped BigOperators ComplexOrder
open Set

namespace TsallisEquality

variable {d n : ℕ}

lemma quadratic_bound (w : Fin n → ℝ) (M : Fin n → Mat d) (hw : ∀ k, 0 ≤ w k)
    (hs : ∑ k, w k=1) (hM : ∀ k, (M k).conjTranspose=M k) :
    (Matrix.trace (average w M * average w M)).re ≤ ∑ k, w k*(Matrix.trace (M k*M k)).re := by
  have hD := weighted_hermitian w M hM
  change (Matrix.trace ((∑ k, (w k : ℂ) • M k)*(∑ k, (w k : ℂ) • M k))).re ≤ _
  rw [hermitian_trace_sq _ hD]
  simp_rw [hermitian_trace_sq _ (hM _),← coords_energy]
  have h := vector_variance w (fun k => coords (M k)) hs
  rw [coords_mean] at h
  have hnonneg : 0 ≤ ∑ k, w k*energy (fun i => coords (M k) i - mean w (fun k => coords (M k)) i) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hw k) (Finset.sum_nonneg (fun i _ => sq_nonneg _)))
  rw [coords_mean] at hnonneg
  linarith

lemma pure_quadratic_bound (w : Fin n → ℝ) (x y : Fin n → Fin d → ℂ)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k=1)
    (hx : ∀ k, inner (x k) (x k)=1) (hy : ∀ k, inner (y k) (y k)=1)
    (A B : Mat d) (ha : average w (fun k => proj (x k))=A) (hb : average w (fun k => proj (y k))=B) :
    (Matrix.trace ((A-B)*(A-B))).re/2 ≤ ∑ k, w k*(1-Complex.normSq (inner (x k) (y k))) := by
  let M := fun k => proj (x k)-proj (y k)
  have hM : ∀ k, (M k).conjTranspose=M k := by intro k; simp [M,Matrix.conjTranspose_sub,proj_hermitian]
  have hD : average w M=A-B := by
    unfold M
    rw [SpectralState.average_sub,ha,hb]
  have h := quadratic_bound w M hw hs hM
  rw [hD] at h
  change _ ≤ ∑ k, w k*(Matrix.trace ((proj (x k)-proj (y k))*(proj (x k)-proj (y k)))).re at h
  simp_rw [difference_trace _ _ (hx _) (hy _)] at h
  have h2 : (∑ k, w k*(2*(1-Complex.normSq (inner (x k) (y k))))) =
      2*∑ k, w k*(1-Complex.normSq (inner (x k) (y k))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [h2] at h
  linarith

open SpectralState in
theorem ensemble_bound (w : Fin n → ℝ) (x y : Fin n → Fin d → ℂ)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k=1)
    (hx : ∀ k, inner (x k) (x k)=1) (hy : ∀ k, inner (y k) (y k)=1)
    (A B : Mat d) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (ha : average w (fun k => proj (x k))=A) (hb : average w (fun k => proj (y k))=B)
    (q z : ℝ) (hq : 1<q) (hq' : q≤2) (hz : scaledBregman A B q z) :
    z ≤ ∑ k, w k*(1-Complex.normSq (inner (x k) (y k))) ∧
    (z = ∑ k, w k*(1-Complex.normSq (inner (x k) (y k))) →
      ∀ k, 0 < w k → proj (x k)-proj (y k)=A-B) := by
  let P := ofPSD A hA
  let Q := ofPSD B hB
  have hP : P.mat=A := ofPSD_mat _ _
  have hQ : Q.mat=B := ofPSD_mat _ _
  let p := fun k => ofPSD (proj (x k)) (proj_posSemidef (x k))
  let r := fun k => ofPSD (proj (y k)) (proj_posSemidef (y k))
  have hp : ∀ k, (p k).mat=proj (x k) := fun k => ofPSD_mat _ _
  have hr : ∀ k, (r k).mat=proj (y k) := fun k => ofPSD_mat _ _
  have hpa : average w (fun k => (p k).mat)=P.mat := by simp_rw [hp,hP]; exact ha
  have hra : average w (fun k => (r k).mat)=Q.mat := by simp_rw [hr,hQ]; exact hb
  have hval : z=divergence q P Q := by apply divergence_eq_scaled; rwa [hP,hQ]
  have hmatA : ∑ k, (w k : ℂ) • proj (x k)=A := ha
  have hmatB : ∑ k, (w k : ℂ) • proj (y k)=B := hb
  rcases lt_or_eq_of_le hq' with hlt | hq2
  · have hgap := divergence_gap w hw hs P Q p r hpa hra q ⟨hq,hlt⟩
    have hpure : ∀ k, divergence q (p k) (r k) = 1-Complex.normSq (inner (x k) (y k)) :=
      fun k => pure_divergence _ _ _ _ (hx k) (hy k) (hp k) (hr k) q hq
    have hgap' := hgap.1
    simp_rw [hpure,← hval] at hgap'
    refine ⟨by linarith,?_⟩
    intro he
    have heq : (∑ k, w k*divergence q (p k) (r k))=divergence q P Q := by simp_rw [hpure,← hval]; exact he.symm
    have hsq := divergence_equality_quadratic w hw hs P Q p r hpa hra q ⟨hq,hlt⟩ heq
    simp_rw [hp,hr,hP,hQ] at hsq
    have hherm (k : Fin n) : (proj (x k)-proj (y k)).conjTranspose=proj (x k)-proj (y k) := by
      simp [Matrix.conjTranspose_sub,proj_hermitian]
    have hAB : (A-B).conjTranspose=A-B := by
      rw [Matrix.conjTranspose_sub,show A.conjTranspose=A from hA.isHermitian,show B.conjTranspose=B from hB.isHermitian]
    simp only [hsInner,hherm,hAB] at hsq
    simp_rw [difference_trace _ _ (hx _) (hy _)] at hsq
    have h2 : (∑ k, w k*(2*(1-Complex.normSq (inner (x k) (y k))))) =
      2*∑ k, w k*(1-Complex.normSq (inner (x k) (y k))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [h2] at hsq
    let z2 := divergence 2 P Q
    have hz2 : scaledBregman A B 2 z2 := by
      rw [← hP,← hQ]
      exact divergence_is_scaled 2 P Q
    have eq2 := quadratic_value hz2
    apply (quadratic_ensemble w x y hw hs hx hy hmatA hmatB hz2).mp
    linarith
  · subst q
    refine ⟨?_,?_⟩
    · rw [quadratic_value hz]; exact pure_quadratic_bound w x y hw hs hx hy A B ha hb
    · intro he
      exact (quadratic_ensemble w x y hw hs hx hy hmatA hmatB hz).mp he.symm

end TsallisEquality
