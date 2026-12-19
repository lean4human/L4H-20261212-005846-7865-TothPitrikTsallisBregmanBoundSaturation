import EnsembleBound

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {d : ℕ}

def density (A : Mat d) : Prop := A.PosSemidef ∧ Matrix.trace A=1

def overlapCosts (A B : Mat d) : Set ℝ :=
  { c | ∃ (n : ℕ) (w : Fin n → ℝ) (x y : Fin n → Fin d → ℂ),
      (∀ k, 0 ≤ w k) ∧ (∑ k, w k)=1 ∧ (∀ k, inner (x k) (x k)=1) ∧
      (∀ k, inner (y k) (y k)=1) ∧ (∑ k, (w k : ℂ) • proj (x k))=A ∧
      (∑ k, (w k : ℂ) • proj (y k))=B ∧ c=∑ k, w k*(1-Complex.normSq (inner (x k) (y k))) }

def values (A B : Mat d) : Set ℝ := {z | ∃ q : ℝ, 1<q ∧ q≤2 ∧ scaledBregman A B q z}

def characterization (A B : Mat d) : Prop := A=B ∨ (Matrix.trace (A*A)).re=(Matrix.trace (B*B)).re ∧
  ∃ u v : Fin d → ℂ, inner u u=1 ∧ inner v v=1 ∧ inner u v=0 ∧
    let P := proj u+proj v
    P*A*P=A ∧ P*B*P=B

theorem attainment_necessary (A B : Mat d) (hA : density A) (hB : density B)
    (h : ∃ z, IsLeast (overlapCosts A B) z ∧ IsGreatest (values A B) z) : characterization A B := by
  obtain ⟨z,hcost,hval⟩ := h
  obtain ⟨n,w,x,y,hw,hs,hx,hy,ha,hb,hz⟩ := hcost.1
  obtain ⟨q,hq,hq',hval⟩ := hval.1
  have he := (ensemble_bound w x y hw hs hx hy A B hA.1 hB.1 ha hb q z hq hq' hval).2 hz
  rcases common_support_of_constant_difference w x y hw hs hx hy A B ha hb he with h | h
  · exact Or.inl h
  · exact Or.inr ⟨congrArg Complex.re (equal_purities_of_constant_difference w x y hw hx hy A B ha hb he),h⟩

lemma attainable_of_constant_difference {n : ℕ} (A B : Mat d) (hA : density A) (hB : density B)
    (w : Fin n → ℝ) (x y : Fin n → Fin d → ℂ) (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k=1)
    (hx : ∀ k, inner (x k) (x k)=1) (hy : ∀ k, inner (y k) (y k)=1)
    (ha : (∑ k, (w k : ℂ) • proj (x k))=A) (hb : (∑ k, (w k : ℂ) • proj (y k))=B)
    (hd : ∀ k, 0 < w k → proj (x k)-proj (y k)=A-B) :
    ∃ z, IsLeast (overlapCosts A B) z ∧ IsGreatest (values A B) z := by
  let P := SpectralState.ofPSD A hA.1
  let Q := SpectralState.ofPSD B hB.1
  let z := SpectralState.divergence 2 P Q
  have hz : scaledBregman A B 2 z := by
    rw [← SpectralState.ofPSD_mat A hA.1,← SpectralState.ofPSD_mat B hB.1]
    exact SpectralState.divergence_is_scaled 2 P Q
  have he := (quadratic_ensemble w x y hw hs hx hy ha hb hz).mpr hd
  refine ⟨z,⟨⟨n,w,x,y,hw,hs,hx,hy,ha,hb,he.symm⟩,?_⟩,⟨⟨2,by norm_num,le_rfl,hz⟩,?_⟩⟩
  · intro c hc
    obtain ⟨m,u,a,b,hu,hu',hax,hby,hma,hmb,hc⟩ := hc
    have hh := (ensemble_bound u a b hu hu' hax hby A B hA.1 hB.1 hma hmb 2 z (by norm_num) le_rfl hz).1
    rwa [← hc] at hh
  · intro c hc
    obtain ⟨q,hq,hq',hc⟩ := hc
    have hh := (ensemble_bound w x y hw hs hx hy A B hA.1 hB.1 ha hb q c hq hq' hc).1
    rwa [he] at hh

lemma same_state_attainable (A : Mat d) (hA : density A) :
    ∃ z, IsLeast (overlapCosts A A) z ∧ IsGreatest (values A A) z := by
  let P := SpectralState.ofPSD A hA.1
  have hP : P.mat=A := SpectralState.ofPSD_mat A hA.1
  have hv : ∀ i, inner (P.v i) (P.v i)=1 := by intro i; simp [P.orthonormal]
  have hs : ∑ i,P.e i=1 := by
    have h := hA.2
    rw [← hP] at h
    change Matrix.trace (∑ i,(P.e i : ℂ) • proj (P.v i))=1 at h
    rw [trace_spectral P.v _ hv] at h
    exact_mod_cast h
  apply attainable_of_constant_difference A A hA hA P.e P.v P.v P.nonneg hs hv hv hP hP
  intro k _
  rw [sub_self,sub_self]

end TsallisEquality
