import FunctionalUniqueness

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma overlap_row_sum (v : ι → ℂ) (u : ι → ι → ℂ) (hv : inner v v = 1)
    (hu : ∀ i j, inner (u i) (u j) = if i=j then 1 else 0) :
    ∑ j, Complex.normSq (inner v (u j)) = 1 := by
  have h : Matrix.trace (proj v * (∑ j, proj (u j))) = 1 := by
    rw [proj_sum_eq_one u hu, Matrix.mul_one, trace_proj v hv]
  rw [Matrix.mul_sum, Matrix.trace_sum] at h
  simp_rw [proj_trace] at h
  exact_mod_cast h

lemma overlap_col_sum (u : ι → ℂ) (v : ι → ι → ℂ) (hu : inner u u = 1)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0) :
    ∑ i, Complex.normSq (inner (v i) u) = 1 := by
  have h := overlap_row_sum u v hu hv
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← inner_symm u (v i)]
  exact Complex.normSq_conj _

lemma trace_bregman_modes (v u : ι → ι → ℂ) (e f : ι → ℝ) (q : ℝ)
    (hv : ∀ i j, inner (v i) (v j) = if i=j then 1 else 0)
    (hu : ∀ i j, inner (u i) (u j) = if i=j then 1 else 0) :
    (Matrix.trace (∑ i, (Real.rpow (e i) q : ℂ) • proj (v i))).re / q +
      (q-1)/q * (Matrix.trace (∑ j, (Real.rpow (f j) q : ℂ) • proj (u j))).re -
      (Matrix.trace ((∑ i, (e i : ℂ) • proj (v i)) *
        (∑ j, (Real.rpow (f j) (q-1) : ℂ) • proj (u j)))).re =
    ∑ i, ∑ j, Complex.normSq (inner (v i) (u j)) * g q (e i) (f j) := by
  have hv' : ∀ i, inner (v i) (v i) = 1 := by intro i; simp [hv]
  have hu' : ∀ j, inner (u j) (u j) = 1 := by intro j; simp [hu]
  rw [trace_spectral _ _ hv',trace_spectral _ _ hu',trace_two_spectral]
  simp only [Complex.re_sum,Complex.ofReal_re]
  have hrow : ∀ i, ∑ j, Complex.normSq (inner (v i) (u j)) = 1 :=
    fun i => overlap_row_sum (v i) u (hv' i) hu
  have hcol : ∀ j, ∑ i, Complex.normSq (inner (v i) (u j)) = 1 :=
    fun j => overlap_col_sum (u j) v (hu' j) hv
  have h1 : (∑ i, Real.rpow (e i) q)/q = ∑ i, ∑ j, Complex.normSq (inner (v i) (u j)) * (Real.rpow (e i) q/q) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_mul,hrow,one_mul]
  have h2 : (q-1)/q*(∑ j, Real.rpow (f j) q) = ∑ i, ∑ j, Complex.normSq (inner (v i) (u j)) * ((q-1)/q*Real.rpow (f j) q) := by
    rw [Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset ι))]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul,hcol,one_mul]
  rw [h1,h2]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change Complex.normSq (inner (v i) (u j)) * ((e i)^q / q) +
      Complex.normSq (inner (v i) (u j)) * ((q-1)/q * (f j)^q) -
      e i * (f j)^(q-1) * Complex.normSq (inner (v i) (u j)) = _
  unfold g
  ring

variable {d : ℕ}

theorem spectral_bregman_formula {A B : Mat d} {q value : ℝ} (h : scaledBregman A B q value) :
    ∃ (v u : Fin d → Fin d → ℂ) (e f : Fin d → ℝ),
      (∀ i j, inner (v i) (v j) = if i=j then 1 else 0) ∧
      (∀ i j, inner (u i) (u j) = if i=j then 1 else 0) ∧
      (∀ i, 0 ≤ e i) ∧ (∀ j, 0 ≤ f j) ∧
      A = ∑ i, (e i : ℂ) • proj (v i) ∧ B = ∑ j, (f j : ℂ) • proj (u j) ∧
      value = ∑ i, ∑ j, Complex.normSq (inner (v i) (u j)) * g q (e i) (f j) := by
  obtain ⟨Aq,Bq,Bqm,hA,hB,hBqm,hval⟩ := h
  obtain ⟨v,e,hv,he,ha,haq⟩ := hA
  obtain ⟨u,f,hu,hf,hb,hbq⟩ := hB
  obtain ⟨u',f',hu',_,hb',hbqm⟩ := hBqm
  have heq : (∑ j, (f' j : ℂ) • proj (u' j)) = ∑ j, (f j : ℂ) • proj (u j) := hb'.symm.trans hb
  have hpow := spectral_functions_unique u' u f' f hu' hu heq (fun r => (Real.rpow r (q-1) : ℂ))
  refine ⟨v,u,e,f,hv,hu,he,hf,ha,hb,?_⟩
  rw [hval,haq,hbq,hbqm,hpow,ha]
  exact trace_bregman_modes v u e f q hv hu

end TsallisEquality
