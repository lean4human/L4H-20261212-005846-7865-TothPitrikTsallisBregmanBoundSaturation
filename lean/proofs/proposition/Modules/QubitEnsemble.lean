import QubitForm

open scoped BigOperators ComplexOrder

namespace TsallisEquality

lemma qubit_midpoint (a : ℝ) (z w : ℂ) :
    (1/2 : ℂ) • qubitMat a (z+w) + (1/2 : ℂ) • qubitMat a (z-w)=qubitMat a z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitMat,Matrix.add_apply,star_add,star_sub] <;> ring

lemma qubit_diff (a : ℝ) (z z' : ℂ) :
    qubitMat a z-qubitMat (1-a) z=qubitMat a z'-qubitMat (1-a) z' := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitMat,Matrix.sub_apply]

theorem swapped_ensemble (a : ℝ) (z : ℂ) (ha : 0 ≤ a) (ha' : a≤1)
    (hz : Complex.normSq z≤a*(1-a)) :
    ∃ (x y : Fin 2 → Fin 2 → ℂ),
      (∀ k, inner (x k) (x k)=1) ∧ (∀ k, inner (y k) (y k)=1) ∧
      (∑ k, ((1/2:ℝ):ℂ) • proj (x k))=qubitMat a z ∧
      (∑ k, ((1/2:ℝ):ℂ) • proj (y k))=qubitMat (1-a) z ∧
      (∀ k, proj (x k)-proj (y k)=qubitMat a z-qubitMat (1-a) z) := by
  obtain ⟨w,hplus,hminus⟩ := two_circle_points (a*(1-a)) z hz
  have hs (v : ℂ) (hv : Complex.normSq v=a*(1-a)) : Complex.normSq v=(1-a)*(1-(1-a)) := by rw [hv]; ring
  obtain ⟨xp,hxp,hxpm⟩ := qubit_pure a (z+w) ha ha' hplus
  obtain ⟨xm,hxm,hxmm⟩ := qubit_pure a (z-w) ha ha' hminus
  obtain ⟨yp,hyp,hypm⟩ := qubit_pure (1-a) (z+w) (by linarith) (by linarith) (hs _ hplus)
  obtain ⟨ym,hym,hymm⟩ := qubit_pure (1-a) (z-w) (by linarith) (by linarith) (hs _ hminus)
  refine ⟨![xp,xm],![yp,ym],?_,?_,?_,?_,?_⟩
  · intro k; fin_cases k <;> simp [hxp,hxm]
  · intro k; fin_cases k <;> simp [hyp,hym]
  · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hxpm,hxmm]
    norm_num
    exact qubit_midpoint a z w
  · simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,hypm,hymm]
    norm_num
    exact qubit_midpoint (1-a) z w
  · intro k
    fin_cases k
    · change proj xp-proj yp=_
      rw [hxpm,hypm]
      exact qubit_diff a (z+w) z
    · change proj xm-proj ym=_
      rw [hxmm,hymm]
      exact qubit_diff a (z-w) z

end TsallisEquality
