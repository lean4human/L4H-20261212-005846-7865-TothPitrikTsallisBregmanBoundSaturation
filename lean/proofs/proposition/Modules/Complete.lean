import QubitDiagonal

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {d : ℕ}

theorem attainment_sufficient (A B : Mat d) (hA : density A) (hB : density B)
    (h : characterization A B) : ∃ z, IsLeast (overlapCosts A B) z ∧ IsGreatest (values A B) z := by
  by_cases hAB : A=B
  · subst B
    exact same_state_attainable A hA
  rcases h with hab | ⟨hp,u,v,hu,hv,huv,hS⟩
  · contradiction
  let U := twoColumns u v
  have hUL : U.conjTranspose*U=1 := twoColumns_isometry u v hu hv huv
  have hUR : U*U.conjTranspose=proj u+proj v := twoColumns_proj u v
  have hSA : (U*U.conjTranspose)*A*(U*U.conjTranspose)=A := by rw [hUR]; exact hS.1
  have hSB : (U*U.conjTranspose)*B*(U*U.conjTranspose)=B := by rw [hUR]; exact hS.2
  let A' := compress U A
  let B' := compress U B
  have hA' : density A' := compressed_density U hUL A hA hSA
  have hB' : density B' := compressed_density U hUL B hB hSB
  have hne' : A'≠B' := by
    intro h
    apply hAB
    have he := congrArg (embed U) h
    simpa [A',B',embed_compress U A hSA,embed_compress U B hSB] using he
  have hp' : (Matrix.trace (A'*A')).re=(Matrix.trace (B'*B')).re := by
    change (Matrix.trace (compress U A*compress U A)).re=(Matrix.trace (compress U B*compress U B)).re
    rw [compressed_purity U hUL A hSA,compressed_purity U hUL B hSB,hp]
  obtain ⟨x,y,hx,hy,hxsum,hysum,hdiff⟩ := qubit_constant_ensemble A' B' hA' hB' hne' hp'
  let w : Fin 2 → ℝ := fun _ => 1/2
  obtain ⟨hX,hY,hXA,hYB,hXY⟩ := lift_ensemble U hUL A' B' w x y hx hy hxsum hysum (fun k _ => hdiff k)
  have hEA : embed U A'=A := embed_compress U A hSA
  have hEB : embed U B'=B := embed_compress U B hSB
  rw [hEA] at hXA
  rw [hEB] at hYB
  simp only [hEA,hEB] at hXY
  exact attainable_of_constant_difference A B hA hB w _ _ (by intro k; norm_num [w])
    (by norm_num [w,Fin.sum_univ_two]) hX hY hXA hYB hXY

theorem equality_characterization (A B : Mat d) (hA : density A) (hB : density B) :
    (∃ z, IsLeast (overlapCosts A B) z ∧ IsGreatest (values A B) z) ↔ characterization A B :=
  ⟨attainment_necessary A B hA hB,attainment_sufficient A B hA hB⟩

end TsallisEquality
