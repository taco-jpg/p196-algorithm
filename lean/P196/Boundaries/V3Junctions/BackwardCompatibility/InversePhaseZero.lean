import P196.Boundaries.V3Junctions.JunctionTail.EvenSplice
import P196.Boundaries.V3Junctions.JunctionTail.TailDynamics

/-! inverse obstruction for one exact fixed-background phase1 suffix.
The target has one trailing V tile, as in V3JunctionClosure.edge. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem last_decomp (J : List Nat) (hJ : 0<J.length) : ∃ A x, J=A++[x] := by
  cases h : J.reverse with
  | nil =>
    have hl := congrArg List.length h
    simp only [List.length_reverse,List.length_nil] at hl
    omega
  | cons x A =>
    refine ⟨A.reverse,x,?_⟩
    have hr := congrArg List.reverse h
    simpa only [List.reverse_reverse,List.reverse_cons] using hr

private theorem last_four (J : List Nat) (hl : 4≤J.length) :
    ∃ A b a y x, J=A++[b,a,y,x] := by
  obtain ⟨J3,x,hx⟩ := last_decomp J (by omega)
  have hl3 : 3≤J3.length := by
    rw [hx] at hl
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨J2,y,hy⟩ := last_decomp J3 (by omega)
  have hl2 : 2≤J2.length := by
    rw [hy] at hl3
    simp only [List.length_append,List.length_cons,List.length_nil] at hl3
    omega
  obtain ⟨J1,a,ha⟩ := last_decomp J2 (by omega)
  have hl1 : 1≤J1.length := by
    rw [ha] at hl2
    simp only [List.length_append,List.length_cons,List.length_nil] at hl2
    omega
  obtain ⟨A,b,hb⟩ := last_decomp J1 (by omega)
  exact ⟨A,b,a,y,x,by simp only [hx,hy,ha,hb,List.append_assoc,List.cons_append,List.nil_append]⟩

private theorem inverse_arithmetic_a (x y a e : Nat)
    (hx : x=4 ∨ x=13) (hy : y=1 ∨ y=10) (ha : a≤18) (he : e≤1)
    (h : (y+(a+e)/10)%10+(a+(y+(x+1)/10)/10)%10=4) : a=3 ∨ a=12 := by
  have hf : ∀ a : Fin 19, ∀ e : Fin 2,
    ((1+(a.val+e.val)/10)%10+a.val%10=4 → a.val=3 ∨ a.val=12) ∧
    ((10+(a.val+e.val)/10)%10+(a.val+1)%10=4 → a.val=3 ∨ a.val=12) := by decide +kernel
  have hf' := hf ⟨a,by omega⟩ ⟨e,by omega⟩
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact hf'.1 (by simpa using h)
  · exact hf'.2 (by simpa using h)
  · exact hf'.1 (by simpa using h)
  · exact hf'.2 (by simpa using h)

private theorem inverse_arithmetic_b (x y a b c : Nat)
    (hx : x=4 ∨ x=13) (hy : y=1 ∨ y=10) (ha : a=3 ∨ a=12)
    (hb : b≤18) (hc : c≤1)
    (h : (a+(b+c)/10)%10+(b+(a+(y+(x+1)/10)/10)/10)%10=11) : b=8 ∨ b=17 := by
  have hf : ∀ b : Fin 19, ∀ c : Fin 2,
    ((3+(b.val+c.val)/10)%10+b.val%10=11 → b.val=8 ∨ b.val=17) ∧
    ((12+(b.val+c.val)/10)%10+(b.val+1)%10=11 → b.val=8 ∨ b.val=17) := by decide +kernel
  have hf' := hf ⟨b,by omega⟩ ⟨c,by omega⟩
  rcases ha with rfl | rfl
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals exact hf'.1 (by simpa using h)
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    all_goals exact hf'.2 (by simpa using h)

private theorem inverse_indices (t : Nat) (A D : List Nat) (b a y x : Nat)
    (ht : t%6=0) (hJ : ∀ v ∈ A++[b,a,y,x], v≤18)
    (h : mwNextJ 10 (B t) (U t) (A++[b,a,y,x]) (V t) (C t) =
      U (t+1) ++ ((D++[4,11,4,5]) ++ V (t+1))) :
    let c := (norm 10 A (mwcU 10 (B t) (U t))).2
    (y+(a+(b+c)/10)/10)%10+(a+(y+(x+1)/10)/10)%10=4 ∧
    (a+(b+c)/10)%10+(b+(a+(y+(x+1)/10)/10)/10)%10=11 ∧
    (b+c)%10≤4 := by
  have hb : ∀ v ∈ (A++[b,a,y])++[x], v≤18 := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ
  have hm := ((even_splice_iff t (A++[b,a,y]) (D++[4,11,4,5]) x
    (by omega) hb).mp
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)).2
  have hr : rightCarry t=1 := by simp [rightCarry,ht]
  let lo := (norm 10 ((A++[b,a,y])++[x]) (mwcU 10 (B t) (U t))).1.reverse
  let hi := (norm 10 (A++[b,a,y]).reverse ((x+rightCarry t)/10)).1 ++
    [(norm 10 (U t).reverse
      (mweJb 10 (B t) (U t) ((A++[b,a,y])++[x]) (V t) (C t))).1.headD 0]
  have hrev : List.zipWith (·+·) lo hi = (D++[4,11,4,5]).reverse := by
    have hh := congrArg List.reverse hm
    unfold evenMiddle at hh
    rw [List.reverse_zipWith (by simp [norm_length])] at hh
    simpa only [List.reverse_cons,List.reverse_reverse] using hh
  have h1 := congrArg (fun z : List Nat => z[1]?) hrev
  have h2 := congrArg (fun z : List Nat => z[2]?) hrev
  have h3 : (List.zipWith (·+·) lo hi)[3]?=some 4 := by
    rw [hrev]
    simp
  have hl : lo[3]?=some ((b+(norm 10 A (mwcU 10 (B t) (U t))).2)%10) := by
    simp [lo,norm_append,norm_cons,List.reverse_append,List.reverse_cons]
  obtain ⟨l,r,hlo,_,hsum⟩ := List.getElem?_zipWith_eq_some.mp h3
  have he : l=(b+(norm 10 A (mwcU 10 (B t) (U t))).2)%10 := by
    rw [hl] at hlo
    exact (Option.some.inj hlo).symm
  refine ⟨?_,?_,?_⟩
  · simpa [List.getElem?_zipWith,lo,hi,norm_append,norm_cons,hr,
      List.reverse_append,List.reverse_cons] using h1
  · simpa [List.getElem?_zipWith,lo,hi,norm_append,norm_cons,hr,
      List.reverse_append,List.reverse_cons] using h2
  · dsimp
    omega

/-- In the fixed one-tile splice, a phase1 suffix `[4,11,4,5]` has no
bounded phase0 predecessor, irrespective of the earlier junction coefficients. -/
theorem no_phase0_predecessor_41145 (t : Nat) (J D : List Nat)
    (ht : t%6=0) (hJ : ∀ v ∈ J, v≤18) :
    mwNextJ 10 (B t) (U t) J (V t) (C t) ≠
      U (t+1) ++ ((D++[4,11,4,5]) ++ V (t+1)) := by
  intro h
  have hl := splice_length t J (D++[4,11,4,5]) hJ h
  have hlen : 4≤J.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨A,b,a,y,x,hshape⟩ := last_four J hlen
  subst J
  have hp := inverse_indices t A D b a y x ht hJ h
  let c := (norm 10 A (mwcU 10 (B t) (U t))).2
  have hc : c≤1 := by
    apply norm_carry_le_one 10 (by decide) A _
    · intro v hv
      exact hJ v (by simp [hv])
    · exact (background_hyp t (A++[b,a,y,x]) hJ).cU_le
  have hb : b≤18 := hJ b (by simp)
  have ha : a≤18 := hJ a (by simp)
  have hx := tail_constraint t (A++[b,a,y]) (D++[4,11,4,5]) x
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)
  simp only [tailAllowed,ht,↓reduceIte] at hx
  have hy := phase0_penultimate t (A++[b,a]) (D++[4,11,4]) x y ht
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hJ)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h)
  have ha' := inverse_arithmetic_a x y a ((b+c)/10) hx hy ha (by omega) hp.1
  have hb' := inverse_arithmetic_b x y a b c hx hy ha' hb hc hp.2.1
  have hlow : (b+c)%10≤4 := hp.2.2
  rcases hb' with rfl | rfl <;> omega

#print axioms no_phase0_predecessor_41145
end V3BackwardCompatibility


