import Tail

/-! Necessary penultimate-column dynamics of the complete physical T240 checker.
This pinned checkpoint reuses the original verified Tail proof terms. No
period12 cap-word hypothesis is introduced: 12 is only the coefficient clock.
-/
namespace W20ScalarT240
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

macro "tailProof%" n:ident : term => pure (Lean.mkIdent (Lean.Name.str
  (Lean.Name.str (Lean.Name.num `_private.Tail 0) "W20ScalarT240") n.getId.toString))

abbrev tail_norm_append := tailProof% norm_append
abbrev tail_norm_length := tailProof% norm_length
abbrev tail_norm_carry_le := tailProof% norm_carry_le
abbrev tail_leftLow_le := tailProof% leftLow_le
abbrev tail_scalar_facts := tailProof% scalar_facts
abbrev tail_raw_at := tailProof% raw_at

def penultDigit (width : Nat) (src : List Nat) : Nat := src.getD (width-2) 0

/-- Actual predecessor coupling is retained in the nonmoving even case.
The existential predecessor is a real coefficient with its real low inlet,
not an independently selected high digit. -/
def PenultStep (t x y : Nat) : Prop :=
  x≤18 ∧ y≤18 ∧ ∃ a, a≤1 ∧
    (if t%2=1 then
      (x+a)/10=scalarCarry t ∧ y=(x+a)%10+(x+scalarCarry t)%10
    else if t%4=0 then
      y=(scalar t+(x+a)/10)%10+(x+scalarCarry t)%10
    else
      (scalar t+(x+a)/10)%10+(x+scalarCarry t)%10=scalar ((t+1)%240) ∧
      ∃ z b, z≤18 ∧ b≤1 ∧ a=(z+b)/10 ∧
        y=(x+a)%10+(z+(x+scalarCarry t)/10)%10)

private theorem pair_first (A : List Nat) (x y : Nat) :
    (A++[x,y]).getD A.length 0=x := by
  simp [List.getElem?_append_right]

private theorem pair_last (A : List Nat) (x y : Nat) :
    (A++[x,y]).getD (A.length+1) 0=y := by
  simp [List.getElem?_append_right,show A.length+1-A.length=1 by omega]

/-- Exact cyclic W20 predecessor data for the width2 boundary case.
This finite identity includes cut wrap and the real high-port digit. -/
theorem penult_width_two_boundary (t : Fin 240) :
    let z := (leftRow t.val).getD ((cut t.val+19)%20) 0
    let b := leftLow t.val (cut t.val+19)
    z≤18 ∧ b≤1 ∧ leftLow t.val (cut t.val)=(z+b)/10 ∧
      leftHighDigit t.val (cut t.val+19)=
        (z+leftHigh t.val (cut t.val))%10 := by
  revert t
  decide +kernel

private theorem edge_penult_pair (U V : List Nat) (t x y : Nat)
    (ht : t<240)
    (h : edgeB (U.length+2) t (U++[x,scalar t])
      (V++[y,scalar ((t+1)%240)])=true)
    (ho : t%2=1 → tailLow (U.length+2) t (U++[x,scalar t])=scalarCarry t) :
    PenultStep t x y := by
  have hs := tail_scalar_facts t
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,hd⟩,hb⟩,hbd⟩,_⟩,hhi⟩,hout⟩
  have hV : V.length=U.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hd
    omega
  have hUb : ∀ z∈U,z≤18 := by
    have hh : ∀ z∈U++[x,scalar t],z≤18 := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using hb
    intro z hz
    exact hh z (List.mem_append_left _ hz)
  have hx : x≤18 := by
    have hh : ∀ z∈U++[x,scalar t],z≤18 := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using hb
    exact hh x (by simp)
  have hy : y≤18 := by
    have hh : ∀ z∈V++[y,scalar ((t+1)%240)],z≤18 := by
      simpa only [List.all_eq_true,decide_eq_true_eq] using hbd
    exact hh y (by simp)
  let a := (norm U (leftLow t (cut t))).2
  have ha : a≤1 := tail_norm_carry_le U _ hUb (tail_leftLow_le _ _)
  have low : (norm (U++[x,scalar t]) (leftLow t (cut t))).1 =
      (norm U (leftLow t (cut t))).1 ++
        [(x+a)%10,(scalar t+(x+a)/10)%10] := by
    rw [tail_norm_append]
    rfl
  have high : ((norm (U++[x,scalar t]).reverse (scalarCarry t)).1.reverse) =
      ((norm U.reverse ((x+scalarCarry t)/10)).1.reverse) ++
        [(x+scalarCarry t)%10,(scalar t+scalarCarry t)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,norm,hs.2.2.1,List.reverse_cons,
      List.append_assoc]
  have lenL : (norm U (leftLow t (cut t))).1.length=U.length :=
    tail_norm_length U _
  have lenH : ((norm U.reverse ((x+scalarCarry t)/10)).1.reverse).length=U.length := by
    simp only [List.length_reverse,tail_norm_length]
  have lx : (norm (U++[x,scalar t]) (leftLow t (cut t))).1.getD U.length 0=(x+a)%10 := by
    rw [low,←lenL,pair_first]
  have ls : (norm (U++[x,scalar t]) (leftLow t (cut t))).1.getD (U.length+1) 0=
      (scalar t+(x+a)/10)%10 := by
    rw [low,←lenL,pair_last]
  have ux : ((norm (U++[x,scalar t]).reverse (scalarCarry t)).1.reverse).getD U.length 0=
      (x+scalarCarry t)%10 := by
    rw [high,←lenH,pair_first]
  have rawx := tail_raw_at (U.length+2) t U.length (U++[x,scalar t]) (by omega)
  have raws := tail_raw_at (U.length+2) t (U.length+1) (U++[x,scalar t]) (by omega)
  rw [lx] at rawx
  rw [ls] at raws
  have dstx : (V++[y,scalar ((t+1)%240)]).getD U.length 0=y := by
    rw [←hV,pair_first]
  have dsts : (V++[y,scalar ((t+1)%240)]).getD (U.length+1) 0=scalar ((t+1)%240) := by
    rw [←hV,pair_last]
  refine ⟨hx,hy,a,ha,?_⟩
  by_cases hp : t%2=1
  · have hg : clock t=0 := by simp [clock,hp]
    have hm : advance t≠1 := by simp [advance,show t%4≠0 by omega]
    simp only [hp,↓reduceIte]
    constructor
    · have hc := ho hp
      have htake : (U++[x,scalar t]).take (U.length+2-1)=U++[x] := by
        simp [List.take_append]
      simpa only [tailLow,htake,tail_norm_append,norm] using hc
    · simp only [hm,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      have he := congrArg (fun A : List Nat => A.getD U.length 0) hout.1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
        show U.length<U.length+2 by omega,↓reduceIte] at he
      rw [hg] at rawx
      simp only [↓reduceIte,ux] at rawx
      exact dstx.symm.trans (he.symm.trans rawx)
  · have hg : clock t=1 := by simp [clock,show t%2=0 by omega]
    have rs : (rawWindow (U.length+2) t (U++[x,scalar t])).getD (U.length+1) 0=
        (scalar t+(x+a)/10)%10+(x+scalarCarry t)%10 := by
      rw [hg] at raws
      simpa only [Nat.one_ne_zero,↓reduceIte,show U.length+1≠0 by omega,
        Nat.add_sub_cancel,ux] using raws
    simp only [hp,↓reduceIte]
    by_cases hm : t%4=0
    · have hm' : advance t=1 := by simp [advance,hm]
      simp only [hm,↓reduceIte]
      simp only [hm',↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      have he := congrArg (fun A : List Nat => A.getD U.length 0) hout.2
      simp only [List.getD_eq_getElem?_getD,List.getElem?_drop] at he
      rw [Nat.add_comm 1 U.length] at he
      exact dstx.symm.trans (he.symm.trans rs)
    · have hm' : advance t≠1 := by simp [advance,hm]
      simp only [hm,↓reduceIte]
      simp only [hm',↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      have hlast := congrArg (fun A : List Nat => A.getD (U.length+1) 0) hout.1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
        show U.length+1<U.length+2 by omega,↓reduceIte] at hlast
      refine ⟨rs.symm.trans (hlast.trans dsts),?_⟩
      have he := congrArg (fun A : List Nat => A.getD U.length 0) hout.1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
        show U.length<U.length+2 by omega,↓reduceIte] at he
      have hv : y=(rawWindow (U.length+2) t (U++[x,scalar t])).getD U.length 0 :=
        dstx.symm.trans he.symm
      obtain hUn | ⟨P,z,hP⟩ := List.eq_nil_or_concat U
      · subst U
        have boundary := penult_width_two_boundary ⟨t,ht⟩
        dsimp only at boundary
        refine ⟨(leftRow t).getD ((cut t+19)%20) 0,leftLow t (cut t+19),
          boundary.1,boundary.2.1,?_,?_⟩
        · exact boundary.2.2.1
        · have hh : (x+scalarCarry t)/10=leftHigh t (cut t) := by
            simpa only [List.nil_append,List.reverse_cons,List.reverse_nil,
              List.append_nil,List.singleton_append,List.cons_append,norm,hs.2.2.1] using hhi
          rw [hv,rawx,hg]
          simp only [Nat.one_ne_zero,↓reduceIte,List.length_nil]
          rw [boundary.2.2.2,hh]
      · rw [List.concat_eq_append] at hP
        subst U
        let b := (norm P (leftLow t (cut t))).2
        have hPbound : ∀ w∈P,w≤18 := by
          intro w hw
          exact hUb w (List.mem_append_left _ hw)
        have hb' : b≤1 := tail_norm_carry_le P _ hPbound (tail_leftLow_le _ _)
        have hz : z≤18 := hUb z (by simp)
        refine ⟨z,b,hz,hb',?_,?_⟩
        · dsimp [a,b]
          simp only [tail_norm_append,norm]
        · have uprev : ((norm ((P++[z])++[x,scalar t]).reverse (scalarCarry t)).1.reverse).getD
              ((P++[z]).length-1) 0 = (z+(x+scalarCarry t)/10)%10 := by
            rw [high]
            simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
              List.singleton_append,List.cons_append,norm,List.reverse_cons]
            simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
            simp [List.getElem?_append_right,tail_norm_length,List.length_reverse]
          rw [hv,rawx,hg]
          simp only [Nat.one_ne_zero,↓reduceIte,
            show (P++[z]).length≠0 by simp,uprev]

private theorem append_pair_of_two (L : List Nat) (h : 2≤L.length) :
    ∃ U x y, L=U++[x,y] := by
  obtain hn | ⟨A,y,ha⟩ := List.eq_nil_or_concat L
  · subst L
    simp at h
  rw [List.concat_eq_append] at ha
  subst L
  obtain hn | ⟨U,x,hu⟩ := List.eq_nil_or_concat A
  · subst A
    simp at h
  rw [List.concat_eq_append] at hu
  subst A
  exact ⟨U,x,y,by simp only [List.append_assoc,List.singleton_append]⟩

/-- Full physical edge projection once the adjacent scalar-tail facts are
available. Width2 uses the actual W20 predecessor; width1 has no penultimate
cell and is deliberately outside this statement. -/
theorem edge_penult_of_scalar_tails (width t : Nat) (src dst : List Nat)
    (hw : 2≤width) (ht : t<240) (h : edgeB width t src dst=true)
    (hs : tailDigit width src=scalar t)
    (hd : tailDigit width dst=scalar ((t+1)%240))
    (ho : t%2=1 → tailLow width t src=scalarCarry t) :
    PenultStep t (penultDigit width src) (penultDigit width dst) := by
  have he := h
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  have hlens : src.length=width := he.1.1.1.1.1.1.2
  have hlend : dst.length=width := he.1.1.1.1.1.2
  obtain ⟨U,x,s,hsrc⟩ := append_pair_of_two src (by omega)
  obtain ⟨V,y,sn,hdst⟩ := append_pair_of_two dst (by omega)
  have hwidth : width=U.length+2 := by
    rw [hsrc] at hlens
    simp only [List.length_append,List.length_cons,List.length_nil] at hlens
    omega
  have hwidthV : width=V.length+2 := by
    rw [hdst] at hlend
    simp only [List.length_append,List.length_cons,List.length_nil] at hlend
    omega
  have htail : tailDigit width src=s := by
    rw [tailDigit,hsrc,hwidth,show U.length+2-1=U.length+1 by omega]
    exact pair_last U x s
  have htailn : tailDigit width dst=sn := by
    rw [tailDigit,hdst,hwidthV,show V.length+2-1=V.length+1 by omega]
    exact pair_last V y sn
  have hscalar : s=scalar t := htail.symm.trans hs
  have hscalarn : sn=scalar ((t+1)%240) := htailn.symm.trans hd
  have hedge : edgeB (U.length+2) t (U++[x,scalar t])
      (V++[y,scalar ((t+1)%240)])=true := by
    simpa only [hwidth,hsrc,hdst,hscalar,hscalarn] using h
  have hodd : t%2=1 → tailLow (U.length+2) t (U++[x,scalar t])=scalarCarry t := by
    intro hp
    simpa only [hwidth,hsrc,hscalar] using ho hp
  have hpx : penultDigit width src=x := by
    rw [penultDigit,hsrc,hwidth,Nat.add_sub_cancel]
    exact pair_first U x s
  have hpy : penultDigit width dst=y := by
    rw [penultDigit,hdst,hwidthV,Nat.add_sub_cancel]
    exact pair_first V y sn
  rw [hpx,hpy]
  exact edge_penult_pair U V t x y ht hedge hodd

/-- Every complete accepted240-row cap cycle satisfies the coupled
penultimate transition. The239-to0 edge is one of the actual premises. -/
theorem caps_penult_step (width : Nat) (rows : List (List Nat))
    (hw : 2≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    PenultStep t (penultDigit width (rows.getD t []))
      (penultDigit width (rows.getD ((t+1)%240) [])) := by
  have he : edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
    simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (List.all_eq_true.mp h.2) t (List.mem_range.mpr ht)
  exact edge_penult_of_scalar_tails width t _ _ hw ht he
    (caps_scalar_tail width rows h t ht)
    (caps_scalar_tail width rows h ((t+1)%240) (by omega))
    (caps_odd_tail_carry width rows h t ht)

#print axioms penult_width_two_boundary
#print axioms edge_penult_of_scalar_tails
#print axioms caps_penult_step
end W20ScalarT240
