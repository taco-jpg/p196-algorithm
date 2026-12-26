import P196.Boundaries.Scalar240.ThirdColumn.ThirdRelation

/-! Exact next-inner-column projection of the original physical T240 checker.
Research draft: compilation/replay must succeed before this is called verified.
No cap period12, arbitrary inward carry, or scalar peeling is assumed. -/
namespace W20ScalarT240
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option Elab.async false

def thirdDigit (width : Nat) (src : List Nat) : Nat := src.getD (width-3) 0

private theorem triple_first (A : List Nat) (z x s : Nat) :
    (A++[z,x,s]).getD A.length 0=z := by
  simp [List.getElem?_append_right]

private theorem triple_second (A : List Nat) (z x s : Nat) :
    (A++[z,x,s]).getD (A.length+1) 0=x := by
  simp [List.getElem?_append_right,show A.length+1-A.length=1 by omega]

private theorem triple_last (A : List Nat) (z x s : Nat) :
    (A++[z,x,s]).getD (A.length+2) 0=s := by
  simp [List.getElem?_append_right,show A.length+2-A.length=2 by omega]

private theorem edge_third_triplet (U V : List Nat) (t z x zz xx : Nat)
    (ht : t<240)
    (h : edgeB (U.length+3) t (U++[z,x,scalar t])
      (V++[zz,xx,scalar ((t+1)%240)])=true)
    (ho : t%2=1 → tailLow (U.length+3) t (U++[z,x,scalar t])=scalarCarry t) :
    ThirdStep t z x zz xx := by
  have hs := tail_scalar_facts t
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,hd⟩,hb⟩,hbd⟩,_⟩,hhi⟩,hout⟩
  have hV : V.length=U.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hd
    omega
  have hsource : ∀ v∈U++[z,x,scalar t],v≤18 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hb
  have htarget : ∀ v∈V++[zz,xx,scalar ((t+1)%240)],v≤18 := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hbd
  have hUb : ∀ v∈U,v≤18 := fun v hv =>
    hsource v (List.mem_append_left _ hv)
  have hz : z≤18 := hsource z (by simp)
  have hx : x≤18 := hsource x (by simp)
  have hzz : zz≤18 := htarget zz (by simp)
  have hxx : xx≤18 := htarget xx (by simp)
  let b := (norm U (leftLow t (cut t))).2
  have hb' : b≤1 := tail_norm_carry_le U _ hUb (tail_leftLow_le _ _)
  have low : (norm (U++[z,x,scalar t]) (leftLow t (cut t))).1 =
      (norm U (leftLow t (cut t))).1 ++
        [(z+b)%10,(x+(z+b)/10)%10,(scalar t+(x+(z+b)/10)/10)%10] := by
    rw [tail_norm_append]
    rfl
  have high : ((norm (U++[z,x,scalar t]).reverse (scalarCarry t)).1.reverse) =
      ((norm U.reverse ((z+(x+scalarCarry t)/10)/10)).1.reverse) ++
        [(z+(x+scalarCarry t)/10)%10,(x+scalarCarry t)%10,
          (scalar t+scalarCarry t)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.singleton_append,List.cons_append,norm,hs.2.2.1,List.reverse_cons,
      List.append_assoc]
  have lenL : (norm U (leftLow t (cut t))).1.length=U.length :=
    tail_norm_length U _
  have lenH : ((norm U.reverse ((z+(x+scalarCarry t)/10)/10)).1.reverse).length=
      U.length := by
    simp only [List.length_reverse,tail_norm_length]
  have lz : (norm (U++[z,x,scalar t]) (leftLow t (cut t))).1.getD U.length 0=
      (z+b)%10 := by
    rw [low,←lenL,triple_first]
  have lx : (norm (U++[z,x,scalar t]) (leftLow t (cut t))).1.getD (U.length+1) 0=
      (x+(z+b)/10)%10 := by
    rw [low,←lenL,triple_second]
  have ls : (norm (U++[z,x,scalar t]) (leftLow t (cut t))).1.getD (U.length+2) 0=
      (scalar t+(x+(z+b)/10)/10)%10 := by
    rw [low,←lenL,triple_last]
  have uz : ((norm (U++[z,x,scalar t]).reverse (scalarCarry t)).1.reverse).getD
      U.length 0=(z+(x+scalarCarry t)/10)%10 := by
    rw [high,←lenH,triple_first]
  have ux : ((norm (U++[z,x,scalar t]).reverse (scalarCarry t)).1.reverse).getD
      (U.length+1) 0=(x+scalarCarry t)%10 := by
    rw [high,←lenH,triple_second]
  have rawz := tail_raw_at (U.length+3) t U.length (U++[z,x,scalar t]) (by omega)
  have rawx := tail_raw_at (U.length+3) t (U.length+1) (U++[z,x,scalar t]) (by omega)
  have raws := tail_raw_at (U.length+3) t (U.length+2) (U++[z,x,scalar t]) (by omega)
  rw [lz] at rawz
  rw [lx] at rawx
  rw [ls] at raws
  have dstz : (V++[zz,xx,scalar ((t+1)%240)]).getD U.length 0=zz := by
    rw [←hV,triple_first]
  have dstx : (V++[zz,xx,scalar ((t+1)%240)]).getD (U.length+1) 0=xx := by
    rw [←hV,triple_second]
  have dsts : (V++[zz,xx,scalar ((t+1)%240)]).getD (U.length+2) 0=
      scalar ((t+1)%240) := by
    rw [←hV,triple_last]
  refine ⟨hz,hx,hzz,hxx,b,hb',?_⟩
  dsimp only
  by_cases hp : t%2=1
  · have hg : clock t=0 := by simp [clock,hp]
    have hm : advance t≠1 := by simp [advance,show t%4≠0 by omega]
    simp only [hp,↓reduceIte]
    refine ⟨?_,?_,?_⟩
    · have hc := ho hp
      have htake : (U++[z,x,scalar t]).take (U.length+3-1)=U++[z,x] := by
        simp [List.take_append]
      simpa only [tailLow,htake,tail_norm_append,norm] using hc
    · simp only [hm,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      have he := congrArg (fun A : List Nat => A.getD (U.length+1) 0) hout.1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
        show U.length+1<U.length+3 by omega,↓reduceIte] at he
      rw [hg] at rawx
      simp only [↓reduceIte,ux] at rawx
      exact dstx.symm.trans (he.symm.trans rawx)
    · simp only [hm,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      have he := congrArg (fun A : List Nat => A.getD U.length 0) hout.1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
        show U.length<U.length+3 by omega,↓reduceIte] at he
      rw [hg] at rawz
      simp only [↓reduceIte,uz] at rawz
      exact dstz.symm.trans (he.symm.trans rawz)
  · have hg : clock t=1 := by simp [clock,show t%2=0 by omega]
    have rx : (rawWindow (U.length+3) t (U++[z,x,scalar t])).getD (U.length+1) 0=
        (x+(z+b)/10)%10+(z+(x+scalarCarry t)/10)%10 := by
      rw [hg] at rawx
      simpa only [Nat.one_ne_zero,↓reduceIte,show U.length+1≠0 by omega,
        Nat.add_sub_cancel,uz] using rawx
    have rs : (rawWindow (U.length+3) t (U++[z,x,scalar t])).getD (U.length+2) 0=
        (scalar t+(x+(z+b)/10)/10)%10+(x+scalarCarry t)%10 := by
      rw [hg] at raws
      simpa only [Nat.one_ne_zero,↓reduceIte,show U.length+2≠0 by omega,
        show U.length+2-1=U.length+1 by omega,ux] using raws
    simp only [hp,↓reduceIte]
    by_cases hm : t%4=0
    · have hm' : advance t=1 := by simp [advance,hm]
      simp only [hm,↓reduceIte]
      simp only [hm',↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      constructor
      · have he := congrArg (fun A : List Nat => A.getD (U.length+1) 0) hout.2
        simp only [List.getD_eq_getElem?_getD,List.getElem?_drop] at he
        rw [show 1+(U.length+1)=U.length+2 by omega] at he
        exact dstx.symm.trans (he.symm.trans rs)
      · have he := congrArg (fun A : List Nat => A.getD U.length 0) hout.2
        simp only [List.getD_eq_getElem?_getD,List.getElem?_drop] at he
        rw [Nat.add_comm 1 U.length] at he
        exact dstz.symm.trans (he.symm.trans rx)
    · have hm' : advance t≠1 := by simp [advance,hm]
      simp only [hm,↓reduceIte]
      simp only [hm',↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
      have hlast := congrArg (fun A : List Nat => A.getD (U.length+2) 0) hout.1
      simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
        show U.length+2<U.length+3 by omega,↓reduceIte] at hlast
      refine ⟨rs.symm.trans (hlast.trans dsts),?_,?_⟩
      · have he := congrArg (fun A : List Nat => A.getD (U.length+1) 0) hout.1
        simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
          show U.length+1<U.length+3 by omega,↓reduceIte] at he
        exact dstx.symm.trans (he.symm.trans rx)
      · have he := congrArg (fun A : List Nat => A.getD U.length 0) hout.1
        simp only [List.getD_eq_getElem?_getD,List.getElem?_take,
          show U.length<U.length+3 by omega,↓reduceIte] at he
        have hv : zz=(rawWindow (U.length+3) t (U++[z,x,scalar t])).getD U.length 0 :=
          dstz.symm.trans he.symm
        obtain hUn | ⟨P,v,hP⟩ := List.eq_nil_or_concat U
        · subst U
          have boundary := penult_width_two_boundary ⟨t,ht⟩
          dsimp only at boundary
          refine ⟨(leftRow t).getD ((cut t+19)%20) 0,leftLow t (cut t+19),
            boundary.1,boundary.2.1,?_,?_⟩
          · exact boundary.2.2.1
          · have hh : (z+(x+scalarCarry t)/10)/10=leftHigh t (cut t) := by
              simpa only [List.nil_append,List.reverse_cons,List.reverse_nil,
                List.append_nil,List.singleton_append,List.cons_append,norm,hs.2.2.1] using hhi
            rw [hv,rawz,hg]
            simp only [Nat.one_ne_zero,↓reduceIte,List.length_nil]
            rw [boundary.2.2.2,hh]
        · rw [List.concat_eq_append] at hP
          subst U
          let d := (norm P (leftLow t (cut t))).2
          have hPb : ∀ w∈P,w≤18 := by
            intro w hw
            exact hUb w (List.mem_append_left _ hw)
          have hd' : d≤1 := tail_norm_carry_le P _ hPb (tail_leftLow_le _ _)
          have hvb : v≤18 := hUb v (by simp)
          refine ⟨v,d,hvb,hd',?_,?_⟩
          · dsimp [b,d]
            simp only [tail_norm_append,norm]
          · have uprev : ((norm ((P++[v])++[z,x,scalar t]).reverse
                  (scalarCarry t)).1.reverse).getD ((P++[v]).length-1) 0 =
                (v+(z+(x+scalarCarry t)/10)/10)%10 := by
              rw [high]
              simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
                List.singleton_append,List.cons_append,norm,List.reverse_cons]
              simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
              simp [List.getElem?_append_right,tail_norm_length,List.length_reverse]
            rw [hv,rawz,hg]
            simp only [Nat.one_ne_zero,↓reduceIte,
              show (P++[v]).length≠0 by simp,uprev]

private theorem append_triple_of_three (L : List Nat) (h : 3≤L.length) :
    ∃ U z x s, L=U++[z,x,s] := by
  obtain hn | ⟨A,s,ha⟩ := List.eq_nil_or_concat L
  · subst L
    simp at h
  rw [List.concat_eq_append] at ha
  subst L
  obtain hn | ⟨B,x,hb⟩ := List.eq_nil_or_concat A
  · subst A
    simp at h
  rw [List.concat_eq_append] at hb
  subst A
  obtain hn | ⟨U,z,hu⟩ := List.eq_nil_or_concat B
  · subst B
    simp at h
  rw [List.concat_eq_append] at hu
  subst B
  exact ⟨U,z,x,s,by simp [List.append_assoc]⟩

/-- Complete physical edge projection, including the width3 W20 boundary. -/
theorem edge_third_of_scalar_tails (width t : Nat) (src dst : List Nat)
    (hw : 3≤width) (ht : t<240) (h : edgeB width t src dst=true)
    (hs : tailDigit width src=scalar t)
    (hd : tailDigit width dst=scalar ((t+1)%240))
    (ho : t%2=1 → tailLow width t src=scalarCarry t) :
    ThirdStep t (thirdDigit width src) (penultDigit width src)
      (thirdDigit width dst) (penultDigit width dst) := by
  have he := h
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  have hlens : src.length=width := he.1.1.1.1.1.1.2
  have hlend : dst.length=width := he.1.1.1.1.1.2
  obtain ⟨U,z,x,s,hsrc⟩ := append_triple_of_three src (by omega)
  obtain ⟨V,zz,xx,sn,hdst⟩ := append_triple_of_three dst (by omega)
  have hwidth : width=U.length+3 := by
    rw [hsrc] at hlens
    simp only [List.length_append,List.length_cons,List.length_nil] at hlens
    omega
  have hwidthV : width=V.length+3 := by
    rw [hdst] at hlend
    simp only [List.length_append,List.length_cons,List.length_nil] at hlend
    omega
  have htail : tailDigit width src=s := by
    rw [tailDigit,hsrc,hwidth,show U.length+3-1=U.length+2 by omega]
    exact triple_last U z x s
  have htailn : tailDigit width dst=sn := by
    rw [tailDigit,hdst,hwidthV,show V.length+3-1=V.length+2 by omega]
    exact triple_last V zz xx sn
  have hscalar : s=scalar t := htail.symm.trans hs
  have hscalarn : sn=scalar ((t+1)%240) := htailn.symm.trans hd
  have hedge : edgeB (U.length+3) t (U++[z,x,scalar t])
      (V++[zz,xx,scalar ((t+1)%240)])=true := by
    simpa only [hwidth,hsrc,hdst,hscalar,hscalarn] using h
  have hodd : t%2=1 → tailLow (U.length+3) t (U++[z,x,scalar t])=scalarCarry t := by
    intro hp
    simpa only [hwidth,hsrc,hscalar] using ho hp
  have hzv : thirdDigit width src=z := by
    rw [thirdDigit,hsrc,hwidth,Nat.add_sub_cancel]
    exact triple_first U z x s
  have hxv : penultDigit width src=x := by
    rw [penultDigit,hsrc,hwidth,show U.length+3-2=U.length+1 by omega]
    exact triple_second U z x s
  have hzzv : thirdDigit width dst=zz := by
    rw [thirdDigit,hdst,hwidthV,Nat.add_sub_cancel]
    exact triple_first V zz xx sn
  have hxxv : penultDigit width dst=xx := by
    rw [penultDigit,hdst,hwidthV,show V.length+3-2=V.length+1 by omega]
    exact triple_second V zz xx sn
  rw [hzv,hxv,hzzv,hxxv]
  exact edge_third_triplet U V t z x zz xx ht hedge hodd

/-- No cap rows are identified. In particular t=239 uses the actual row0. -/
theorem caps_third_step (width : Nat) (rows : List (List Nat))
    (hw : 3≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    ThirdStep t (thirdDigit width (rows.getD t []))
      (penultDigit width (rows.getD t []))
      (thirdDigit width (rows.getD ((t+1)%240) []))
      (penultDigit width (rows.getD ((t+1)%240) [])) := by
  have he : edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
    simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at h
    exact (List.all_eq_true.mp h.2) t (List.mem_range.mpr ht)
  exact edge_third_of_scalar_tails width t _ _ hw ht he
    (caps_scalar_tail width rows h t ht)
    (caps_scalar_tail width rows h ((t+1)%240) (by omega))
    (caps_odd_tail_carry width rows h t ht)

#print axioms edge_third_of_scalar_tails
#print axioms caps_third_step
end W20ScalarT240
