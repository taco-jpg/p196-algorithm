import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenBackwardAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveFifteenIncomingActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveFifteenBackward
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6
private abbrev actual_extend := p196TwelveFifteenExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n m l : Fin 19) (P Q R : Fin 2) : Prop where
  prior : ∃ s r : Fin 19, ∃ K A B C D : Fin 2,
    Terminal56SixSixteenTwelveFifteenIncoming.ActualProfile width rows base s r K A B C D
  width_nine : 9≤width
  nval : n.val=(rows.getD (base+53) []).getD 7 0
  mval : m.val=(rows.getD (base+54) []).getD 7 0
  lval : l.val=(rows.getD (base+55) []).getD 7 0
  Pcut : P.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8
  Qcut : Q.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 8
  Rcut : R.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8
  q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,6,3,11]
  q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,7,2]
  cut53_seven : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0
  cut55_eight : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=0
  preimages : Incoming
    ((rows.getD (base+53) []).getD 6 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7)
    ((rows.getD (base+54) []).getD 6 0)
    ((rows.getD (base+55) []).getD 6 0) n.val P.val Q.val

theorem caps_phase56_six_sixteen_twelve_fifteen_backward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=15) :
    ∃ (n m l : Fin 19) (P Q R : Fin 2), ActualProfile width rows base n m l P Q R := by
  obtain ⟨s,r,K,A,B,C,D,future⟩ :=
    Terminal56SixSixteenTwelveFifteenIncoming.caps_phase56_six_sixteen_twelve_fifteen_incoming_profile
      width rows hc base hb h56 h16 h12 h61
  obtain ⟨c57,d58,e59,f60,p⟩ := future.prior
  obtain ⟨j,x,a,b,c,A53,C54,y,t,z,history⟩ := p.prior.prior
  have source := history.prior
  obtain ⟨zh,ah,bh,kh,high⟩ := p.high
  have zCases : z=3 ∨ z=8 := by
    simpa only [source.zval,List.mem_cons,List.not_mem_nil,or_false] using p.prior.seventh55
  have table : SourcePort y A53.val t z := source_port y A53.val t z b.val
    (history.selected.elim (fun h => Or.inl h.2.2) (fun h => Or.inr h.2.2)) zCases
  have low53 : (y+x.val/10)/10=0 := by
    rcases history.selected with middle | outer
    · have values := middle.2.2
      simp only [Terminal56SixSixteenTwelveThreeSevenths.MiddleImage,
        List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at values
      rw [middle.2.1]
      omega
    · have values := outer.2.2
      simp only [Terminal56SixSixteenTwelveThreeSevenths.OuterImage,
        List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at values
      rw [outer.2.1]
      omega
  have q55seven : (rows.getD (base+55) []).take 7=[7,6,3,5,8,6,z] := by
    have hz : zh.val=z := high.zval.trans source.zval.symm
    simpa only [hz] using high.q55
  obtain ⟨n,nval,wide53⟩ := actual_extend width rows hc (base+53)
    (phase_lt base 53 hb (by decide)) 7 future.width_eight _ source.q53
  obtain ⟨m,mval,wide54⟩ := actual_extend width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 7 future.width_eight _ source.q54
  obtain ⟨l,lval,wide55⟩ := actual_extend width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 7 future.width_eight _ q55seven
  have q53 : (rows.getD (base+53) []).take 8=
      Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y,n.val] := by
    simpa only [List.append_assoc] using wide53
  have q54 : (rows.getD (base+54) []).take 8=
      Terminal56SixSixteenSixthSource.source54 j ++ [10,t,m.val] := by
    simpa only [List.append_assoc] using wide54
  have q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,6,z,l.val] := wide55
  obtain ⟨P,Pcut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 8 (by decide) future.width_eight 8 (by decide)
  obtain ⟨Q,Qcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 8 (by decide) future.width_eight 8 (by decide)
  obtain ⟨R,Rcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 8 (by decide) future.width_eight 8 (by decide)
  change (rows.getD (base+54) []).take 8=
    (step 53 ((rows.getD (base+53) []).take 8) P.val).take 8 at out53
  change (rows.getD (base+55) []).take 8=
    (step 54 ((rows.getD (base+54) []).take 8) Q.val).take 8 at out54
  change (rows.getD (base+56) []).take 8=
    (step 55 ((rows.getD (base+55) []).take 8) R.val).take 8 at out55
  rw [q53] at out53
  rw [q54] at out54
  rw [q55] at out55
  have image54 : m.val=next54 n.val P.val :=
    mval.trans ((take_value _ _ 8 7 (by decide) out53).trans
      (coordinate53 j x.val y n.val P.val low53))
  have image55 : l.val=next55 t n.val P.val Q.val := by
    have cell := lval.trans ((take_value _ _ 8 7 (by decide) out54).trans
      (coordinate54 j t m.val Q.val))
    simpa only [image54,next55,cut54] using cell
  have image56 : r.val=next56 t n.val P.val Q.val R.val := by
    have cell := future.eighth56.trans ((take_value _ _ 8 7 (by decide) out55).trans
      (coordinate55 z l.val R.val zCases))
    simpa only [image55,next56] using cell
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have index53 : 7<(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) future.width_eight
  have rec53 := highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 7 index53
  rw [←nval,←Pcut] at rec53
  have rec55 := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
    7 future.width_eight _ q55 R Rcut
  have gate53 : (n.val+P.val)/10=A53.val := rec53.symm.trans source.Acut.symm
  have cut55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=
      if z=3 then 1 else 0 := by
    rcases zCases with three | eight
    · have value := source.zval.symm.trans three
      simpa only [three] using p.prior.three_cut55 value
    · have value := source.zval.symm.trans eight
      simpa only [eight] using p.prior.eight_cut55 value
  have gate55 : (next55 t n.val P.val Q.val+R.val)/10=if z=3 then 1 else 0 := by
    rw [←image55]
    exact rec55.symm.trans cut55
  have futureValues : next56 t n.val P.val Q.val R.val=2 ∨
      next56 t n.val P.val Q.val R.val=11 := by
    rcases future.selected with two | eleven
    · exact Or.inl (image56.symm.trans two.1)
    · exact Or.inr (image56.symm.trans eleven.1)
  have selected := backward_selection y A53.val t z n P Q R table gate53 gate55 futureValues
  have rTwo : r.val=2 := image56.trans selected.1
  have lEleven : l.val=11 := image55.trans selected.2.1
  have zThree : z=3 := selected.2.2.2.1
  have q55literal : (rows.getD (base+55) []).take 8=[7,6,3,5,8,6,3,11] := by
    simpa only [zThree,lEleven] using q55
  have high55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8=0 :=
    Rcut.symm.trans selected.2.2.1
  have aZero : A53.val=0 := by
    have preimage := selected.2.2.2.2
    rcases preimage with middle | outer
    · exact middle.2.1
    · exact outer.2.1
  have zhigh : zh=(3 : Fin 19) := Fin.ext (high.zval.trans (source.zval.symm.trans zThree))
  have ahigh : ah=(1 : Fin 2) := by
    apply Fin.ext
    exact high.acut.trans (p.prior.three_cut55 (source.zval.symm.trans zThree))
  have q56seven := high.q56
  rw [zhigh,ahigh,Terminal56SixSixteenTwelveFourteenClosed.row56_three_one] at q56seven
  have sSeven : s.val=7 := future.seventh56.trans (take_value _ _ 7 6 (by decide) q56seven)
  have q56literal : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,7,2] := by
    simpa only [sSeven,rTwo] using future.q56
  have inlet : leftLow (base+55) (cut (base+55))=leftLow 55 (cut 55) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have low55 : lowCarryAt (rows.getD (base+55) [])
      (leftLow (base+55) (cut (base+55))) 8=1 := by
    simpa only [lowCarryAt,q55literal,inlet] using low55_literal
  have widthNine : 9≤width := by
    by_cases wide : 9≤width
    · exact wide
    · have narrow : width=8 := by have lower := future.width_eight; omega
      have edge := actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide))
      rcases edge_ports width (base+55) _ _ edge with
        ⟨_,_,_,_,_,_,lowExit,_,highExit⟩
      rw [narrow] at lowExit highExit
      omega
  have preimages : Incoming
      ((rows.getD (base+53) []).getD 6 0)
      (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7)
      ((rows.getD (base+54) []).getD 6 0)
      ((rows.getD (base+55) []).getD 6 0) n.val P.val Q.val := by
    simpa only [source.yval,source.Acut,source.tval,source.zval] using selected.2.2.2.2
  exact ⟨n,m,l,P,Q,R,{
    prior := ⟨s,r,K,A,B,C,D,future⟩
    width_nine := widthNine
    nval := nval
    mval := mval
    lval := lval
    Pcut := Pcut
    Qcut := Qcut
    Rcut := Rcut
    q55 := q55literal
    q56 := q56literal
    cut53_seven := source.Acut.symm.trans aZero
    cut55_eight := high55
    preimages := preimages }⟩

theorem caps_phase56_six_sixteen_twelve_fifteen_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=15) : 9≤width := by
  obtain ⟨n,m,l,P,Q,R,p⟩ := caps_phase56_six_sixteen_twelve_fifteen_backward_profile
    width rows hc base hb h56 h16 h12 h61
  exact p.width_nine

#print axioms caps_phase56_six_sixteen_twelve_fifteen_backward_profile
#print axioms caps_phase56_six_sixteen_twelve_fifteen_width_nine
end W20ScalarT240.Terminal56SixSixteenTwelveFifteenBackward
