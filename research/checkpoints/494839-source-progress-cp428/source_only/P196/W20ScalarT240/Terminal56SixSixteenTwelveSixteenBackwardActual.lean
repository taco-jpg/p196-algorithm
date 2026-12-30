import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackwardAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSixteenIncomingActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackward
open ColumnNormalization Terminal76Boundary Terminal56SixSixteenTwelveFifteenBackward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev actual_cut := p196TwelveHelper6
private abbrev actual_extend := p196TwelveSixteenExtend

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n m l s r : Fin 19) (P Q R K : Fin 2) : Prop where
  prior : ∃ y r58 u v : Fin 19, ∃ A B C D : Fin 2,
    Terminal56SixSixteenTwelveSixteenIncoming.ActualProfile
      width rows base y r58 u v A B C D
  origins : Terminal56SixSixteenTwelveSevenClosed.ActualProfile width rows base
  backward_data : ∃ j : Fin 3, ∃ y t z : Nat, ∃ a : Fin 2,
    SourcePort y a.val t z ∧
    z=(rows.getD (base+55) []).getD 6 0 ∧
    (rows.getD (base+54) []).take 8=
      Terminal56SixSixteenSixthSource.source54 j ++ [10,t,m.val] ∧
    (n.val+P.val)/10=a.val ∧
    m.val=next54 n.val P.val ∧
    l.val=next55 t n.val P.val Q.val ∧
    r.val=next56 t n.val P.val Q.val R.val ∧
    (next55 t n.val P.val Q.val+R.val)/10=(if z=3 then 1 else 0)
  width_nine : 9≤width
  nval : n.val=(rows.getD (base+53) []).getD 7 0
  mval : m.val=(rows.getD (base+54) []).getD 7 0
  lval : l.val=(rows.getD (base+55) []).getD 7 0
  sval : s.val=(rows.getD (base+56) []).getD 6 0
  rval : r.val=(rows.getD (base+56) []).getD 7 0
  Pcut : P.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 8
  Qcut : Q.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 8
  Rcut : R.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8
  Kcut : K.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 8
  q55 : (rows.getD (base+55) []).take 8=
    [7,6,3,5,8,6,(rows.getD (base+55) []).getD 6 0,l.val]
  q56 : (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,s.val,r.val]
  source56 : s.val=7 ∨ s.val=16
  cut56_seven : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
    (r.val+K.val)/10
  selected : Selected ((rows.getD (base+55) []).getD 6 0) l.val R.val r.val
  source57 :
    (r.val=4 ∧ (rows.getD (base+57) []).getD 6 0=11 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0) ∨
    (r.val=13 ∧ (rows.getD (base+57) []).getD 6 0=11 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0) ∨
    (r.val=17 ∧ (rows.getD (base+57) []).getD 6 0=15 ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=1)
  low55_separated :
    lowCarryAt (rows.getD (base+55) []) (leftLow (base+55) (cut (base+55))) 8 ≠
      highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8

theorem caps_phase56_six_sixteen_twelve_sixteen_backward_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    ∃ n m l s r : Fin 19, ∃ P Q R K : Fin 2,
      ActualProfile width rows base n m l s r P Q R K := by
  obtain ⟨y57,r58,u59,v60,A57,B58,C59,D60,future⟩ :=
    Terminal56SixSixteenTwelveSixteenIncoming.caps_phase56_six_sixteen_twelve_sixteen_incoming_profile
      width rows hc base hb h56 h16 h12 h61
  obtain ⟨c57,d58,e59,f60,p⟩ := future.prior
  obtain ⟨j,x,a,b,c,A53,C54,y,t,z,history⟩ := p.prior.prior
  have source := history.prior
  have hw8 : 8≤width := source.original.width_eight
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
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
  have q56cases :
      (rows.getD (base+56) []).take 7=[14,12,6,10,16,12,7] ∨
      (rows.getD (base+56) []).take 7=[14,12,6,10,16,12,16] := by
    rcases zCases with three | eight
    · have hz : zh=(3 : Fin 19) :=
        Fin.ext (high.zval.trans (source.zval.symm.trans three))
      have ha : ah=(1 : Fin 2) :=
        Fin.ext (high.acut.trans (p.prior.three_cut55 (source.zval.symm.trans three)))
      have image := high.q56
      rw [hz,ha,Terminal56SixSixteenTwelveFourteenClosed.row56_three_one] at image
      exact Or.inl image
    · have hz : zh=(8 : Fin 19) :=
        Fin.ext (high.zval.trans (source.zval.symm.trans eight))
      have ha : ah=(0 : Fin 2) :=
        Fin.ext (high.acut.trans (p.prior.eight_cut55 (source.zval.symm.trans eight)))
      have image := high.q56
      rw [hz,ha,Terminal56SixSixteenTwelveFourteenClosed.row56_eight_zero] at image
      exact Or.inr image
  have q56six : (rows.getD (base+56) []).take 6=[14,12,6,10,16,12] := by
    rcases q56cases with seven | sixteen
    · have cropped := congrArg (List.take 6) seven
      simpa only [List.take_take] using cropped
    · have cropped := congrArg (List.take 6) sixteen
      simpa only [List.take_take] using cropped
  obtain ⟨s,sval,q56seven⟩ := actual_extend width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 6 hw7 _ q56six
  change (rows.getD (base+56) []).take 7=[14,12,6,10,16,12,s.val] at q56seven
  have source56 : s.val=7 ∨ s.val=16 := by
    rcases q56cases with seven | sixteen
    · have observed := take_value (rows.getD (base+56) [])
        [14,12,6,10,16,12,7] 7 6 (by decide) seven
      exact Or.inl (sval.trans observed)
    · have observed := take_value (rows.getD (base+56) [])
        [14,12,6,10,16,12,16] 7 6 (by decide) sixteen
      exact Or.inr (sval.trans observed)
  obtain ⟨r,rval,q56⟩ := actual_extend width rows hc (base+56)
    (phase_lt base 56 hb (by decide)) 7 hw8 _ q56seven
  change (rows.getD (base+56) []).take 8=[14,12,6,10,16,12,s.val,r.val] at q56
  obtain ⟨K,Kcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 8 (by decide) hw8 7 (by decide)
  change (rows.getD (base+57) []).take 7=
    (step 56 ((rows.getD (base+56) []).take 8) K.val).take 7 at out56
  rw [q56] at out56
  have observed57 := take_value _ _ 7 6 (by decide) out56
  have image57 : y57.val=(r.val+(s.val+1)/10)%10+
      (s.val+(r.val+K.val)/10)%10 :=
    future.yval.trans (observed57.trans
      (Terminal56SixSixteenTwelveFourteenClosed.coordinate56 s.val r.val K.val))
  have sevenths57 : y57.val=11 ∨ y57.val=15 :=
    future.branches.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have bridge56 := source56_ports s.val r.val K.val y57.val
    (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ K.isLt)
    source56 sevenths57 image57
  have candidates56 : r.val=4 ∨ r.val=13 ∨ r.val=8 ∨ r.val=17 := by
    rcases bridge56 with low | high
    · rcases low.1 with four | thirteen
      · exact Or.inl four
      · exact Or.inr (Or.inl thirteen)
    · rcases high.1 with eight | seventeen
      · exact Or.inr (Or.inr (Or.inl eight))
      · exact Or.inr (Or.inr (Or.inr seventeen))
  obtain ⟨n,nval,wide53⟩ := actual_extend width rows hc (base+53)
    (phase_lt base 53 hb (by decide)) 7 hw8 _ source.q53
  obtain ⟨m,mval,wide54⟩ := actual_extend width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) 7 hw8 _ source.q54
  obtain ⟨l,lval,wide55⟩ := actual_extend width rows hc (base+55)
    (phase_lt base 55 hb (by decide)) 7 hw8 _ q55seven
  have q53 : (rows.getD (base+53) []).take 8=
      Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y,n.val] := by
    simpa only [List.append_assoc] using wide53
  have q54 : (rows.getD (base+54) []).take 8=
      Terminal56SixSixteenSixthSource.source54 j ++ [10,t,m.val] := by
    simpa only [List.append_assoc] using wide54
  have q55 : (rows.getD (base+55) []).take 8=[7,6,3,5,8,6,z,l.val] := wide55
  obtain ⟨P,Pcut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨Q,Qcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 8 (by decide) hw8 8 (by decide)
  obtain ⟨R,Rcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 8 (by decide) hw8 8 (by decide)
  change (rows.getD (base+54) []).take 8=
    (step 53 ((rows.getD (base+53) []).take 8) P.val).take 8 at out53
  change (rows.getD (base+55) []).take 8=
    (step 54 ((rows.getD (base+54) []).take 8) Q.val).take 8 at out54
  change (rows.getD (base+56) []).take 8=
    (step 55 ((rows.getD (base+55) []).take 8) R.val).take 8 at out55
  rw [q53] at out53
  rw [q54] at out54
  rw [q55] at out55
  have observed54 := take_value _ _ 8 7 (by decide) out53
  have image54 : m.val=next54 n.val P.val :=
    mval.trans (observed54.trans (coordinate53 j x.val y n.val P.val low53))
  have observed55 := take_value _ _ 8 7 (by decide) out54
  have image55 : l.val=next55 t n.val P.val Q.val := by
    have cell := lval.trans (observed55.trans (coordinate54 j t m.val Q.val))
    simpa only [image54,next55,cut54] using cell
  have observed56 := take_value _ _ 8 7 (by decide) out55
  have image56 : r.val=next56 t n.val P.val Q.val R.val := by
    have cell := rval.trans (observed56.trans (coordinate55 z l.val R.val zCases))
    simpa only [image55,next56] using cell
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide)))
  have index53 : 7<(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  have rec53 := highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 7 index53
  rw [←nval,←Pcut] at rec53
  have gate53 : (n.val+P.val)/10=A53.val := rec53.symm.trans source.Acut.symm
  have rec55 := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
    7 hw8 _ q55 R Rcut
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
  have futureValues : next56 t n.val P.val Q.val R.val=4 ∨
      next56 t n.val P.val Q.val R.val=13 ∨
      next56 t n.val P.val Q.val R.val=8 ∨
      next56 t n.val P.val Q.val R.val=17 := by
    simpa only [image56] using candidates56
  have rawSelected := backward_selection y A53.val t z n P Q R
    table gate53 gate55 futureValues
  have selected : Selected z l.val R.val r.val := by
    simpa only [←image55,←image56] using rawSelected
  have selectedActual : Selected ((rows.getD (base+55) []).getD 6 0)
      l.val R.val r.val := by
    simpa only [source.zval] using selected
  have rec56 := actual_cut width rows hc (base+56) (phase_lt base 56 hb (by decide))
    7 hw8 _ q56 K Kcut
  have cut56seven : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      (r.val+K.val)/10 := rec56
  have correlated :
      (r.val=4 ∧ y57.val=11 ∧ A57.val=0) ∨
      (r.val=13 ∧ y57.val=11 ∧ A57.val=0) ∨
      (r.val=17 ∧ y57.val=15 ∧ A57.val=1) := by
    have branches := future.branches
    rcases selected with first | second | third
    all_goals
      rcases bridge56 with low | high <;>
        rcases branches with low57 | high57 <;> omega
  have source57 :
      (r.val=4 ∧ (rows.getD (base+57) []).getD 6 0=11 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0) ∨
      (r.val=13 ∧ (rows.getD (base+57) []).getD 6 0=11 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0) ∨
      (r.val=17 ∧ (rows.getD (base+57) []).getD 6 0=15 ∧
        highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=1) := by
    simpa only [future.yval,future.Acut] using correlated
  have inlet : leftLow (base+55) (cut (base+55))=leftLow 55 (cut 55) := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have separatedModel := low55_separated z l.val R.val r.val selected
  have separated :
      lowCarryAt (rows.getD (base+55) []) (leftLow (base+55) (cut (base+55))) 8 ≠
        highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8 := by
    simpa only [lowCarryAt,q55,inlet,←Rcut] using separatedModel
  have widthNine : 9≤width := by
    by_cases wide : 9≤width
    · exact wide
    · have narrow : width=8 := by omega
      have edge := actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide))
      rcases edge_ports width (base+55) _ _ edge with
        ⟨_,_,_,_,_,_,lowExit,_,highExit⟩
      rw [narrow] at lowExit highExit
      exact False.elim (separated (lowExit.trans highExit.symm))
  have q55Observed : (rows.getD (base+55) []).take 8=
      [7,6,3,5,8,6,(rows.getD (base+55) []).getD 6 0,l.val] := by
    simpa only [source.zval] using q55
  exact ⟨n,m,l,s,r,P,Q,R,K,{
    prior := ⟨y57,r58,u59,v60,A57,B58,C59,D60,future⟩
    origins := p.prior
    backward_data := ⟨j,y,t,z,A53,table,source.zval,q54,gate53,image54,image55,image56,gate55⟩
    width_nine := widthNine
    nval := nval
    mval := mval
    lval := lval
    sval := sval
    rval := rval
    Pcut := Pcut
    Qcut := Qcut
    Rcut := Rcut
    Kcut := Kcut
    q55 := q55Observed
    q56 := q56
    source56 := source56
    cut56_seven := cut56seven
    selected := selectedActual
    source57 := source57
    low55_separated := separated }⟩

theorem caps_phase56_six_sixteen_twelve_sixteen_backward_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) :
    Selected ((rows.getD (base+55) []).getD 6 0)
      ((rows.getD (base+55) []).getD 7 0)
      (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 8)
      ((rows.getD (base+56) []).getD 7 0) := by
  obtain ⟨n,m,l,s,r,P,Q,R,K,p⟩ :=
    caps_phase56_six_sixteen_twelve_sixteen_backward_profile
      width rows hc base hb h56 h16 h12 h61
  simpa only [p.lval,p.Rcut,p.rval] using p.selected

theorem caps_phase56_six_sixteen_twelve_sixteen_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (h61 : (rows.getD (base+61) []).getD 4 0=16) : 9≤width := by
  obtain ⟨n,m,l,s,r,P,Q,R,K,p⟩ :=
    caps_phase56_six_sixteen_twelve_sixteen_backward_profile
      width rows hc base hb h56 h16 h12 h61
  exact p.width_nine

#print axioms caps_phase56_six_sixteen_twelve_sixteen_backward_profile
#print axioms caps_phase56_six_sixteen_twelve_sixteen_backward_ports
#print axioms caps_phase56_six_sixteen_twelve_sixteen_width_nine
end W20ScalarT240.Terminal56SixSixteenTwelveSixteenBackward
