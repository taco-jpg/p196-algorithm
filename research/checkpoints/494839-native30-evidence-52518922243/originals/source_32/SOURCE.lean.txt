import P196.W20ScalarT240.Terminal56SixSixteenTwelveSourceAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveWidthEightActual
import P196.W20ScalarT240.Terminal52ZeroTenHighExcluded
import P196.W20ScalarT240.Terminal53FiveSixSevenIncomingActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSource
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal53IncomingBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev phase_facts := p196TwelveHelper2
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev take_succ_getD := p196TwelveHelper5
private abbrev getD_bound := p196TwelveHelper7
private abbrev moving_cell := p196ZeroTenHelper4

private theorem small_low (z c : Nat) (hz : z=0 ∨ z=5) (hc : c≤1) :
    (z+c)/10=0 := by rcases hz with rfl | rfl <;> omega

private theorem coordinate_ten (x z : Nat)
    (h : (x=10 ∧ z=0) ∨ (x=15 ∧ z=5)) (hx : x=10) : z=0 := by omega

private theorem coordinate_fifteen (x z : Nat)
    (h : (x=10 ∧ z=0) ∨ (x=15 ∧ z=5)) (hx : x=15) : z=5 := by omega

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (s t u v w z r y : Fin 19) (f D A : Fin 2) : Prop where
  prior : ExtendedProfile rows base s t u v w z f
  width_eight : 8≤width
  entry : (rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
    (rows.getD (base+53) []).take 5=[12,14,10,11,6]
  xval : x.val=(rows.getD (base+53) []).getD 5 0
  rval : r.val=(rows.getD (base+52) []).getD 7 0
  yval : y.val=(rows.getD (base+53) []).getD 6 0
  Dcut : D.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 8
  Acut : A.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7
  source_cut : (x.val=10 ∧
      highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) ∨
    (x.val=15 ∧ highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0)
  fifth52 : v.val=12 ∨ v.val=16
  sixth52 : w.val=9
  cut52_six : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0
  seventh52 : (x.val=10 ∧ z.val=0) ∨ (x.val=15 ∧ z.val=5)
  f_link : f.val=(r.val+D.val)/10
  q52 : (rows.getD (base+52) []).take 8=
    [13,s.val,t.val,u.val,v.val,w.val,z.val,r.val]
  q53 : (rows.getD (base+53) []).take 7=
    row53wide s.val t.val u.val v.val w.val z.val f.val ++ [y.val]
  image52 : (rows.getD (base+53) []).take 7=
    (step 52 [13,s.val,t.val,u.val,v.val,w.val,z.val,r.val] D.val).take 7
  cell_image : y.val=r.val%10+(z.val+(r.val+D.val)/10)%10
  selected :
    (x.val=10 ∧ z.val=0 ∧ 9≤y.val ∧ y.val≤10 ∧ (y.val=10 → A.val=0)) ∨
    (x.val=15 ∧ z.val=5 ∧ 5≤y.val ∧ y.val≤9 ∧ (y.val=9 → A.val=0))

private theorem attach_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw8 : 8≤width)
    (x : Fin 19) (xval : x.val=(rows.getD (base+53) []).getD 5 0)
    (entry : (rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
      (rows.getD (base+53) []).take 5=[12,14,10,11,6])
    (port : (x.val=10 ∧
        highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) ∨
      (x.val=15 ∧ highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0)) :
    ∃ (s t u v w z r y : Fin 19) (f D A : Fin 2),
      IncomingProfile width rows base x s t u v w z r y f D A := by
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) hw8
  obtain ⟨s,t,u,v,w,z,f,p⟩ :=
    caps_phase52_incoming53_extended_profile width rows hc base hb hw7
  have small : (rows.getD (base+53) []).take 5=
      (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5 := by
    simpa only [List.take_take] using congrArg (List.take 5) p.q53
  have entryWide : (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=
      [12,10,5,6,2] ∨
      (row53wide s.val t.val u.val v.val w.val z.val f.val).take 5=[12,14,10,11,6] :=
    entry.elim (fun h => Or.inl (small.symm.trans h)) (fun h => Or.inr (small.symm.trans h))
  have valuesX : x.val=10 ∨ x.val=15 :=
    port.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have valueWide : (row53wide s.val t.val u.val v.val w.val z.val f.val).getD 5 0=x.val :=
    (take_value _ _ 6 5 (by decide) p.q53).symm.trans xval.symm
  have coordinates := incoming_sixth_coordinates
    s.val t.val u.val v.val w.val z.val f.val x.val p.source
    (Nat.le_of_lt_succ u.isLt) (Nat.le_of_lt_succ v.isLt)
    (Nat.le_of_lt_succ w.isLt) (Nat.le_of_lt_succ z.isLt)
    (Nat.le_of_lt_succ f.isLt) entryWide valuesX valueWide
  have he52 := actual_edge width rows hc (base+52) (phase_lt base 52 hb (by decide))
  have ports52 := edge_ports width (base+52) _ _ he52
  have he53 := actual_edge width rows hc (base+53) (phase_lt base 53 hb (by decide))
  have ports53 := edge_ports width (base+53) _ _ he53
  let r : Fin 19 := ⟨(rows.getD (base+52) []).getD 7 0,
    Nat.lt_succ_of_le (getD_bound _ 7 ports52.2.2.1)⟩
  let y : Fin 19 := ⟨(rows.getD (base+53) []).getD 6 0,
    Nat.lt_succ_of_le (getD_bound _ 6 ports53.2.2.1)⟩
  let A : Fin 2 := ⟨highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7,
    Nat.lt_succ_of_le (ports53.2.2.2.2.1 7)⟩
  have index7 : 7<(rows.getD (base+52) []).length := by
    rw [ports52.1]
    exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8
  have index6 : 6<(rows.getD (base+52) []).length :=
    Nat.lt_trans (by decide : 6<7) index7
  have index53 : 6<(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) hw8
  have q52 : (rows.getD (base+52) []).take 8=
      [13,s.val,t.val,u.val,v.val,w.val,z.val,r.val] := by
    simpa only [p.q52] using take_succ_getD (rows.getD (base+52) []) 7 index7
  have q53 : (rows.getD (base+53) []).take 7=
      row53wide s.val t.val u.val v.val w.val z.val f.val ++ [y.val] := by
    simpa only [p.q53] using take_succ_getD (rows.getD (base+53) []) 6 index53
  obtain ⟨D,Dcut,out52⟩ := actual_forward width rows hc base hb
    52 (by decide) 8 (by decide) hw8 7 (by decide)
  have image52 : (rows.getD (base+53) []).take 7=
      (step 52 [13,s.val,t.val,u.val,v.val,w.val,z.val,r.val] D.val).take 7 := by
    simpa only [forwardPrefix,q52] using out52
  have fLink : f.val=(r.val+D.val)/10 := by
    simpa only [←p.fcut,←Dcut] using
      highCarryAt_eq (rows.getD (base+52) []) (scalarCarry (base+52)) 7 index7
  have smallZ : z.val=0 ∨ z.val=5 :=
    coordinates.2.2.2.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have low7 : lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 7=0 := by
    calc
      _=((rows.getD (base+52) []).getD 6 0+
          lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10 :=
        lowCarryAt_succ _ _ 6 index6
      _=(z.val+lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10 :=
        congrArg (fun n => (n+
          lowCarryAt (rows.getD (base+52) []) (leftLow (base+52) (cut (base+52))) 6)/10) p.zval.symm
      _=0 := small_low _ _ smallZ (ports52.2.2.2.1 6)
  have facts := phase_facts base 52 hb (by decide)
  have edge52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true := by simpa only [facts.2.1] using he52
  have clock52 : clock (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance52 : advance (base+52)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have cell := moving_cell width (base+52) _ _ edge52 clock52 advance52 6
    (Nat.lt_of_lt_of_le (by decide : 6+1<8) hw8)
  have cellImage : y.val=r.val%10+(z.val+(r.val+D.val)/10)%10 := by
    rw [lowDigitAt_eq _ _ 7 index7,highDigitAt_eq _ _ 6 index6,
      low7,←p.zval,←p.fcut,fLink] at cell
    simpa only [Nat.add_zero] using cell
  have link53 : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=
      (y.val+A.val)/10 := by
    simpa only [] using
      highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 6 index53
  have selected :
      (x.val=10 ∧ z.val=0 ∧ 9≤y.val ∧ y.val≤10 ∧ (y.val=10 → A.val=0)) ∨
      (x.val=15 ∧ z.val=5 ∧ 5≤y.val ∧ y.val≤9 ∧ (y.val=9 → A.val=0)) := by
    rcases port with ⟨hx,cut6⟩ | ⟨hx,cut6⟩
    · have hz := coordinate_ten _ _ coordinates.2.2.2 hx
      have cellOne := cellImage
      rw [hz] at cellOne
      have bounds := zero_tail_bounds r.val D.val A.val y.val
        (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ D.isLt)
        (Nat.le_of_lt_succ A.isLt) cellOne (link53.symm.trans cut6)
      refine Or.inl ⟨hx,hz,bounds.1,bounds.2,?_⟩
      intro hy
      exact Terminal52ZeroTenHighExcluded.caps_phase52_zero_phase53_ten_cut53_zero
        width rows hc base hb hw8 (p.zval.symm.trans hz) hy
    · have hz := coordinate_fifteen _ _ coordinates.2.2.2 hx
      have cellSix := cellImage
      rw [hz] at cellSix
      have bounds := five_tail_bounds r.val D.val A.val y.val
        (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ D.isLt)
        (Nat.le_of_lt_succ A.isLt) cellSix (link53.symm.trans cut6)
      exact Or.inr ⟨hx,hz,bounds.1,bounds.2.1,bounds.2.2⟩
  exact ⟨s,t,u,v,w,z,r,y,f,D,A,{
    prior := p
    width_eight := hw8
    entry := entry
    xval := xval
    rval := rfl
    yval := rfl
    Dcut := Dcut
    Acut := rfl
    source_cut := port
    fifth52 := coordinates.1
    sixth52 := coordinates.2.1
    cut52_six := p.cut6.trans coordinates.2.2.1
    seventh52 := coordinates.2.2.2
    f_link := fLink
    q52 := q52
    q53 := q53
    image52 := image52
    cell_image := cellImage
    selected := selected }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  future : ∃ (z : Fin 19) (a b c d e f k : Fin 2),
    Terminal56SixSixteenTwelveHigh61.ActualProfile width rows base z a b c d e f k
  width_eight : 8≤width
  source : ∃ (j : Fin 3) (x : Fin 19) (a b c : Fin 2),
    Terminal56SixSixteenSixthSource.ActualProfile width rows base j x a b c ∧
      ((j.val=1 ∧ x.val=5 ∧ a.val=0 ∧
          Terminal53FiveSixSevenIncoming.ActualProfile rows base) ∨
       ((j.val=0 ∨ j.val=2) ∧ ∃ (s t u v w z r y : Fin 19) (f D A : Fin 2),
         IncomingProfile width rows base x s t u v w z r y f D A))

theorem caps_phase56_six_sixteen_twelve_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    OriginalProfile width rows base := by
  obtain ⟨z0,a0,b0,c0,d0,e0,f0,k0,future,hw8⟩ :=
    Terminal56SixSixteenTwelveWidthEight.caps_phase56_six_sixteen_twelve_width_profile
      width rows hc base hb h56 h16 h12
  obtain ⟨j,x,a,b,c,prior⟩ := future.source
  have value56 := take_value _ _ 6 5 (by decide) prior.q56
  have w12 := value56.symm.trans h12
  have selected : Terminal56SixSixteenSixthSource.Selection j.val x.val a.val 12 := by
    simpa only [h12] using prior.selection
  have projected := source_twelve j.val x.val a.val selected
  have outer (hj : j.val=0 ∨ j.val=2)
      (pair : (x.val=10 ∧ a.val=1) ∨ (x.val=15 ∧ a.val=0)) :
      ∃ (s t u v w z r y : Fin 19) (f D A : Fin 2),
        IncomingProfile width rows base x s t u v w z r y f D A := by
    have entry : (rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
        (rows.getD (base+53) []).take 5=[12,14,10,11,6] := by
      rcases hj with h0 | h2
      · have ej : j=(0 : Fin 3) := Fin.ext h0
        exact Or.inl (by
          simpa [Terminal56SixSixteenSixthSource.source53,ej] using prior.five53)
      · have ej : j=(2 : Fin 3) := Fin.ext h2
        exact Or.inr (by
          simpa [Terminal56SixSixteenSixthSource.source53,ej] using prior.five53)
    have port : (x.val=10 ∧
        highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=1) ∨
        (x.val=15 ∧ highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0) := by
      rcases pair with ⟨hx,ha⟩ | ⟨hx,ha⟩
      · exact Or.inl ⟨hx,prior.acut.symm.trans ha⟩
      · exact Or.inr ⟨hx,prior.acut.symm.trans ha⟩
    exact attach_incoming width rows hc base hb hw8 x prior.xval entry port
  refine {
    future := ⟨z0,a0,b0,c0,d0,e0,f0,k0,future⟩
    width_eight := hw8
    source := ⟨j,x,a,b,c,prior,?_⟩ }
  rcases projected with ⟨hj,pair⟩ | ⟨hj,pair⟩ | ⟨hj,pair⟩
  · exact Or.inr ⟨Or.inl hj,outer (Or.inl hj) pair⟩
  · have ej : j=(1 : Fin 3) := Fin.ext hj
    have entry : (rows.getD (base+53) []).take 5=[12,10,5,6,7] := by
      simpa [Terminal56SixSixteenSixthSource.source53,ej] using prior.five53
    have middle := Terminal53FiveSixSevenIncoming.caps_phase53_five_six_seven_incoming_profile
      width rows hc base hb (Nat.le_trans (by decide : 7≤8) hw8) entry
    have lower : 3≤x.val := by simpa only [prior.xval] using middle.lower53
    have x5 : x.val=5 := by omega
    have azero : a.val=0 := by omega
    exact Or.inl ⟨hj,x5,azero,middle⟩
  · exact Or.inr ⟨Or.inr hj,outer (Or.inr hj) pair⟩

private theorem forget_seventh52 (x z y a : Nat)
    (selected :
      (x=10 ∧ z=0 ∧ 9≤y ∧ y≤10 ∧ (y=10 → a=0)) ∨
      (x=15 ∧ z=5 ∧ 5≤y ∧ y≤9 ∧ (y=9 → a=0))) :
    (x=10 ∧ 9≤y ∧ y≤10 ∧ (y=10 → a=0)) ∨
    (x=15 ∧ 5≤y ∧ y≤9 ∧ (y=9 → a=0)) := by
  rcases selected with ⟨hx,_,hlo,hhi,hzero⟩ | ⟨hx,_,hlo,hhi,hzero⟩
  · exact Or.inl ⟨hx,hlo,hhi,hzero⟩
  · exact Or.inr ⟨hx,hlo,hhi,hzero⟩

theorem caps_phase56_six_sixteen_twelve_source_seventh
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ((rows.getD (base+53) []).take 5=[12,10,5,6,7] ∧
      (rows.getD (base+53) []).getD 5 0=5) ∨
    (((rows.getD (base+53) []).take 5=[12,10,5,6,2] ∨
      (rows.getD (base+53) []).take 5=[12,14,10,11,6]) ∧
      (((rows.getD (base+53) []).getD 5 0=10 ∧
        9≤(rows.getD (base+53) []).getD 6 0 ∧
        (rows.getD (base+53) []).getD 6 0≤10 ∧
        ((rows.getD (base+53) []).getD 6 0=10 →
          highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0)) ∨
       ((rows.getD (base+53) []).getD 5 0=15 ∧
        5≤(rows.getD (base+53) []).getD 6 0 ∧
        (rows.getD (base+53) []).getD 6 0≤9 ∧
        ((rows.getD (base+53) []).getD 6 0=9 →
          highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7=0)))) := by
  have p := caps_phase56_six_sixteen_twelve_source_profile
    width rows hc base hb h56 h16 h12
  obtain ⟨j,x,a,b,c,prior,choice⟩ := p.source
  rcases choice with ⟨_,x5,_,middle⟩ | ⟨_,s,t,u,v,w,z,r,y,f,D,A,q⟩
  · exact Or.inl ⟨middle.entry,prior.xval.symm.trans x5⟩
  · refine Or.inr ⟨q.entry,?_⟩
    have selected := forget_seventh52 x.val z.val y.val A.val q.selected
    simpa only [q.xval,q.yval,q.Acut] using selected

#print axioms caps_phase56_six_sixteen_twelve_source_profile
#print axioms caps_phase56_six_sixteen_twelve_source_seventh
end W20ScalarT240.Terminal56SixSixteenTwelveSource
