import P196.W20ScalarT240.Terminal56SixSixteenTwelveSeventhAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSourceActual
import P196.W20ScalarT240.Terminal56SixSixteenTwelveDeadSeventhActual
import P196.W20ScalarT240.Terminal56SixSixteenTwelveTenForwardActual

namespace W20ScalarT240.Terminal56SixSixteenTwelveSeventh
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
open Terminal56SixSixteenSixteenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196TwelveHelper0
private abbrev phase_lt := p196TwelveHelper1
private abbrev actual_forward := p196TwelveHelper3
private abbrev take_value := p196TwelveHelper4
private abbrev take_succ_getD := p196TwelveHelper5

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x : Fin 19) (a b c A C : Fin 2) (y t z : Nat) : Prop where
  original : Terminal56SixSixteenTwelveSource.OriginalProfile width rows base
  dead : Terminal56SixSixteenTwelveDeadSeventh.ActualProfile width rows base
  source : Terminal56SixSixteenSixthSource.ActualProfile width rows base j x a b c
  yval : y=(rows.getD (base+53) []).getD 6 0
  tval : t=(rows.getD (base+54) []).getD 6 0
  zval : z=(rows.getD (base+55) []).getD 6 0
  Acut : A.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 7
  Ccut : C.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7
  q53 : (rows.getD (base+53) []).take 7=
    Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y]
  q54 : (rows.getD (base+54) []).take 7=
    Terminal56SixSixteenSixthSource.source54 j ++ [10,t]
  image53 : (rows.getD (base+54) []).take 7=next54 j x.val y A.val
  q55 : (rows.getD (base+55) []).take 7=next55 j 10 t C.val
  cut53_six : a.val=0
  link53 : (y+A.val)/10=0
  link54 : b.val=(t+C.val)/10
  image54 : t=(y+x.val/10)%10+(y+A.val)%10
  image55 : z=(t+1)%10+(10+b.val)%10
  selected : (j.val=1 ∧ x.val=5 ∧ Middle y A.val C.val) ∨
    ((j.val=0 ∨ j.val=2) ∧ x.val=15 ∧ Outer y A.val C.val)

theorem caps_phase56_six_sixteen_twelve_remaining_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (notTen : (rows.getD (base+53) []).getD 5 0≠10) :
    ∃ (j : Fin 3) (x : Fin 19) (a b c A C : Fin 2) (y t z : Nat),
      ActualProfile width rows base j x a b c A C y t z := by
  have original := Terminal56SixSixteenTwelveSource.caps_phase56_six_sixteen_twelve_source_profile
    width rows hc base hb h56 h16 h12
  have dead := Terminal56SixSixteenTwelveDeadSeventh.caps_phase56_six_sixteen_twelve_dead_seventh_profile
    width rows hc base hb h56 h16 h12
  obtain ⟨j,x,a,b,c,source,choice⟩ := original.source
  let y := (rows.getD (base+53) []).getD 6 0
  let t := (rows.getD (base+54) []).getD 6 0
  let z := (rows.getD (base+55) []).getD 6 0
  have notX : x.val≠10 := by simpa only [source.xval] using notTen
  have classified : a.val=0 ∧
      ((j.val=1 ∧ x.val=5) ∨ ((j.val=0 ∨ j.val=2) ∧ x.val=15 ∧ 5≤y)) := by
    rcases choice with ⟨hj,hx,ha,_⟩ | ⟨outer,s0,t0,u0,v0,w0,z0,r0,y0,f0,D0,A0,earlier⟩
    · exact ⟨ha,Or.inl ⟨hj,hx⟩⟩
    · have hx : x.val=15 := by
        rcases earlier.selected with ⟨bad,_,_,_,_⟩ | ⟨good,_,_,_,_⟩
        · exact False.elim (notX bad)
        · exact good
      have zero : highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6=0 := by
        rcases earlier.source_cut with ⟨bad,_⟩ | ⟨_,zero⟩
        · exact False.elim (notX bad)
        · exact zero
      have lower : 5≤y := by
        rcases earlier.selected with ⟨bad,_,_,_,_⟩ | ⟨_,_,lo,_,_⟩
        · exact False.elim (notX bad)
        · simpa only [earlier.yval] using lo
      exact ⟨source.acut.trans zero,Or.inr ⟨outer,hx,lower⟩⟩
  have ports53 := edge_ports width (base+53) _ _
    (actual_edge width rows hc _ (phase_lt base 53 hb (by decide)))
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc _ (phase_lt base 54 hb (by decide)))
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) original.width_eight
  have index53 : 6<(rows.getD (base+53) []).length := by
    rw [ports53.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) original.width_eight
  have index54 : 6<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 6<8) original.width_eight
  have index54five : 5<(rows.getD (base+54) []).length :=
    Nat.lt_trans (by decide : 5<6) index54
  have sixth54 : (rows.getD (base+54) []).getD 5 0=10 := by
    have raw := (take_value _ _ 6 5 (by decide) source.q54).trans
      (sixth54_image j x a)
    rcases classified.2 with ⟨_,hx⟩ | ⟨_,hx,_⟩
    · simpa only [hx,classified.1] using raw
    · simpa only [hx,classified.1] using raw
  have q53 : (rows.getD (base+53) []).take 7=
      Terminal56SixSixteenSixthSource.source53 j ++ [x.val,y] := by
    simpa only [source.q53,List.append_assoc] using
      take_succ_getD (rows.getD (base+53) []) 6 index53
  have q54six : (rows.getD (base+54) []).take 6=
      Terminal56SixSixteenSixthSource.source54 j ++ [10] := by
    simpa only [source.five54,sixth54] using
      take_succ_getD (rows.getD (base+54) []) 5 index54five
  have q54 : (rows.getD (base+54) []).take 7=
      Terminal56SixSixteenSixthSource.source54 j ++ [10,t] := by
    simpa only [q54six,List.append_assoc] using
      take_succ_getD (rows.getD (base+54) []) 6 index54
  obtain ⟨A,Acut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 7 (by decide) hw7 7 (by decide)
  have image53 : (rows.getD (base+54) []).take 7=next54 j x.val y A.val := by
    simpa only [forwardPrefix,q53,next54] using out53
  obtain ⟨C,Ccut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 7 (by decide) hw7 7 (by decide)
  have q55 : (rows.getD (base+55) []).take 7=next55 j 10 t C.val := by
    simpa only [forwardPrefix,q54,next55] using out54
  have link53 : (y+A.val)/10=0 := by
    have eq : a.val=(y+A.val)/10 := by
      calc
        _=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 6 := source.acut
        _=(y+A.val)/10 := by
          simpa only [←Acut] using
            highCarryAt_eq (rows.getD (base+53) []) (scalarCarry (base+53)) 6 index53
    exact eq.symm.trans classified.1
  have link54 : b.val=(t+C.val)/10 := by
    calc
      _=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6 := source.bcut
      _=(t+C.val)/10 := by
        simpa only [←Ccut] using
          highCarryAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 6 index54
  have valueT : t=(y+x.val/10)%10+(y+A.val)%10 :=
    (take_value _ _ 7 6 (by decide) image53).trans (seventh54_image j x.val y A.val)
  have valueZ : z=(t+1)%10+(10+b.val)%10 := by
    have raw := (take_value _ _ 7 6 (by decide) q55).trans
      (seventh55_image j 10 t C.val)
    simpa only [low54_ten,←link54] using raw
  have hy : y<10 := by omega
  let Y : Fin 10 := ⟨y,hy⟩
  have zvalues : z∈[0,2,3,4,5,7,8] := dead.seventh55
  have selected : (j.val=1 ∧ x.val=5 ∧ Middle y A.val C.val) ∨
      ((j.val=0 ∨ j.val=2) ∧ x.val=15 ∧ Outer y A.val C.val) := by
    rcases classified.2 with ⟨hj,hx⟩ | ⟨hj,hx,lower⟩
    · have tailT : t=tail54 0 Y A := by
        simpa only [hx] using valueT
      have tailZ : z=tail55 0 Y A C := by
        rw [tail55,←tailT,←link54]
        exact valueZ
      exact Or.inl ⟨hj,hx,middle_selection Y A C link53
        (by simpa only [tailZ] using zvalues)⟩
    · have tailT : t=tail54 1 Y A := by
        simpa only [hx] using valueT
      have tailZ : z=tail55 1 Y A C := by
        rw [tail55,←tailT,←link54]
        exact valueZ
      exact Or.inr ⟨hj,hx,outer_selection Y A C lower link53
        (by simpa only [tailZ] using zvalues)⟩
  exact ⟨j,x,a,b,c,A,C,y,t,z,{
    original := original
    dead := dead
    source := source
    yval := rfl
    tval := rfl
    zval := rfl
    Acut := Acut
    Ccut := Ccut
    q53 := q53
    q54 := q54
    image53 := image53
    q55 := q55
    cut53_six := classified.1
    link53 := link53
    link54 := link54
    image54 := valueT
    image55 := valueZ
    selected := selected }⟩

def JoinedProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop :=
  Terminal56SixSixteenTwelveTenForward.ForwardProfile width rows base ∨
  ∃ (j : Fin 3) (x : Fin 19) (a b c A C : Fin 2) (y t z : Nat),
    ActualProfile width rows base j x a b c A C y t z

theorem caps_phase56_six_sixteen_twelve_joined_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    JoinedProfile width rows base := by
  by_cases hTen : (rows.getD (base+53) []).getD 5 0=10
  · exact Or.inl
      (Terminal56SixSixteenTwelveTenForward.caps_phase56_six_sixteen_twelve_ten_forward_profile
        width rows hc base hb h56 h16 h12 hTen)
  · exact Or.inr
      (caps_phase56_six_sixteen_twelve_remaining_seventh_profile
        width rows hc base hb h56 h16 h12 hTen)

#print axioms caps_phase56_six_sixteen_twelve_remaining_seventh_profile
#print axioms caps_phase56_six_sixteen_twelve_joined_seventh_profile
end W20ScalarT240.Terminal56SixSixteenTwelveSeventh
