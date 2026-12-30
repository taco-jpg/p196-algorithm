import Lean
import P196.W20ScalarT240.Terminal61EightElevenFifteenAlgebra
import P196.W20ScalarT240.Terminal61EightFourthActual
import P196.W20ScalarT240.Terminal55SevenFifthActual

import P196.W20ScalarT240.Terminal61EightElevenFourteenClosedActual
import P196.W20ScalarT240.Terminal57FiveThirteenIncomingActual

namespace W20ScalarT240.Terminal61EightElevenFifteen
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

elab "p196ElevenFifteenEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196ElevenFifteenEdge

elab "p196ElevenFifteenForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196ElevenFifteenForward

elab "p196ElevenFifteenValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196ElevenFifteenValue

elab "p196ElevenFifteenExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196ElevenFifteenExtend

structure IncomingTrace (rows : List (List Nat)) (base : Nat)
    (u : Fin 19) (k : Fin 2) : Prop where
  uval : u.val=(Q rows base 60).getD 5 0
  kcut : k.val=H rows base 60 6
  q60 : (Q rows base 60).take 6=[11,14,3,17,16,u.val]
  q61 : (Q rows base 61).take 5=
    (step 60 [11,14,3,17,16,u.val] k.val).take 5

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d e : Fin 2) : Prop where
  early : Terminal61EightElevenFourteenClosed.OriginalProfile rows base
  incoming13 : ∃ u : Fin 19, ∃ A B : Fin 2,
    Terminal57FiveThirteenIncoming.ActualProfile width rows base u A B
  source60 : ∃ u : Fin 19, ∃ k : Fin 2, IncomingTrace rows base u k
  width_six : 6≤width
  prior61 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal61EightFourth.ActualProfile rows base 11 w A B C D
  generic65 : ∃ y z : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y z A B C D
  later65 : Terminal65ThirteenFourthPorts.ActualProfile rows base
    ((Q rows base 65).getD 2 0)
  xval : x.val=(Q rows base 61).getD 4 0
  interval : 6≤x.val ∧ x.val≤16
  acut : a.val=H rows base 61 5
  bcut : b.val=H rows base 62 5
  ccut : c.val=H rows base 63 5
  dcut : d.val=H rows base 64 5
  ecut : e.val=H rows base 65 4
  q61 : (Q rows base 61).take 5=[7,8,11,15,x.val]
  q62 : (Q rows base 62).take 5=row62 x.val a
  q63 : (Q rows base 63).take 5=row63 x.val a b
  q64 : (Q rows base 64).take 5=row64 x.val a b c
  q65 : (Q rows base 65).take 4=row65 x.val a b c d
  selected : Result x.val a b c d e

theorem caps_phase57_thirteen_eleven_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    ∃ x : Fin 19, ∃ a b c d e : Fin 2,
      ActualProfile width rows base x a b c d e := by
  have early := Terminal61EightElevenFourteenClosed.caps_phase57_thirteen_eleven_return
    width rows hc base hb hfive hthirteen heleven
  obtain ⟨U,A0,B0,incoming⟩ :=
    Terminal57FiveThirteenIncoming.caps_phase57_five_thirteen_incoming_profile
      width rows hc base hb hfive hthirteen
  have hw6 := incoming.width_six
  have hw5 : 5≤width := by omega
  obtain ⟨w0,x0,v,a0,b0,c0,d0,middle⟩ := early.middle
  have v8 : v=(8 : Fin 19) := Fin.ext (middle.vval.trans early.fifth59)
  have c0zero : c0=(0 : Fin 2) := Fin.ext (middle.ccut.trans early.cut59)
  have q60 : (Q rows base 60).take 5=[11,14,3,17,16] := by
    have q := middle.q60
    rw [v8,c0zero] at q
    exact q.trans source60_fixed
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (by omega))
  let u0 := (Q rows base 60).getD 5 0
  have raw60 : (Q rows base 60).take 6=[11,14,3,17,16,u0] := by
    calc
      _ = (Q rows base 60).take 5 ++ [u0] :=
        take_succ_getD _ 5 (by rw [ports60.1]; omega)
      _ = [11,14,3,17,16,u0] := by rw [q60]; rfl
  have ub : u0≤18 := ports60.2.2.1 u0
    (List.mem_of_mem_take (by rw [raw60]; simp))
  let u : Fin 19 := ⟨u0,Nat.lt_succ_of_le ub⟩
  have source60 : (Q rows base 60).take 6=[11,14,3,17,16,u.val] := raw60
  obtain ⟨k,kcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have image61 : (Q rows base 61).take 5=
      (step 60 [11,14,3,17,16,u.val] k.val).take 5 := by
    change (Q rows base 61).take 5=
      (step 60 ((Q rows base 60).take 6) k.val).take 5 at out60
    simpa only [source60] using out60
  have range := incoming_interval u k
  have val61 := take_value _ _ 5 4 (by decide) image61
  rw [←val61] at range
  let xv := (Q rows base 61).getD 4 0
  let x : Fin 19 := ⟨xv,by dsimp only [xv]; omega⟩
  have interval : 6≤x.val ∧ x.val≤16 := range
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (by omega))
  have q61 : (Q rows base 61).take 5=[7,8,11,15,x.val] := by
    calc
      _ = (Q rows base 61).take 4 ++ [x.val] :=
        take_succ_getD _ 4 (by rw [ports61.1]; omega)
      _ = [7,8,11,15,x.val] := by rw [early.q61]; rfl
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw5 5 (by decide)
  have q62 : (Q rows base 62).take 5=row62 x.val a := by
    change (Q rows base 62).take 5=
      (step 61 ((Q rows base 61).take 5) a.val).take 5 at out61
    simpa only [q61,row62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw5 5 (by decide)
  have q63 : (Q rows base 63).take 5=row63 x.val a b := by
    change (Q rows base 63).take 5=
      (step 62 ((Q rows base 62).take 5) b.val).take 5 at out62
    simpa only [q62,row63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have q64 : (Q rows base 64).take 5=row64 x.val a b c := by
    change (Q rows base 64).take 5=
      (step 63 ((Q rows base 63).take 5) c.val).take 5 at out63
    simpa only [q63,row64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (Q rows base 65).take 4=row65 x.val a b c d := by
    change (Q rows base 65).take 4=
      (step 64 ((Q rows base 64).take 5) d.val).take 4 at out64
    simpa only [q64,row65] using out64
  have entry3 : (Q rows base 61).take 3=[7,8,11] := by
    simpa only [List.take_take] using congrArg (List.take 3) early.q61
  obtain ⟨W,A,B,C,D,prior61⟩ :=
    Terminal61EightFourth.caps_phase61_eight_fourth_profile
      width rows hc base hb 11 (Or.inl rfl) entry3
  have values61 := Terminal61EightFourth.caps_phase61_eleven_fourth_values
    width rows hc base hb entry3
  obtain ⟨y,z,E,F,G,J,generic65⟩ :=
    Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have y13 : y.val=13 := generic65.second65_eq.trans values61.2.2.2.1
  have entry65 : (Q rows base 65).take 3=[5,13,(Q rows base 65).getD 2 0] := by
    have p := generic65.prefix65
    rw [y13,generic65.third65_eq] at p
    exact p
  have later := Terminal65ThirteenFourthPorts.caps_phase65_thirteen_fourth_profile
    width rows hc base hb _ values61.2.2.2.2 entry65
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (by omega))
  have eb : H rows base 65 4≤1 :=
    highCarryAt_le_one (Q rows base 65) (scalarCarry (base+65))
      4 ports65.2.2.1 (scalarCarry_le_one _)
  let e : Fin 2 := ⟨H rows base 65 4,Nat.lt_succ_of_le eb⟩
  have port : Terminal65ThirteenFourthPorts.Port
      ((row65 x.val a b c d).getD 2 0)
      ((row65 x.val a b c d).getD 3 0) e.val := by
    have p := later.port
    rw [take_value _ _ 4 2 (by decide) q65,take_value _ _ 4 3 (by decide) q65] at p
    exact p
  have result := certificate x.val interval.1 interval.2 a b c d e port
  exact ⟨x,a,b,c,d,e,{
    early := early
    incoming13 := ⟨U,A0,B0,incoming⟩
    source60 := ⟨u,k,{ uval := rfl, kcut := kcut, q60 := source60, q61 := image61 }⟩
    width_six := hw6
    prior61 := ⟨W,A,B,C,D,prior61⟩
    generic65 := ⟨y,z,E,F,G,J,generic65⟩
    later65 := later
    xval := rfl
    interval := interval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    ecut := rfl
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    selected := result }⟩

theorem caps_phase57_thirteen_eleven_future_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11) :
    (Q rows base 61).getD 4 0∈[7,8,10,11,14,15] ∧
    (((Q rows base 65).getD 2 0=6 ∧
       (Q rows base 65).getD 3 0∈[2,3,4]) ∨
     ((Q rows base 65).getD 2 0=7 ∧
       (Q rows base 65).getD 3 0∈[3,7,8])) := by
  obtain ⟨x,a,b,c,d,e,p⟩ := caps_phase57_thirteen_eleven_future_profile
    width rows hc base hb hfive hthirteen heleven
  have values := selected_values x.val a b c d e p.selected
  rw [←take_value _ _ 4 2 (by decide) p.q65,
    ←take_value _ _ 4 3 (by decide) p.q65,p.xval] at values
  exact values

#print axioms caps_phase57_thirteen_eleven_future_profile
#print axioms caps_phase57_thirteen_eleven_future_values
end W20ScalarT240.Terminal61EightElevenFifteen
