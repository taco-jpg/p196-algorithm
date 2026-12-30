import Lean
import P196.W20ScalarT240.Terminal57FiveElevenIncomingAlgebra
import P196.W20ScalarT240.Terminal55SevenFifthActual
import P196.W20ScalarT240.Terminal57FiveNineReturnActual

namespace W20ScalarT240.Terminal57FiveElevenIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

elab "p196ElevenIncomingEdge" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_edge)
private abbrev actual_edge := p196ElevenIncomingEdge
elab "p196ElevenIncomingExtend" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_succ_getD)
private abbrev take_succ_getD := p196ElevenIncomingExtend
elab "p196ElevenIncomingValue" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.take_value)
private abbrev take_value := p196ElevenIncomingValue
elab "p196ElevenIncomingForward" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.Terminal55SevenFifthActual
    `W20ScalarT240.Terminal55SevenFifth.actual_forward)
private abbrev actual_forward := p196ElevenIncomingForward

private theorem eleven_cut (w a : Nat)
    (h : (w,a)∈[(10,1),(11,0),(13,0),(15,0),(15,1),(17,1)])
    (hw : w=11) : a=0 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

private theorem eleven_source (w x a b c r : Nat)
    (h : Terminal57FiveNineReturn.SourceSelection w x a b c r)
    (hw : w=11) : (x=0 ∧ a=0) ∨ (x=4 ∧ a=1) := by
  simp only [Terminal57FiveNineReturn.SourceSelection] at h
  omega

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (m y z : Fin 19) (a b : Fin 2) : Prop where
  prior : Terminal57FiveReturnGlobal.ActualProfile rows base
  incoming56 : ∃ v : Fin 19, ∃ B : Fin 2,
    Terminal55SevenFifth.Source56Profile rows base v B
  later : ∃ w x : Fin 19, ∃ A B C D : Fin 2,
    Terminal57FiveNineReturn.ActualProfile rows base w x A B C D
  mval : m.val=(rows.getD (base+55) []).getD 3 0
  yval : y.val=(rows.getD (base+55) []).getD 4 0
  zval : z.val=(rows.getD (base+55) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6
  bcut : b.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6
  q55 : (rows.getD (base+55) []).take 6=[7,6,7,m.val,y.val,z.val]
  q56 : (rows.getD (base+56) []).take 6=row56 m.val y z a
  q57 : (rows.getD (base+57) []).take 5=[8,9,5,11,4]
  selection : Selection m.val y.val z.val a.val
    ((row56 m.val y z a).getD 5 0)
  fifth55 : (rows.getD (base+55) []).getD 4 0=10
  sixth56 : (rows.getD (base+56) []).getD 5 0=3 ∨
    (rows.getD (base+56) []).getD 5 0=12
  cut57_five : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1

/-- Original caps/base and the selected actual57 third/fourth only.
The full accepted return history is retained beside all new depth6 inlets. -/
theorem caps_phase57_five_eleven_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) :
    ∃ m y z : Fin 19, ∃ a b : Fin 2,
      ActualProfile rows base m y z a b := by
  obtain ⟨v,B,seed⟩ := Terminal55SevenFifth.caps_phase57_five_source56_profile
    width rows hc base hb hfive
  have prior := seed.prior
  have cut57four : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 4=0 :=
    eleven_cut _ _ prior.remaining heleven
  obtain ⟨w,x,A,B58,C,D,nine⟩ :=
    Terminal57FiveNineReturn.caps_phase57_five_nine_return_profile
      width rows hc base hb hfive (Or.inl ⟨heleven,cut57four⟩)
  have choices := eleven_source _ _ _ _ _ _ nine.selection (nine.wval.trans heleven)
  have fifth_cases : (rows.getD (base+57) []).getD 4 0=0 ∨
      (rows.getD (base+57) []).getD 4 0=4 := by
    rcases choices with zero | four
    · exact Or.inl (nine.xval.symm.trans zero.1)
    · exact Or.inr (nine.xval.symm.trans four.1)
  have fourth : (rows.getD (base+57) []).getD 3 0=10+v.val :=
    take_value _ _ 4 3 (by decide) seed.fixed57
  have vone : v.val=1 := by omega
  have fixed56 : (rows.getD (base+56) []).take 5=[14,12,15,9,1] := by
    simpa only [vone] using seed.q56
  obtain ⟨z55,m,w56,C55,D56,old⟩ := seed.prior.prior.incoming
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have ht55 : base+55<240 := by omega
  have ports := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) ht55)
  let y0 := (rows.getD (base+55) []).getD 4 0
  let z0 := (rows.getD (base+55) []).getD 5 0
  have five55 : (rows.getD (base+55) []).take 5=[7,6,7,m.val,y0] := by
    calc
      _ = (rows.getD (base+55) []).take 4 ++ [y0] :=
        take_succ_getD _ 4 (by rw [ports.1]; omega)
      _ = [7,6,7,m.val,y0] := congrArg (fun q : List Nat => q ++ [y0]) old.q55
  have six55 : (rows.getD (base+55) []).take 6=[7,6,7,m.val,y0,z0] := by
    calc
      _ = (rows.getD (base+55) []).take 5 ++ [z0] :=
        take_succ_getD _ 5 (by rw [ports.1]; omega)
      _ = [7,6,7,m.val,y0,z0] := congrArg (fun q : List Nat => q ++ [z0]) five55
  have ybound : y0≤18 := ports.2.2.1 y0
    (List.mem_of_mem_take (by rw [six55]; simp))
  have zbound : z0≤18 := ports.2.2.1 z0
    (List.mem_of_mem_take (by rw [six55]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le ybound⟩
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zbound⟩
  have q55 : (rows.getD (base+55) []).take 6=[7,6,7,m.val,y.val,z.val] := six55
  obtain ⟨a,acut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have q56 : (rows.getD (base+56) []).take 6=row56 m.val y z a := by
    change (rows.getD (base+56) []).take 6=
      (step 55 ((rows.getD (base+55) []).take 6) a.val).take 6 at out55
    simpa only [q55,row56] using out55
  obtain ⟨b,bcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 6 (by decide) hw6 5 (by decide)
  have q57model : (rows.getD (base+57) []).take 5=row57 m.val y z a b := by
    change (rows.getD (base+57) []).take 5=
      (step 56 ((rows.getD (base+56) []).take 6) b.val).take 5 at out56
    simpa only [q56,row57] using out56
  have cropped : (rows.getD (base+56) []).take 5=(row56 m.val y z a).take 5 := by
    simpa only [List.take_take] using congrArg (List.take 5) q56
  have value57 : (rows.getD (base+57) []).getD 4 0=(row57 m.val y z a b).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q57model
  have result := certificate m.val y z a b old.xvalues
    (cropped.symm.trans fixed56) (by rw [←value57]; exact fifth_cases)
  have q57 : (rows.getD (base+57) []).take 5=[8,9,5,11,4] :=
    q57model.trans result.2
  have fifth57 : (rows.getD (base+57) []).getD 4 0=4 :=
    take_value _ _ 5 4 (by decide) q57
  have xfour : x.val=4 := nine.xval.trans fifth57
  have Aone : A.val=1 := by
    rcases choices with zero | four <;> omega
  have cut57five : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 5=1 := nine.acut.symm.trans Aone
  have values := source_values _ _ _ _ _ result.1
  have sixth56 : (rows.getD (base+56) []).getD 5 0=3 ∨
      (rows.getD (base+56) []).getD 5 0=12 := by
    rw [take_value _ _ 6 5 (by decide) q56]
    exact values.2.1
  exact ⟨m,y,z,a,b,{
    prior := prior
    incoming56 := ⟨v,B,seed⟩
    later := ⟨w,x,A,B58,C,D,nine⟩
    mval := (take_value _ _ 4 3 (by decide) old.q55).symm
    yval := rfl
    zval := rfl
    acut := acut
    bcut := bcut
    q55 := q55
    q56 := q56
    q57 := q57
    selection := result.1
    fifth55 := by simpa only [y,y0] using values.1
    sixth56 := sixth56
    cut57_five := cut57five }⟩

theorem caps_phase57_five_eleven_fifth_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) :
    (rows.getD (base+57) []).take 5=[8,9,5,11,4] ∧
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1 := by
  obtain ⟨m,y,z,a,b,p⟩ := caps_phase57_five_eleven_incoming_profile
    width rows hc base hb hfive heleven
  exact ⟨p.q57,p.cut57_five⟩

#print axioms caps_phase57_five_eleven_incoming_profile
#print axioms caps_phase57_five_eleven_fifth_four
end W20ScalarT240.Terminal57FiveElevenIncoming
