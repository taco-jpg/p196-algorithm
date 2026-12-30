from pathlib import Path
root=Path(__file__).resolve().parent
old=(root/'source/P196/W20ScalarT240/Terminal5ThreeNineFifthActual.lean').read_text()
helpers=old[old.index('private theorem take_getD'):old.index('theorem caps_phase5_71039_fifth_profile')]
s='''import P196.W20ScalarT240.Terminal0FiveSeventhAlgebra
import P196.W20ScalarT240.Terminal0FiveTailActual
import P196.W20ScalarT240.Terminal5ThreeNineFifthActual

namespace W20ScalarT240.Terminal0FiveSeventh
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal0FiveTail Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
\n'''+helpers+'''
private theorem extend_four (q : List Nat) (a b c d : Nat)
    (hp : q.take 4=[a,b,c,d]) (hl : 5≤q.length) :
    q.take 5=[a,b,c,d,q.getD 4 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z zs =>
        cases zs with
        | nil => simp at hl
        | cons w ws =>
          cases ws with
          | nil => simp at hl
          | cons v vs => simp_all

theorem caps_base_1736105_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (y z : Nat) (hy : y=9 ∨ y=16 ∨ y=18)
    (hentry : (rows.getD base []).take 7=[17,3,6,10,5,y,z]) :
    SeventhResult y z := by
  have hw5 : 5≤width := by omega
  have hw6 : 6≤width := by omega
  have entry6 : (rows.getD base []).take 6=[17,3,6,10,5,y] := by
    have h := congrArg (fun q : List Nat => q.take 6) hentry
    simpa only [List.take_take] using h
  have hy4 : y=9 ∨ y=15 ∨ y=16 ∨ y=18 := by omega
  obtain ⟨_selected,pref5,_h5,cuts⟩ :=
    caps_base_1736105_selected_tail width rows hc base hb hw6 y hy4 entry6
  have ports := edge_ports width base _ _ (actual_edge width rows hc base (by omega))
  have zb : z≤18 := ports.2.2.1 z (List.mem_of_mem_take (by rw [hentry]; simp))
  let Y : Fin 19 := ⟨y,by omega⟩
  let Z : Fin 19 := ⟨z,by omega⟩
'''
for t,k,r,v,args,entry,bound in [(0,7,6,'a','Y Z a','hentry','hw'),(1,6,6,'b','Y Z a b','q1','hw6'),(2,6,6,'c','Y Z a b c','q2','hw6'),(3,6,6,'d','Y Z a b c d','q3','hw6'),(4,6,5,'e','Y Z a b c d e','q4','hw6')]:
    s+=f'''  obtain ⟨{v},{v}a,e{t}⟩ := caps_forward_prefix width rows hc base hb
    {t} (by decide) {k} (by decide) {bound} {r} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {r}=row{t+1} {args} := by
    change (rows.getD (base+{t+1}) []).take {r}=
      (step {t} ((rows.getD (base+{t}) []).take {k}) {v}.val).take {r} at e{t}
    simpa only [{entry},row{t+1}] using e{t}
'''
for t,k,j,v,pref,q in [(0,7,6,'a','hentry',None),(1,6,5,'b','q1','row1 Y Z a'),(2,6,5,'c','q2','row2 Y Z a b'),(3,6,5,'d','q3','row3 Y Z a b c'),(4,6,5,'e','q4','row4 Y Z a b c d')]:
    value='z' if q is None else f'({q}).getD {j} 0'
    s+=f'''  have value{t} : (rows.getD (base+{t}) []).getD {j} 0={value} := by
    have h := congrArg (fun q : List Nat => q.getD {j} 0) {pref}
    dsimp only at h
    rw [take_getD _ {k} {j} (by decide)] at h
    exact h
  have len{t} := (caps_head_data width rows hc (base+{t}) (by omega)).source_length
  have {v}cut : highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {k}={v}.val := {v}a.symm
  have rec{t} := highCarryAt_eq (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {j}
    (by rw [len{t}]; omega)
  rw [value{t},{v}cut] at rec{t}
'''
s+='''  rw [rec0,rec1,rec2,rec3,rec4] at cuts
  have shape : (row5 Y Z a b c d e).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) q5
    have h' : (rows.getD (base+5) []).take 4=(row5 Y Z a b c d e).take 4 := by
      simpa only [List.take_take] using h
    exact h'.symm.trans pref5
  have len5 := (caps_head_data width rows hc (base+5) (by omega)).source_length
  have entry5 := extend_four (rows.getD (base+5) []) 7 10 3 9 pref5 (by rw [len5]; omega)
  have fifth := Terminal5ThreeNineFifth.caps_phase5_71039_fifth_profile
    width rows hc base hb hw5 ((rows.getD (base+5) []).getD 4 0) entry5
  have value5 : (rows.getD (base+5) []).getD 4 0=(row5 Y Z a b c d e).getD 4 0 := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) q5
    dsimp only at h
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  rw [value5] at fifth
  exact seventh_certificate Y Z a b c d e hy cuts shape fifth

#print axioms caps_base_1736105_seventh_profile
end W20ScalarT240.Terminal0FiveSeventh
'''
p=root/'source/P196/W20ScalarT240/Terminal0FiveSeventhActual.lean';p.write_text(s);print(p)
