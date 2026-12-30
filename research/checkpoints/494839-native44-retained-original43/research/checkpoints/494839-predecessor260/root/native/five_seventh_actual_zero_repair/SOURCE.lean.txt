import P196.W20ScalarT240.Terminal0FiveSeventhAlgebra
import P196.W20ScalarT240.Terminal0FiveTailActual
import P196.W20ScalarT240.Terminal5ThreeNineFifthActual

namespace W20ScalarT240.Terminal0FiveSeventh
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal0FiveTail Terminal5ThreeNineSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)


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
  obtain ⟨a,aa,e0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 7 (by decide) hw 6 (by decide)
  have q1 : (rows.getD (base+1) []).take 6=row1 Y Z a := by
    change (rows.getD (base+1) []).take 6=
      (step 0 ((rows.getD (base+0) []).take 7) a.val).take 6 at e0
    simpa only [Nat.add_zero,hentry,row1] using e0
  obtain ⟨b,ba,e1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 6 (by decide) hw6 6 (by decide)
  have q2 : (rows.getD (base+2) []).take 6=row2 Y Z a b := by
    change (rows.getD (base+2) []).take 6=
      (step 1 ((rows.getD (base+1) []).take 6) b.val).take 6 at e1
    simpa only [q1,row2] using e1
  obtain ⟨c,ca,e2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 6 (by decide) hw6 6 (by decide)
  have q3 : (rows.getD (base+3) []).take 6=row3 Y Z a b c := by
    change (rows.getD (base+3) []).take 6=
      (step 2 ((rows.getD (base+2) []).take 6) c.val).take 6 at e2
    simpa only [q2,row3] using e2
  obtain ⟨d,da,e3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 6 (by decide) hw6 6 (by decide)
  have q4 : (rows.getD (base+4) []).take 6=row4 Y Z a b c d := by
    change (rows.getD (base+4) []).take 6=
      (step 3 ((rows.getD (base+3) []).take 6) d.val).take 6 at e3
    simpa only [q3,row4] using e3
  obtain ⟨e,ea,e4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 6 (by decide) hw6 5 (by decide)
  have q5 : (rows.getD (base+5) []).take 5=row5 Y Z a b c d e := by
    change (rows.getD (base+5) []).take 5=
      (step 4 ((rows.getD (base+4) []).take 6) e.val).take 5 at e4
    simpa only [q4,row5] using e4
  have value0 : (rows.getD (base+0) []).getD 6 0=z := by
    have h := congrArg (fun q : List Nat => q.getD 6 0) hentry
    dsimp only at h
    rw [take_getD _ 7 6 (by decide)] at h
    exact h
  have len0 := (caps_head_data width rows hc (base+0) (by omega)).source_length
  have acut : highCarryAt (rows.getD (base+0) []) (scalarCarry (base+0)) 7=a.val := aa.symm
  have rec0 := highCarryAt_eq (rows.getD (base+0) []) (scalarCarry (base+0)) 6
    (by rw [len0]; omega)
  rw [value0,acut] at rec0
  have value1 : (rows.getD (base+1) []).getD 5 0=(row1 Y Z a).getD 5 0 := by
    have h := congrArg (fun q : List Nat => q.getD 5 0) q1
    dsimp only at h
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len1 := (caps_head_data width rows hc (base+1) (by omega)).source_length
  have bcut : highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 6=b.val := ba.symm
  have rec1 := highCarryAt_eq (rows.getD (base+1) []) (scalarCarry (base+1)) 5
    (by rw [len1]; omega)
  rw [value1,bcut] at rec1
  have value2 : (rows.getD (base+2) []).getD 5 0=(row2 Y Z a b).getD 5 0 := by
    have h := congrArg (fun q : List Nat => q.getD 5 0) q2
    dsimp only at h
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len2 := (caps_head_data width rows hc (base+2) (by omega)).source_length
  have ccut : highCarryAt (rows.getD (base+2) []) (scalarCarry (base+2)) 6=c.val := ca.symm
  have rec2 := highCarryAt_eq (rows.getD (base+2) []) (scalarCarry (base+2)) 5
    (by rw [len2]; omega)
  rw [value2,ccut] at rec2
  have value3 : (rows.getD (base+3) []).getD 5 0=(row3 Y Z a b c).getD 5 0 := by
    have h := congrArg (fun q : List Nat => q.getD 5 0) q3
    dsimp only at h
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len3 := (caps_head_data width rows hc (base+3) (by omega)).source_length
  have dcut : highCarryAt (rows.getD (base+3) []) (scalarCarry (base+3)) 6=d.val := da.symm
  have rec3 := highCarryAt_eq (rows.getD (base+3) []) (scalarCarry (base+3)) 5
    (by rw [len3]; omega)
  rw [value3,dcut] at rec3
  have value4 : (rows.getD (base+4) []).getD 5 0=(row4 Y Z a b c d).getD 5 0 := by
    have h := congrArg (fun q : List Nat => q.getD 5 0) q4
    dsimp only at h
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len4 := (caps_head_data width rows hc (base+4) (by omega)).source_length
  have ecut : highCarryAt (rows.getD (base+4) []) (scalarCarry (base+4)) 6=e.val := ea.symm
  have rec4 := highCarryAt_eq (rows.getD (base+4) []) (scalarCarry (base+4)) 5
    (by rw [len4]; omega)
  rw [value4,ecut] at rec4
  simp only [Nat.add_zero] at rec0
  rw [rec0,rec1,rec2,rec3,rec4] at cuts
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
