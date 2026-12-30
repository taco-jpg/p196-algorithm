import P196.W20ScalarT240.Terminal21ThirteenHighAlgebra
import P196.W20ScalarT240.Terminal21TripleFutureActual
import P196.W20ScalarT240.Terminal25TripleFutureActual

/-! Original-caps specialization. Every cut belongs to its displayed actual row.
The phase21 and phase25 suppliers discharge all certificate gates internally. -/
namespace W20ScalarT240.Terminal21ThirteenHigh
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_four_from_three (q : List Nat) (hq : 4≤q.length) :
    q.take 4=q.take 3 ++ [q.getD 3 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs =>
        cases zs with
        | nil => simp at hq
        | cons w ws => rfl

theorem caps_phase21_thirteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+21) []).take 3=[9,5,13])
    (hhigh : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=1) :
    False := by
  have triple := Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb
  have third21 : (rows.getD (base+21) []).getD 2 0=13 := by
    have h : ((rows.getD (base+21) []).take 3).getD 2 0=13 :=
      congrArg (fun q : List Nat => q.getD 2 0) hentry
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have cut21 := hhigh
  have q22three : (rows.getD (base+22) []).take 3=[18,11,7] := by
    simpa only [third21,cut21] using triple.2.2.1
  obtain ⟨shortBit,_shortCut,shortEdge⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 3 (by decide) (by omega) 3 (by decide)
  have q23three : (rows.getD (base+23) []).take 3=[16,11,9] := by
    change (rows.getD (base+23) []).take 3=
      (step 22 ((rows.getD (base+22) []).take 3) shortBit.val).take 3 at shortEdge
    rw [q22three,step22_seven shortBit] at shortEdge
    exact shortEdge
  have cuts :
      highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 3=0 ∧
      highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3=0 := by
    rcases triple.2.2.2.1 with p | p | p
    · have bad := q23three.symm.trans p.1
      simp at bad
    · have bad := q23three.symm.trans p.1
      simp at bad
    · exact ⟨p.2.1,p.2.2.2⟩
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))
  let v : Nat := (rows.getD (base+21) []).getD 3 0
  have q21 : (rows.getD (base+21) []).take 4=[9,5,13,v] := by
    rw [take_four_from_three _ (by rw [ports21.1]; exact hw),hentry]
    rfl
  have vb : v≤18 := ports21.2.2.1 v
    (List.mem_of_mem_take (by rw [q21]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) [])
      (scalarCarry (base+21)) 4 := aa
  have q22 : (rows.getD (base+22) []).take 4=row22 V a := by
    change (rows.getD (base+22) []).take 4=
      (step 21 ((rows.getD (base+21) []).take 4) a.val).take 4 at e21
    simpa only [q21,row22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 4 (by decide) hw 4 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 4 := ba
  have q23 : (rows.getD (base+23) []).take 4=row23 V a b := by
    change (rows.getD (base+23) []).take 4=
      (step 22 ((rows.getD (base+22) []).take 4) b.val).take 4 at e22
    simpa only [q22,row23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 4 (by decide) hw 4 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) [])
      (scalarCarry (base+23)) 4 := ca
  have q24 : (rows.getD (base+24) []).take 4=row24 V a b c := by
    change (rows.getD (base+24) []).take 4=
      (step 23 ((rows.getD (base+23) []).take 4) c.val).take 4 at e23
    simpa only [q23,row24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 4 (by decide) hw 3 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) [])
      (scalarCarry (base+24)) 4 := da
  have q25 : (rows.getD (base+25) []).take 3=row25 V a b c d := by
    change (rows.getD (base+25) []).take 3=
      (step 24 ((rows.getD (base+24) []).take 4) d.val).take 3 at e24
    simpa only [q24,row25] using e24
  have rec21 := highCarryAt_eq (rows.getD (base+21) [])
    (scalarCarry (base+21)) 3 (by rw [ports21.1]; omega)
  rw [←acut] at rec21
  have gate21 : (V.val+a.val)/10=1 := rec21.symm.trans cut21
  have value23 : (rows.getD (base+23) []).getD 3 0=(row23 V a b).getD 3 0 := by
    have h : ((rows.getD (base+23) []).take 4).getD 3 0=
        (row23 V a b).getD 3 0 :=
      congrArg (fun q : List Nat => q.getD 3 0) q23
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len23 := (edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (by omega))).1
  have rec23 := highCarryAt_eq (rows.getD (base+23) [])
    (scalarCarry (base+23)) 3 (by rw [len23]; omega)
  rw [value23,←ccut] at rec23
  have gate23 : ((row23 V a b).getD 3 0+c.val)/10=0 := rec23.symm.trans cuts.1
  have value24 : (rows.getD (base+24) []).getD 3 0=(row24 V a b c).getD 3 0 := by
    have h : ((rows.getD (base+24) []).take 4).getD 3 0=
        (row24 V a b c).getD 3 0 :=
      congrArg (fun q : List Nat => q.getD 3 0) q24
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len24 := (edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (by omega))).1
  have rec24 := highCarryAt_eq (rows.getD (base+24) [])
    (scalarCarry (base+24)) 3 (by rw [len24]; omega)
  rw [value24,←dcut] at rec24
  have gate24 : ((row24 V a b c).getD 3 0+d.val)/10=0 := rec24.symm.trans cuts.2
  have value25 : (rows.getD (base+25) []).getD 2 0=(row25 V a b c d).getD 2 0 := by
    have h : ((rows.getD (base+25) []).take 3).getD 2 0=
        (row25 V a b c d).getD 2 0 :=
      congrArg (fun q : List Nat => q.getD 2 0) q25
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have gate25 := Terminal25TripleFuture.caps_phase25_third_cover width rows hc base hb
  rw [value25] at gate25
  exact blocked_trace V a b c d gate21 gate23 gate24 gate25

#print axioms caps_phase21_thirteen_high_excluded
end W20ScalarT240.Terminal21ThirteenHigh
