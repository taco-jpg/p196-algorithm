import P196.W20ScalarT240.Terminal5ThreeNineFifthAlgebra
import P196.W20ScalarT240.Terminal5ThreeNineForcedProfile

namespace W20ScalarT240.Terminal5ThreeNineFifth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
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

theorem caps_phase5_71039_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (n : Nat) (hentry : (rows.getD (base+5) []).take 5=[7,10,3,9,n]) :
    n=9 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by
  have hw4 : 4≤width := by omega
  have entry4 : (rows.getD (base+5) []).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  obtain ⟨cut5,cut6,cut7,cut9,_rest⟩ :=
    Terminal5ThreeNineForcedProfile.caps_phase5_71039_forced_profile
      width rows hc base hb hw4 entry4
  have ports := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have nb : n≤18 := ports.2.2.1 n (List.mem_of_mem_take (by rw [hentry]; simp))
  let N : Fin 19 := ⟨n,by omega⟩
  obtain ⟨a,aa,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 5 (by decide) hw 5 (by decide)
  have q6 : (rows.getD (base+6) []).take 5=row6 N a := by
    change (rows.getD (base+6) []).take 5=
      (step 5 ((rows.getD (base+5) []).take 5) a.val).take 5 at e5
    simpa only [hentry,row6] using e5
  obtain ⟨b,ba,e6⟩ := caps_forward_prefix width rows hc base hb
    6 (by decide) 5 (by decide) hw 5 (by decide)
  have q7 : (rows.getD (base+7) []).take 5=row7 N a b := by
    change (rows.getD (base+7) []).take 5=
      (step 6 ((rows.getD (base+6) []).take 5) b.val).take 5 at e6
    simpa only [q6,row7] using e6
  obtain ⟨c,ca,e7⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 5 (by decide) hw 5 (by decide)
  have q8 : (rows.getD (base+8) []).take 5=row8 N a b c := by
    change (rows.getD (base+8) []).take 5=
      (step 7 ((rows.getD (base+7) []).take 5) c.val).take 5 at e7
    simpa only [q7,row8] using e7
  obtain ⟨d,da,e8⟩ := caps_forward_prefix width rows hc base hb
    8 (by decide) 5 (by decide) hw 4 (by decide)
  have q9 : (rows.getD (base+9) []).take 4=row9 N a b c d := by
    change (rows.getD (base+9) []).take 4=
      (step 8 ((rows.getD (base+8) []).take 5) d.val).take 4 at e8
    simpa only [q8,row9] using e8
  obtain ⟨e,ea,_e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 4 (by decide) hw4 4 (by decide)
  have value5 : (rows.getD (base+5) []).getD 4 0=n := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) hentry
    dsimp only at h
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len5 := (caps_head_data width rows hc (base+5) (by omega)).source_length
  have acut : highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 5=a.val := aa.symm
  have rec5 := highCarryAt_eq (rows.getD (base+5) []) (scalarCarry (base+5)) 4
    (by rw [len5]; omega)
  rw [value5,acut] at rec5
  have gate5 : (n+a.val)/10=1 := rec5.symm.trans cut5
  have value6 : (rows.getD (base+6) []).getD 4 0=(row6 N a).getD 4 0 := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) q6
    dsimp only at h
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len6 := (caps_head_data width rows hc (base+6) (by omega)).source_length
  have bcut : highCarryAt (rows.getD (base+6) []) (scalarCarry (base+6)) 5=b.val := ba.symm
  have rec6 := highCarryAt_eq (rows.getD (base+6) []) (scalarCarry (base+6)) 4
    (by rw [len6]; omega)
  rw [value6,bcut] at rec6
  have gate6 : ((row6 N a).getD 4 0+b.val)/10=0 := rec6.symm.trans cut6
  have value7 : (rows.getD (base+7) []).getD 4 0=(row7 N a b).getD 4 0 := by
    have h := congrArg (fun q : List Nat => q.getD 4 0) q7
    dsimp only at h
    rw [take_getD _ 5 4 (by decide)] at h
    exact h
  have len7 := (caps_head_data width rows hc (base+7) (by omega)).source_length
  have ccut : highCarryAt (rows.getD (base+7) []) (scalarCarry (base+7)) 5=c.val := ca.symm
  have rec7 := highCarryAt_eq (rows.getD (base+7) []) (scalarCarry (base+7)) 4
    (by rw [len7]; omega)
  rw [value7,ccut] at rec7
  have gate7 : ((row7 N a b).getD 4 0+c.val)/10=1 := rec7.symm.trans cut7
  have value9 : (rows.getD (base+9) []).getD 3 0=(row9 N a b c d).getD 3 0 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q9
    dsimp only at h
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len9 := (caps_head_data width rows hc (base+9) (by omega)).source_length
  have ecut : highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 4=e.val := ea.symm
  have rec9 := highCarryAt_eq (rows.getD (base+9) []) (scalarCarry (base+9)) 3
    (by rw [len9]; omega)
  rw [value9,ecut] at rec9
  have gate9 : ((row9 N a b c d).getD 3 0+e.val)/10=1 := rec9.symm.trans cut9
  exact fifth_certificate N a b c d e gate5 gate6 gate7 gate9

#print axioms caps_phase5_71039_fifth_profile
end W20ScalarT240.Terminal5ThreeNineFifth
