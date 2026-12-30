import P196.W20ScalarT240.Terminal21TripleFutureAlgebra
import P196.W20ScalarT240.Terminal21CarryOneActual
import P196.W20ScalarT240.Terminal25PairFutureActual
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

namespace W20ScalarT240.Terminal21TripleFuture
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_three_from_pair (q : List Nat) (hq : 3≤q.length) :
    q.take 3=q.take 2 ++ [q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

def ActualTripleProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  RowsProfile
    ((rows.getD (base+22) []).take 3)
    ((rows.getD (base+23) []).take 3)
    ((rows.getD (base+24) []).take 3)
    ((rows.getD (base+25) []).take 2)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2)
    ((rows.getD (base+21) []).getD 2 0)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 3)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3)

theorem caps_phase21_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    ActualTripleProfile rows base := by
  have hw : 3≤width := caps_width_three width rows hc
  obtain ⟨C,Ca,pair21,_pair22,_pair23,_pair24⟩ :=
    Terminal21CarryOne.caps_phase21_one_pair_profile width rows hc base hb
  have ports := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))
  let r : Nat := (rows.getD (base+21) []).getD 2 0
  have q21 : (rows.getD (base+21) []).take 3=[9,5+2*C.val,r] := by
    rw [take_three_from_pair _ (by rw [ports.1]; exact hw),pair21]
    rfl
  have rb : r≤18 := ports.2.2.1 r (List.mem_of_mem_take (by rw [q21]; simp))
  let R : Fin 19 := ⟨r,by omega⟩
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 3 (by decide) hw 3 (by decide)
  have q22 : (rows.getD (base+22) []).take 3=row22 C R a := by
    change (rows.getD (base+22) []).take 3=
      (step 21 ((rows.getD (base+21) []).take 3) a.val).take 3 at e21
    simpa only [q21,row22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 3 (by decide) hw 3 (by decide)
  have q23 : (rows.getD (base+23) []).take 3=row23 C R a b := by
    change (rows.getD (base+23) []).take 3=
      (step 22 ((rows.getD (base+22) []).take 3) b.val).take 3 at e22
    simpa only [q22,row23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 3 (by decide) hw 3 (by decide)
  have q24 : (rows.getD (base+24) []).take 3=row24 C R a b c := by
    change (rows.getD (base+24) []).take 3=
      (step 23 ((rows.getD (base+23) []).take 3) c.val).take 3 at e23
    simpa only [q23,row24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 3 (by decide) hw 2 (by decide)
  have q25 : (rows.getD (base+25) []).take 2=row25 C R a b c d := by
    change (rows.getD (base+25) []).take 2=
      (step 24 ((rows.getD (base+24) []).take 3) d.val).take 2 at e24
    simpa only [q24,row25] using e24
  have acut : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=a.val := aa.symm
  have ccut : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 3=c.val := ca.symm
  have dcut : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3=d.val := da.symm
  have Ccut : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=C.val := Ca.symm
  have rec21 := highCarryAt_eq (rows.getD (base+21) []) (scalarCarry (base+21)) 2
    (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  rw [acut] at rec21
  have gate21 : (R.val+a.val)/10=1 :=
    rec21.symm.trans (Terminal21CarryOne.caps_phase21_cut2_one width rows hc base hb)
  have value23 : (rows.getD (base+23) []).getD 2 0=(row23 C R a b).getD 2 0 := by
    have value := congrArg (fun q : List Nat => q.getD 2 0) q23
    dsimp only at value
    rw [take_getD _ 3 2 (by decide)] at value
    exact value
  have len23 := (caps_head_data width rows hc (base+23) (by omega)).source_length
  have rec23 := highCarryAt_eq (rows.getD (base+23) []) (scalarCarry (base+23)) 2
    (by rw [len23]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  rw [value23,ccut] at rec23
  have gate23 : ((row23 C R a b).getD 2 0+c.val)/10=C.val := rec23.symm.trans Ccut
  have later := Terminal25PairFuture.caps_phase25_pair_cover width rows hc base hb
  rw [q25] at later
  have result := certificate C R a b c d gate21 gate23 later
  simpa only [ActualTripleProfile,q22,q23,q24,q25,Ccut,acut,ccut,dcut] using result

theorem caps_phase23_cut2_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=0 := by
  exact (caps_phase21_triple_profile width rows hc base hb).1

theorem caps_phase25_pair_twelve
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+25) []).take 2=[8,12] := by
  exact (caps_phase21_triple_profile width rows hc base hb).2.2.2.2

#print axioms caps_phase21_triple_profile
#print axioms caps_phase23_cut2_zero
#print axioms caps_phase25_pair_twelve
end W20ScalarT240.Terminal21TripleFuture
