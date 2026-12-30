import P196.W20ScalarT240.Terminal13HighThirteenTransportAlgebra
import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.Terminal11LowWidthBoundary

namespace W20ScalarT240.Terminal13HighThirteenTransport
open ColumnNormalization ActualPrefixForward ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) : base+s<240 := by
  omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_six_from_five (q : List Nat) (hq : 6≤q.length) :
    q.take 6=q.take 5 ++ [q.getD 5 0] := by
  cases q with
  | nil => simp at hq
  | cons a q =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        cases q with
        | nil => simp at hq
        | cons d q =>
          cases q with
          | nil => simp at hq
          | cons e q =>
            cases q with
            | nil => simp at hq
            | cons f q => rfl

private theorem thirteen_profile_cuts
    (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (profile : Terminal13LowFifth.Profile k v a b c d e q14 q15 q16 q17)
    (hv : v=13) : a=0 ∧ c=0 ∧ d=0 := by
  rcases profile with p | p | p | p | p | p | p | p |
    p | p | p | p | p | p | p | p <;> omega

theorem caps_low11_thirteen_phase17_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hthirteen : (rows.getD (base+13) []).getD 4 0=13) :
    (rows.getD (base+17) []).take 5=[10,7,8,12,18] := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  obtain ⟨k,v,a5,b5,c5,d5,e4,_kc,vv,a5cut,_b5cut,c5cut,d5cut,_e4cut,q13five,profile⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (Nat.le_trans (by decide) hw) k11 hentry
  have v13 : v.val=13 := vv.trans hthirteen
  have zeros := thirteen_profile_cuts k.val v.val a5.val b5.val c5.val d5.val e4.val
    _ _ _ _ profile v13
  have h13zero : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5=0 :=
    a5cut.symm.trans zeros.1
  have h15zero : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=0 :=
    c5cut.symm.trans zeros.2.1
  have h16zero : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 5=0 :=
    d5cut.symm.trans zeros.2.2
  rw [v13] at q13five
  have ports13 := edge_ports width (base+13) _ _
    (actual_edge width rows hc (base+13) (phase_lt base 13 hb (by decide)))
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (phase_lt base 15 hb (by decide)))
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide)))
  let z := (rows.getD (base+13) []).getD 5 0
  have q13 : (rows.getD (base+13) []).take 6=[8,6,6,8,13,z] := by
    simpa only [q13five] using
      (take_six_from_five (rows.getD (base+13) []) (by rw [ports13.1]; exact hw))
  have zb : z≤18 := ports13.2.2.1 z
    (List.mem_of_mem_take (by rw [q13]; simp))
  let Z : Fin 19 := ⟨z,Nat.lt_succ_of_le zb⟩
  obtain ⟨a,aa,e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6 := aa
  have q14 : (rows.getD (base+14) []).take 6=row14 Z a := by
    change (rows.getD (base+14) []).take 6=
      (step 13 ((rows.getD (base+13) []).take 6) a.val).take 6 at e13
    simpa only [q13,row14] using e13
  obtain ⟨b,_ba,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  have q15 : (rows.getD (base+15) []).take 6=row15 Z a b := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) b.val).take 6 at e14
    simpa only [q14,row15] using e14
  obtain ⟨c,ca,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6 := ca
  have q16 : (rows.getD (base+16) []).take 6=row16 Z a b c := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) c.val).take 6 at e15
    simpa only [q15,row16] using e15
  obtain ⟨d,da,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 6 := da
  have q17 : (rows.getD (base+17) []).take 5=row17 Z a b c d := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) d.val).take 5 at e16
    simpa only [q16,row17] using e16
  have rec13 := highCarryAt_eq (rows.getD (base+13) [])
    (scalarCarry (base+13)) 5
    (by rw [ports13.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  rw [←acut] at rec13
  have cut13 : (Z.val+a.val)/10=0 := rec13.symm.trans h13zero
  have rec15 := highCarryAt_eq (rows.getD (base+15) [])
    (scalarCarry (base+15)) 5
    (by rw [ports15.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  rw [←ccut] at rec15
  have cut15 : ((row15 Z a b).getD 5 0+c.val)/10=0 := by
    rw [←q15,take_getD _ 6 5 (by decide)]
    exact rec15.symm.trans h15zero
  have rec16 := highCarryAt_eq (rows.getD (base+16) [])
    (scalarCarry (base+16)) 5
    (by rw [ports16.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  rw [←dcut] at rec16
  have cut16 : ((row16 Z a b c).getD 5 0+d.val)/10=0 := by
    rw [←q16,take_getD _ 6 5 (by decide)]
    exact rec16.symm.trans h16zero
  have result := early_certificate Z a b c d cut13 cut15 cut16
  exact q17.trans result.2.2.2.2.1

#print axioms caps_low11_thirteen_phase17_prefix
end W20ScalarT240.Terminal13HighThirteenTransport
