import P196.W20ScalarT240.Terminal13HighThirteenTransportAlgebra
import P196.W20ScalarT240.Terminal21TripleFutureActual

namespace W20ScalarT240.Terminal13HighThirteenTransport
open ColumnNormalization ActualPrefixForward ExceptionalPrefix Terminal76Boundary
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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have v : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  rw [take_getD q n i hi] at v
  exact v

theorem caps_phase21_eighteen_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (h21 : (rows.getD (base+21) []).take 4=[9,5,18,9])
    (hzero : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=0) :
    False := by
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 4 (by decide) hw 4 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4 := aa
  have azero : a.val=0 := acut.trans hzero
  have q22 : (rows.getD (base+22) []).take 4=final22 := by
    change (rows.getD (base+22) []).take 4=
      (step 21 ((rows.getD (base+21) []).take 4) a.val).take 4 at e21
    simpa only [h21,azero,final22] using e21
  obtain ⟨b,_ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 4 (by decide) hw 4 (by decide)
  have q23 : (rows.getD (base+23) []).take 4=final23 b := by
    change (rows.getD (base+23) []).take 4=
      (step 22 ((rows.getD (base+22) []).take 4) b.val).take 4 at e22
    simpa only [q22,final23] using e22
  obtain ⟨c,_ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 4 (by decide) hw 4 (by decide)
  have q24 : (rows.getD (base+24) []).take 4=final24 b c := by
    change (rows.getD (base+24) []).take 4=
      (step 23 ((rows.getD (base+23) []).take 4) c.val).take 4 at e23
    simpa only [q23,final24] using e23
  have v23 : (rows.getD (base+23) []).getD 2 0=9 := by
    have v := take_value _ _ 4 2 (by decide) q23
    rw [(final_rows b c).2.1] at v
    exact v
  have triple := Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb
  have zero24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3=0 := by
    rcases triple.2.2.2.1 with p | p | p
    · have v := take_value _ _ 3 2 (by decide) p.1
      change (rows.getD (base+23) []).getD 2 0=4 at v
      omega
    · have v := take_value _ _ 3 2 (by decide) p.1
      change (rows.getD (base+23) []).getD 2 0=8 at v
      omega
    · exact p.2.2.2
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (by omega))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4,
    Nat.lt_succ_of_le (ports24.2.2.2.2.1 4)⟩
  have rec24 := highCarryAt_eq (rows.getD (base+24) []) (scalarCarry (base+24))
    3 (by rw [ports24.1]; omega)
  have cut24 : ((final24 b c).getD 3 0+e.val)/10=0 := by
    rw [←q24,take_getD _ 4 3 (by decide)]
    exact rec24.symm.trans zero24
  exact final_no_zero_cut24 b c e cut24

theorem caps_phase17_10781218_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (h17 : (rows.getD (base+17) []).take 5=[10,7,8,12,18]) : False := by
  obtain ⟨a,_aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have q18 : (rows.getD (base+18) []).take 5=row18 a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [h17,row18] using e17
  obtain ⟨b,_ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have q19 : (rows.getD (base+19) []).take 5=row19 a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,_ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have q20 : (rows.getD (base+20) []).take 5=row20 a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,_da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have q21 : (rows.getD (base+21) []).take 4=row21 a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,row21] using e20
  have v21 : (rows.getD (base+21) []).getD 2 0=18 :=
    (take_value _ _ 4 2 (by decide) q21).trans
      (take_value _ _ 3 2 (by decide) (seventeen_eighteen_third a b c d))
  have triple := Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb
  have ent := triple.2.1
  rw [v21] at ent
  have zero21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 := by
    rcases ent with p | p | p | p | p | p <;> omega
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (by omega))
  let e : Fin 2 := ⟨highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4,
    Nat.lt_succ_of_le (ports21.2.2.2.2.1 4)⟩
  have rec21 := highCarryAt_eq (rows.getD (base+21) []) (scalarCarry (base+21))
    3 (by rw [ports21.1]; omega)
  have gate21 : ((row21 a b c d).getD 3 0+e.val)/10=0 := by
    rw [←q21,take_getD _ 4 3 (by decide)]
    exact rec21.symm.trans zero21
  have late := late_certificate a b c d e gate21
  have exact21 : (rows.getD (base+21) []).take 4=[9,5,18,9] :=
    q21.trans late.2.2.2.2.2.2
  exact caps_phase21_eighteen_nine_zero_excluded width rows hc base hb
    (by omega) exact21 late.2.2.1

#print axioms caps_phase21_eighteen_nine_zero_excluded
#print axioms caps_phase17_10781218_excluded
end W20ScalarT240.Terminal13HighThirteenTransport

