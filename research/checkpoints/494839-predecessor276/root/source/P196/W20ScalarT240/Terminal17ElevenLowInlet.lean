import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal21TripleFutureActual

namespace W20ScalarT240.Terminal17ElevenLowInlet
open ColumnNormalization ActualPrefixForward ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,8,11,v.val] a.val).take 5
def row19 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (row18 v a) b.val).take 5
def row20 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 v a b) c.val).take 5
def row21 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 v a b c) d.val).take 4

theorem blocked_trace : ∀ v : Fin 19, ∀ a b c d : Fin 2,
    8≤v.val → (v.val+a.val)/10=0 →
    (row21 v a b c d).take 3=[9,5,12] := by
  decide +kernel

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem caps_phase17_eleven_low_inlet_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (v : Nat) (h17 : (rows.getD (base+17) []).take 5=[10,7,8,11,v])
    (hv : 8≤v)
    (hzero : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=0) :
    False := by
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  have vb : v≤18 := ports17.2.2.1 v (List.mem_of_mem_take (by rw [h17]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  have value17 : (rows.getD (base+17) []).getD 4 0=v :=
    take_value _ _ 5 4 (by decide) h17
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := aa
  have rec17 := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17))
    4 (by rw [ports17.1]; omega)
  rw [value17,←acut] at rec17
  have gate17 : (V.val+a.val)/10=0 := rec17.symm.trans hzero
  have q18 : (rows.getD (base+18) []).take 5=row18 V a := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [h17,row18] using e17
  obtain ⟨b,_ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have q19 : (rows.getD (base+19) []).take 5=row19 V a b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,_ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have q20 : (rows.getD (base+20) []).take 5=row20 V a b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,_da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have q21 : (rows.getD (base+21) []).take 4=row21 V a b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,row21] using e20
  have value21 : (rows.getD (base+21) []).getD 2 0=12 :=
    (take_value _ _ 4 2 (by decide) q21).trans
      (take_value _ _ 3 2 (by decide) (blocked_trace V a b c d hv gate17))
  have entry := (Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb).2.1
  rw [value21] at entry
  rcases entry with p | p | p | p | p | p <;> omega

#print axioms blocked_trace
#print axioms caps_phase17_eleven_low_inlet_excluded
end W20ScalarT240.Terminal17ElevenLowInlet
