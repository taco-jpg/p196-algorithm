import P196.W20ScalarT240.Terminal21SelectedFutureAlgebra
import P196.W20ScalarT240.Terminal13LowFifthFuture

namespace W20ScalarT240.Terminal21SelectedFuture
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

def ActualSelectedFuture (rows : List (List Nat)) (base : Nat) : Prop :=
  FutureProfile
    ((rows.getD (base+21) []).getD 2 0)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 3)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3)
    ((rows.getD (base+22) []).take 3) ((rows.getD (base+23) []).take 3)
    ((rows.getD (base+24) []).take 3) ((rows.getD (base+25) []).take 2)

theorem caps_low11_high13_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ActualSelectedFuture rows base := by
  have selected := Terminal13LowFifthFuture.caps_low11_high13_selected
    width rows hc base hb hw k11 hentry h13one
  have rowsProfile := Terminal21TripleFuture.caps_phase21_triple_profile width rows hc base hb
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (by omega))
  have c19b := ports19.2.2.2.2.1 4
  have e21b : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3≤1 := by
    rcases rowsProfile.2.1 with p | p | p | p | p | p <;> omega
  have entry := selected_entry _ _ _ _ _ _ _ _ selected c19b e21b
  rw [take_getD _ 3 2 (by decide)] at entry
  obtain ⟨b,_ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 3 (by decide) (by omega) 3 (by decide)
  change (rows.getD (base+23) []).take 3=
    (step 22 ((rows.getD (base+22) []).take 3) b.val).take 3 at e22
  have bb : b.val≤1 := by have h := b.isLt; omega
  exact entry_future _ _ b.val _ _ _ _ _ _ _ entry rowsProfile bb e22

#print axioms caps_low11_high13_future
end W20ScalarT240.Terminal21SelectedFuture
