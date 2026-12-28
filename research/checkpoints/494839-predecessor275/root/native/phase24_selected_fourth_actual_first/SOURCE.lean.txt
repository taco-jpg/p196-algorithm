import P196.W20ScalarT240.Terminal24SelectedFourthAlgebra
import P196.W20ScalarT240.Terminal21SelectedFutureActual
import P196.W20ScalarT240.Terminal25TripleFutureActual
import P196.W20ScalarT240.Terminal11LowWidthBoundary

namespace W20ScalarT240.Terminal24SelectedFourth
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

private theorem take_four (q : List Nat) (hq : 4≤q.length) :
    q.take 4=q.take 3 ++ [q.getD 3 0] := by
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
        | cons d q => rfl

def ActualLinkProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  LinkProfile
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 3)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3)
    ((rows.getD (base+24) []).getD 3 0)
    ((rows.getD (base+25) []).getD 2 0)
    (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 3)
    ((rows.getD (base+29) []).getD 1 0)
    (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2)

theorem caps_low11_high13_phase24_link
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    ActualLinkProfile rows base := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  have future := Terminal21SelectedFuture.caps_low11_high13_future
    width rows hc base hb (by omega) k11 hentry h13one
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (by omega))
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (by omega))
  let c23 := highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 3
  let d24 := highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 3
  have cb : c23≤1 := ports23.2.2.2.2.1 3
  have db : d24≤1 := ports24.2.2.2.2.1 3
  let C : Fin 2 := ⟨c23,by omega⟩
  let D : Fin 2 := ⟨d24,by omega⟩
  let v := (rows.getD (base+24) []).getD 3 0
  have q24four : (rows.getD (base+24) []).take 4=
      (rows.getD (base+24) []).take 3 ++ [v] :=
    take_four _ (by rw [ports24.1]; omega)
  have vb : v≤18 := ports24.2.2.1 v
    (List.mem_of_mem_take (by rw [q24four]; simp))
  let V : Fin 19 := ⟨v,by omega⟩
  obtain ⟨a,aa,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 4 (by decide) (by omega) 3 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4 := aa
  change (rows.getD (base+25) []).take 3=
    (step 24 ((rows.getD (base+24) []).take 4) a.val).take 3 at e24
  have edge24 : (rows.getD (base+25) []).getD 2 0=
      ((step 24 ((rows.getD (base+24) []).take 3 ++ [V.val]) a.val).take 3).getD 2 0 := by
    have value : ((rows.getD (base+25) []).take 3).getD 2 0=
        ((step 24 ((rows.getD (base+24) []).take 4) a.val).take 3).getD 2 0 :=
      congrArg (fun q : List Nat => q.getD 2 0) e24
    rw [take_getD _ 3 2 (by decide),q24four] at value
    exact value
  have rec24 := highCarryAt_eq (rows.getD (base+24) [])
    (scalarCarry (base+24)) 3 (by rw [ports24.1]; omega)
  rw [←acut] at rec24
  have cut : (V.val+a.val)/10=D.val := rec24.symm
  have entry := Terminal25TripleFuture.caps_phase25_third_cut29_profile width rows hc base hb
  exact selected_phase24_link _ _ C D _ _ _ _ future V a _ _ _ _ cut entry edge24

#print axioms caps_low11_high13_phase24_link
end W20ScalarT240.Terminal24SelectedFourth
