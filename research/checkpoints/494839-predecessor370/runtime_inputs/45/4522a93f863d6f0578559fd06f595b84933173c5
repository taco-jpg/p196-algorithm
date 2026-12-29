import P196.W20ScalarT240.Terminal10ZeroPairAlgebra
import P196.W20ScalarT240.Terminal10ZeroNineTrap
import P196.W20ScalarT240.Terminal11OneTwoNineExcluded

namespace W20ScalarT240.Terminal10ZeroPair
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem extend_pair (q : List Nat) (a b : Nat)
    (hp : q.take 2=[a,b]) (hl : 3≤q.length) :
    q.take 3=[a,b,q.getD 2 0] := by
  cases q with
  | nil => simp at hl
  | cons x xs =>
    cases xs with
    | nil => simp at hl
    | cons y ys =>
      cases ys with
      | nil => simp at hl
      | cons z zs => simp_all

theorem caps_phase10_110_pair_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+10) []).take 2=[11,0]) : False := by
  have ports := edge_ports width (base+10) _ _
    (actual_edge width rows hc (base+10) (by omega))
  have triple := extend_pair _ 11 0 hentry (by rw [ports.1]; exact hw)
  let u := (rows.getD (base+10) []).getD 2 0
  have ub : u<19 := by
    have h := ports.2.2.1 u (List.mem_of_mem_take (by rw [triple]; simp [u]))
    omega
  obtain ⟨c,_ca,e10⟩ := caps_forward_prefix width rows hc base hb
    10 (by decide) 3 (by decide) hw 3 (by decide)
  have q11 : (rows.getD (base+11) []).take 3=[1,2,u%10+(u+c.val)/10] := by
    change (rows.getD (base+11) []).take 3=
      (step 10 ((rows.getD (base+10) []).take 3) c.val).take 3 at e10
    rw [triple,zero_pair_step ⟨u,ub⟩ c] at e10
    exact e10
  have lower := Terminal11OneTwoNineExcluded.caps_phase11_12_third_at_least_ten
    width rows hc base hb hw (u%10+(u+c.val)/10) q11
  have nine : u=9 := (zero_pair_gate ⟨u,ub⟩ c lower).1
  have actual : (rows.getD (base+10) []).take 3=[11,0,9] := by
    change (rows.getD (base+10) []).take 3=[11,0,u] at triple
    simpa only [nine] using triple
  exact Terminal10ZeroNineTrap.caps_phase10_1109_excluded
    width rows hc base hb hw actual

#print axioms caps_phase10_110_pair_excluded
end W20ScalarT240.Terminal10ZeroPair
