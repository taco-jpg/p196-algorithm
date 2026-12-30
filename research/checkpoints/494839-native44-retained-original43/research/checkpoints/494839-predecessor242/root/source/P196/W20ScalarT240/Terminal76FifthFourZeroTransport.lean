import P196.W20ScalarT240.Terminal76FifthFourZeroAlgebra
import P196.W20ScalarT240.LatePrefixBoundary
import P196.W20ScalarT240.LatePrefixTransport
import P196.W20ScalarT240.ColumnNormalization

/-! The exact same-row late transport after120440, conditional on the existing return cut. -/
namespace W20ScalarT240.Terminal76FifthFourZero
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  induction q generalizing n i with
  | nil => simp
  | cons x q ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases i with
          | zero => rfl
          | succ i =>
              change (q.take n).getD i 0=q.getD i 0
              exact ih n i (by omega)

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n++[q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons x q ih =>
      cases n with
      | zero => rfl
      | succ n =>
          have hn' : n<q.length := by
            simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn
          change x :: q.take (n+1)=x :: (q.take n++[q.getD n 0])
          exact congrArg (List.cons x) (ih n hn')

theorem caps_phase76_120440_cut_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,0])
    (hrequired : highCarryAt (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4=0) :
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 := by
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 6
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5
  let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5
  let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 6 (by decide) hw
  have e77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 5 (by decide) (by omega)
  have e78 := caps_late_partial_edge width rows hc base hb
    78 (by decide) (by decide) 5 (by decide) (by omega)
  have f76 := partial_edge_forward 76 _ _ a e76
  have f77 := partial_edge_forward 77 _ _ b e77
  have f78 := partial_edge_forward 78 _ _ c e78
  have q77 : (rows.getD (base+77) []).take 5=
      step 76 ((rows.getD (base+76) []).take 6) a := f76.2
  have q78 : (rows.getD (base+78) []).take 5=
      step 77 ((rows.getD (base+77) []).take 5) b := f77.2
  have q79 : (rows.getD (base+79) []).take 5=
      [8,11,12,15,(9+b)%10+6+(8+b+c)/10] := by
    have h := f78.2
    change (rows.getD (base+79) []).take 5=
      step 78 ((rows.getD (base+78) []).take 5) c at h
    rw [q78,q77,hentry,zero_return_steps a b c f76.1 f77.1 f78.1] at h
    exact h
  have fifth : ((rows.getD (base+79) []).take 5).getD 4 0=
      (9+b)%10+6+(8+b+c)/10 :=
    congrArg (fun q : List Nat => q.getD 4 0) q79
  rw [take_getD _ 5 4 (by decide)] at fifth
  have e79 := LatePrefixBoundary.caps_phase79_partial_edge
    width rows hc base hb 5 (by decide) (by omega)
  have be : e≤1 := (partial_edge_forward 79 _ _ e e79).1
  have len79 := (caps_head_data width rows hc (base+79) (by omega)).source_length
  have rec4 : 0=((9+b)%10+6+(8+b+c)/10+e)/10 := by
    have h : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 4=
        ((rows.getD (base+79) []).getD 4 0+e)/10 :=
      highCarryAt_eq (rows.getD (base+79) []) (scalarCarry (base+79)) 4 (by omega)
    rw [fifth,hrequired] at h
    exact h
  exact zero_return_gate b c e f77.1 f78.1 be rec4

theorem caps_phase76_120440_next_of_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 6=[1,2,0,4,4,0])
    (hrequired : highCarryAt (rows.getD (base+79) [])
      (scalarCarry (base+79)) 4=0) :
    ((rows.getD (base+76) []).getD 6 0=9 ∨
      (rows.getD (base+76) []).getD 6 0=18) ∧
    highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1 := by
  have cut := caps_phase76_120440_cut_of_return width rows hc base hb (by omega)
    hentry hrequired
  let v := (rows.getD (base+76) []).getD 6 0
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6
  have len76 := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have entry7 : (rows.getD (base+76) []).take 7=[1,2,0,4,4,0,v] := by
    have h := take_succ_getD (rows.getD (base+76) []) 6 (by omega)
    rw [hentry] at h
    exact h
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 7 (by decide) hw
  have e77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 6 (by decide) (by omega)
  have f76 := partial_edge_forward 76 _ _ a e76
  have f77 := partial_edge_forward 77 _ _ b e77
  have source76 := e76
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at source76
  rcases source76 with ⟨⟨⟨⟨⟨⟨_,_⟩,bound76⟩,_⟩,_⟩,_⟩,_⟩
  have vb : v≤18 := by
    have member : v∈(rows.getD (base+76) []).take 7 := by
      rw [entry7]
      simp
    exact of_decide_eq_true (List.all_eq_true.mp bound76 v member)
  have q77 : (rows.getD (base+77) []).take 6=[3,2,4,8,4,v%10+(v+a)/10] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 6=
      step 76 ((rows.getD (base+76) []).take 7) a at h
    rw [entry7,zero_seventh_step76 v a vb f76.1] at h
    exact h
  have sixth : ((rows.getD (base+77) []).take 6).getD 5 0=v%10+(v+a)/10 :=
    congrArg (fun q : List Nat => q.getD 5 0) q77
  rw [take_getD _ 6 5 (by decide)] at sixth
  have len77 := (caps_head_data width rows hc (base+77) (by omega)).source_length
  have rec77 : 1=(v%10+(v+a)/10+b)/10 := by
    have h : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=
        ((rows.getD (base+77) []).getD 5 0+b)/10 :=
      highCarryAt_eq (rows.getD (base+77) []) (scalarCarry (base+77)) 5 (by omega)
    rw [sixth,cut] at h
    exact h
  exact ⟨zero_seventh_gate v a b vb f76.1 f77.1 rec77,cut⟩

#print axioms caps_phase76_120440_cut_of_return
#print axioms caps_phase76_120440_next_of_return
end W20ScalarT240.Terminal76FifthFourZero
