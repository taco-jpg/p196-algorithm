import P196.W20ScalarT240.Terminal76FourZeroNineAlgebra
import P196.W20ScalarT240.LatePrefixBoundary
import P196.W20ScalarT240.LatePrefixTransport
import P196.W20ScalarT240.ColumnNormalization

/-! Actual following cuts and eighth range, with the three required cuts explicit. -/
namespace W20ScalarT240.Terminal76FourZeroNine
open ColumnNormalization ExceptionalPrefix ActualPrefixForward LatePrefixTransport
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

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

theorem caps_phase76_1204409_return_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,4,0,9])
    (h77 : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1)
    (h78 : highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5=0)
    (h79 : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=1) :
    ReturnSixthProfile
      (highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7)
      (highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6)
      (highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 6)
      (highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 6)
      ((rows.getD (base+78) []).getD 5 0)
      ((rows.getD (base+79) []).getD 5 0)
      ((rows.getD ((base+80)%240) []).getD 5 0) ∧
    (rows.getD ((base+80)%240) []).take 6=
      [17,3,6,11,14,(rows.getD ((base+80)%240) []).getD 5 0] := by
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 6
  let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 6
  let e := highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 6
  let x := (9+a)%10+(9+a+b)%10
  let z := (x+1)%10+(9+(x+c)/10)%10
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 7 (by decide) hw
  have e77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 6 (by decide) (by omega)
  have e78 := caps_late_partial_edge width rows hc base hb
    78 (by decide) (by decide) 6 (by decide) (by omega)
  have e79 := LatePrefixBoundary.caps_phase79_partial_edge width rows hc base hb
    6 (by decide) (by omega)
  have f76 := partial_edge_forward 76 _ _ a e76
  have f77 := partial_edge_forward 77 _ _ b e77
  have f78 := partial_edge_forward 78 _ _ c e78
  have f79 := partial_edge_forward 79 _ _ e e79
  have q77 : (rows.getD (base+77) []).take 6=[3,2,4,8,4,9+a] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 6=
      step 76 ((rows.getD (base+76) []).take 7) a at h
    rw [hentry,nine_step76 a f76.1] at h
    exact h
  have value77 : (rows.getD (base+77) []).getD 5 0=9+a := by
    have h : ((rows.getD (base+77) []).take 6).getD 5 0=9+a :=
      congrArg (fun q : List Nat => q.getD 5 0) q77
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len77 := (caps_head_data width rows hc (base+77) (by omega)).source_length
  have cut77 : 1=(9+a+b)/10 := by
    have h := highCarryAt_eq (rows.getD (base+77) []) (scalarCarry (base+77)) 5 (by omega)
    change highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=
      ((rows.getD (base+77) []).getD 5 0+b)/10 at h
    rw [h77,value77] at h
    exact h
  have q78 : (rows.getD (base+78) []).take 6=[7,4,8,16,9,x] := by
    have h := f77.2
    change (rows.getD (base+78) []).take 6=
      step 77 ((rows.getD (base+77) []).take 6) b at h
    rw [q77,nine_step77 a b f76.1 f77.1 cut77] at h
    exact h
  have xv : x=0 ∨ x=1 ∨ x=9 := nine_sixth_values a b f76.1 f77.1 cut77
  have q79 : (rows.getD (base+79) []).take 6=[8,11,12,15,6+(x+c)/10,z] := by
    have h := f78.2
    change (rows.getD (base+79) []).take 6=
      step 78 ((rows.getD (base+78) []).take 6) c at h
    rw [q78,nine_step78 x c xv f78.1] at h
    exact h
  have value78 : (rows.getD (base+78) []).getD 5 0=x := by
    have h : ((rows.getD (base+78) []).take 6).getD 5 0=x :=
      congrArg (fun q : List Nat => q.getD 5 0) q78
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have value79 : (rows.getD (base+79) []).getD 5 0=z := by
    have h : ((rows.getD (base+79) []).take 6).getD 5 0=z :=
      congrArg (fun q : List Nat => q.getD 5 0) q79
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have len78 := (caps_head_data width rows hc (base+78) (by omega)).source_length
  have cut78 : 0=(x+c)/10 := by
    have h := highCarryAt_eq (rows.getD (base+78) []) (scalarCarry (base+78)) 5 (by omega)
    change highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5=
      ((rows.getD (base+78) []).getD 5 0+c)/10 at h
    rw [h78,value78] at h
    exact h
  have len79 := (caps_head_data width rows hc (base+79) (by omega)).source_length
  have cut79 : 1=(z+e)/10 := by
    have h := highCarryAt_eq (rows.getD (base+79) []) (scalarCarry (base+79)) 5 (by omega)
    change highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=
      ((rows.getD (base+79) []).getD 5 0+e)/10 at h
    rw [h79,value79] at h
    exact h
  have quotient : (x+c)/10=0 := cut78.symm
  have zv : z=9 ∨ z=10 ∨ z=11 := by
    rcases xv with x0 | x1 | x9
    · have z10 : z=10 := by dsimp only [z]; omega
      exact Or.inr (Or.inl z10)
    · have z11 : z=11 := by dsimp only [z]; omega
      exact Or.inr (Or.inr z11)
    · have z9 : z=9 := by dsimp only [z]; omega
      exact Or.inl z9
  have q80 : (rows.getD ((base+80)%240) []).take 6=
      [17,3,6,11,14,z%10+(z+e)%10] := by
    have h := f79.2
    change (rows.getD ((base+80)%240) []).take 6=
      step 79 ((rows.getD (base+79) []).take 6) e at h
    rw [q79,quotient,Nat.add_zero,nine_step79 z e zv f79.1 cut79] at h
    exact h
  have value80 : (rows.getD ((base+80)%240) []).getD 5 0=z%10+(z+e)%10 := by
    have h : ((rows.getD ((base+80)%240) []).take 6).getD 5 0=z%10+(z+e)%10 :=
      congrArg (fun q : List Nat => q.getD 5 0) q80
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have profile := nine_return_profile a b c e x z
    ((rows.getD ((base+80)%240) []).getD 5 0)
    f76.1 f77.1 f78.1 f79.1 cut77 rfl cut78 rfl cut79 value80
  rw [←value80] at q80
  refine ⟨?_,q80⟩
  simpa only [value78,value79] using profile

theorem caps_phase76_1204409_eighth_of_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,4,0,9])
    (hcut : highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 6=0) :
    (rows.getD (base+76) []).getD 7 0≤5 ∨
      (9≤(rows.getD (base+76) []).getD 7 0 ∧
        (rows.getD (base+76) []).getD 7 0≤14) := by
  let v := (rows.getD (base+76) []).getD 7 0
  let a := highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 8
  let b := highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 7
  let c := highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 7
  let d := (v+a)/10
  let y := v%10+(9+d)%10
  let f := (rows.getD (base+78) []).getD 6 0
  have len76 := (caps_head_data width rows hc (base+76) (by omega)).source_length
  have entry8 : (rows.getD (base+76) []).take 8=[1,2,0,4,4,0,9,v] := by
    have h := take_succ_getD (rows.getD (base+76) []) 7 (by omega)
    rw [hentry] at h
    exact h
  have e76 := caps_late_partial_edge width rows hc base hb
    76 (by decide) (by decide) 8 (by decide) hw
  have e77 := caps_late_partial_edge width rows hc base hb
    77 (by decide) (by decide) 7 (by decide) (by omega)
  have f76 := partial_edge_forward 76 _ _ a e76
  have f77 := partial_edge_forward 77 _ _ b e77
  have source76 := e76
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at source76
  rcases source76 with ⟨⟨⟨⟨⟨⟨_,_⟩,bound76⟩,_⟩,_⟩,_⟩,_⟩
  have vb : v≤18 := by
    have member : v∈(rows.getD (base+76) []).take 8 := by rw [entry8]; simp
    exact of_decide_eq_true (List.all_eq_true.mp bound76 v member)
  have db : d≤1 := by have ab := f76.1; dsimp only [d]; omega
  have yb : y≤18 := by dsimp only [y]; omega
  have q77 : (rows.getD (base+77) []).take 7=[3,2,4,8,4,9+d,y] := by
    have h := f76.2
    change (rows.getD (base+77) []).take 7=
      step 76 ((rows.getD (base+76) []).take 8) a at h
    rw [entry8,nine_eighth_step76 v a vb f76.1] at h
    exact h
  have ef : f=(y+d)%10+(y+b)%10 := by
    have h := congrArg (fun q : List Nat => q.getD 6 0) f77.2
    change ((rows.getD (base+78) []).take 7).getD 6 0=
      (step 77 ((rows.getD (base+77) []).take 7) b).getD 6 0 at h
    rw [take_getD _ 7 6 (by decide),q77,nine_eighth_step77 d y b db yb f77.1] at h
    exact h
  have len78 := (caps_head_data width rows hc (base+78) (by omega)).source_length
  have rec6 : 0=(f+c)/10 := by
    have h := highCarryAt_eq (rows.getD (base+78) []) (scalarCarry (base+78)) 6 (by omega)
    change highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 6=(f+c)/10 at h
    rw [hcut] at h
    exact h
  have upper : f≤9 := by omega
  exact nine_eighth_arithmetic v a b d y f vb f76.1 f77.1 rfl rfl ef upper

theorem caps_phase76_1204409_eighth_of_low_source
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 8≤width)
    (hentry : (rows.getD (base+76) []).take 7=[1,2,0,4,4,0,9])
    (h77 : highCarryAt (rows.getD (base+77) []) (scalarCarry (base+77)) 5=1)
    (h78 : highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 5=0)
    (h79 : highCarryAt (rows.getD (base+79) []) (scalarCarry (base+79)) 5=1)
    (hlow : highCarryAt (rows.getD (base+76) []) (scalarCarry (base+76)) 7=0) :
    highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 6=0 ∧
    ((rows.getD (base+76) []).getD 7 0≤5 ∨
      (9≤(rows.getD (base+76) []).getD 7 0 ∧
        (rows.getD (base+76) []).getD 7 0≤14)) := by
  have profile := caps_phase76_1204409_return_profile width rows hc base hb
    (by omega) hentry h77 h78 h79
  have cut : highCarryAt (rows.getD (base+78) []) (scalarCarry (base+78)) 6=0 := by
    rcases profile.1 with low | high
    · exact low.2.2.1
    · have h := high.1
      omega
  exact ⟨cut,caps_phase76_1204409_eighth_of_cut width rows hc base hb hw hentry cut⟩

#print axioms caps_phase76_1204409_return_profile
#print axioms caps_phase76_1204409_eighth_of_cut
#print axioms caps_phase76_1204409_eighth_of_low_source
end W20ScalarT240.Terminal76FourZeroNine
