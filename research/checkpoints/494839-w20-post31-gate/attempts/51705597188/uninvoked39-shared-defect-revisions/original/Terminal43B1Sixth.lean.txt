import P196.W20ScalarT240.Terminal43B1SixthFinite
import P196.W20ScalarT240.Terminal48B14Back
import P196.W20ScalarT240.Terminal48B14HeadProfile
import P196.W20ScalarT240.JointPhysical

/-! Same-row B1 sixth restriction. Structural helpers are attributed copies
from Terminal43FourCut/Terminal48B14Back; no induction is repeated.
SOURCE ONLY: compilation, official replay and axiom audit pending.
This module is outside the already fixed31 source cohort. -/
namespace W20ScalarT240.Terminal43B1Sixth
open ExceptionalPrefix PrefixWindow45 JointChargeSupport Terminal43B1SixthFinite
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2


private theorem phase43_b1_prefix (dst : List Nat)
    (he : partialEdgeB 43 [11,12,14,10,9] dst 1=true) :
    dst=[3,6,10,2,0] := by
  have h := stationary_output 43 [11,12,14,10,9] dst 1 (by decide) he
  change [3,6,10,2,0]=dst at h
  exact h.symm

private theorem phase43_b1_sixth (s q : Nat) (dst : List Nat)
    (he : partialEdgeB 43 [11,12,14,10,9,s] dst q=true) :
    dst.getD 5 0=(s+1)%10+(s+q)%10 := by
  have h := stationary_output 43 [11,12,14,10,9,s] dst q (by decide) he
  rw [←h] <;> rfl

private theorem phase44_b1_fifth (u d k : Nat) (dst : List Nat)
    (hk : k≤1) (hstep : k=(u+d)/10)
    (he : partialEdgeB 44 [3,6,10,2,0,u] dst d=true) :
    dst.getD 4 0=u%10+k := by
  have h := moving_output 44 [3,6,10,2,0,u] dst d (by decide) he
  rw [←h]
  change u%10+((u+d)/10)%10=u%10+k
  rw [←hstep]
  omega

private theorem phase45_b1_fifth (v r : Nat) (dst : List Nat)
    (he : partialEdgeB 45 [9,7,3,2,v] dst r=true) :
    dst.getD 4 0=v%10+(v+r)%10 := by
  have h := stationary_output 45 [9,7,3,2,v] dst r (by decide) he
  rw [←h] <;> rfl

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  rw [h5,h4,h3,h2,h1] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j<Q.length) :
    Q.getD j 0=Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j<Q.length) :
    highCarry t Q j=(Q.getD j 0+highCarry t Q (j+1))/10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj,List.reverse_cons,norm_append_eq,
    getD_at Q j hj]
  rfl


/-- A necessary B1 restriction on the SAME original43 sixth cell and inlet. -/
theorem caps_phase43_b1_sixth_restricted
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw6 : 6≤width) (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,12,14,10,9])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1)
    (h45 : (rows.getD (b+45) []).take 4=[9,7,3,2])
    (h45zero : highCarry (b+45) (rows.getD (b+45) []) 4=0)
    (h46 : (rows.getD (b+46) []).getD 4 0=2 ∨
      (rows.getD (b+46) []).getD 4 0=11) :
    let s := (rows.getD (b+43) []).getD 5 0
    let q := highCarry (b+43) (rows.getD (b+43) []) 6
    (s=10 ∧ q=0) ∨ (s=12 ∧ q=0) ∨ (s=14 ∧ q=1) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  let a := (Q 42).getD 1 0
  let v := (Q 42).getD 2 0
  let d := (Q 42).getD 3 0
  let e := (Q 42).getD 4 0
  let r := (Q 42).getD 5 0
  let s := (Q 43).getD 5 0
  let w := (Q 44).getD 5 0
  have hw5 : 5≤width := by omega
  have hlen (j : Nat) (hj : j≤46) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  change (Q 43).take 5=[11,12,14,10,9] at h43
  change c 43 5=1 at h43one
  change (Q 45).take 4=[9,7,3,2] at h45
  change c 45 4=0 at h45zero
  change (Q 46).getD 4 0=2 ∨ (Q 46).getD 4 0=11 at h46
  have head := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
  have hp : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head
  rw [hp] at head
  change (Q 42).getD 0 0=4 at head
  have p42five : (Q 42).take 5=[4,a,v,d,e] := by
    have p := five_prefix (Q 42) (by have := hlen 42 (by decide); omega)
    change (Q 42).take 5=[(Q 42).getD 0 0,a,v,d,e] at p
    rw [head] at p
    exact p
  have edge42five := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true
    at edge42five
  rw [p42five,h43] at edge42five
  have g42 := partial_bounds 42 _ _ _ edge42five
  have small := phase42_b1_fifth_family a v d e (c 42 5)
    (g42.1 _ (by simp)) (g42.1 _ (by simp))
    (g42.1 _ (by simp)) (g42.1 _ (by simp)) g42.2 edge42five
  have p42six : (Q 42).take 6=[4,a,v,d,e,r] := by
    rw [take_succ_getD (Q 42) 5 (by have := hlen 42 (by decide); omega),p42five] <;> rfl
  have edge42six := caps_window_partial_edge width rows hc b hb
    42 (by decide) 6 (by decide) hw6
  change partialEdgeB 42 ((Q 42).take 6) ((Q 43).take 6) (c 42 6)=true
    at edge42six
  rw [p42six] at edge42six
  have g42six := partial_bounds 42 _ _ _ edge42six
  have hs : s≤15 := by
    have h := phase42_b1_sixth_upper a v d e r (c 42 6)
      ((Q 43).take 6) small (g42six.1 _ (by simp)) g42six.2 edge42six
    simpa only [getD_take_lt (Q 43) 6 5 (by decide)] using h
  have edge43five := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) hw5
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true
    at edge43five
  rw [h43,h43one] at edge43five
  have p44five : (Q 44).take 5=[3,6,10,2,0] :=
    phase43_b1_prefix _ edge43five
  have p43six : (Q 43).take 6=[11,12,14,10,9,s] := by
    rw [take_succ_getD (Q 43) 5 (by have := hlen 43 (by decide); omega),h43] <;> rfl
  have edge43six := caps_window_partial_edge width rows hc b hb
    43 (by decide) 6 (by decide) hw6
  change partialEdgeB 43 ((Q 43).take 6) ((Q 44).take 6) (c 43 6)=true
    at edge43six
  rw [p43six] at edge43six
  have g43six := partial_bounds 43 _ _ _ edge43six
  have output43 : w=(s+1)%10+(s+c 43 6)%10 := by
    have h := phase43_b1_sixth s (c 43 6) ((Q 44).take 6) edge43six
    simpa only [getD_take_lt (Q 44) 6 5 (by decide)] using h
  have step43 := high_carry_step (b+43) (Q 43) 5
    (by have := hlen 43 (by decide); omega)
  change c 43 5=(s+c 43 6)/10 at step43
  rw [h43one] at step43
  let z := (Q 45).getD 4 0
  have p44six : (Q 44).take 6=[3,6,10,2,0,w] := by
    rw [take_succ_getD (Q 44) 5 (by have := hlen 44 (by decide); omega),p44five] <;> rfl
  have edge44six := caps_window_partial_edge width rows hc b hb
    44 (by decide) 6 (by decide) hw6
  change partialEdgeB 44 ((Q 44).take 6) ((Q 45).take 5) (c 44 6)=true
    at edge44six
  rw [p44six] at edge44six
  have g44six := partial_bounds 44 _ _ _ edge44six
  have hw : w≤18 := g44six.1 _ (by simp)
  have step44 := high_carry_step (b+44) (Q 44) 5
    (by have := hlen 44 (by decide); omega)
  change c 44 5=(w+c 44 6)/10 at step44
  have hk : c 44 5≤1 := by have := g44six.2; omega
  have output44 : z=w%10+c 44 5 := by
    have h := phase44_b1_fifth w (c 44 6) (c 44 5) ((Q 45).take 5)
      hk step44 edge44six
    simpa only [getD_take_lt (Q 45) 5 4 (by decide)] using h
  have p45five : (Q 45).take 5=[9,7,3,2,z] := by
    rw [take_succ_getD (Q 45) 4 (by have := hlen 45 (by decide); omega),h45] <;> rfl
  have edge45five := caps_window_partial_edge width rows hc b hb
    45 (by decide) 5 (by decide) hw5
  change partialEdgeB 45 ((Q 45).take 5) ((Q 46).take 5) (c 45 5)=true
    at edge45five
  rw [p45five] at edge45five
  have g45 := partial_bounds 45 _ _ _ edge45five
  have hz : z≤18 := g45.1 _ (by simp)
  have output45 : (Q 46).getD 4 0=z%10+(z+c 45 5)%10 := by
    have h := phase45_b1_fifth z (c 45 5) ((Q 46).take 5) edge45five
    simpa only [getD_take_lt (Q 46) 5 4 (by decide)] using h
  have step45 := high_carry_step (b+45) (Q 45) 4
    (by have := hlen 45 (by decide); omega)
  change c 45 4=(z+c 45 5)/10 at step45
  rw [h45zero] at step45
  exact b1_sixth_equations_restrict s w z (c 43 6) (c 44 5)
    (c 44 6) (c 45 5) ((Q 46).getD 4 0)
    hs hw hz g43six.2 hk g44six.2 g45.2
    step43.symm output43 step44 output44 step45.symm output45 h46

/-- B14 supplies the width, target fifth values 和 actual45 suffix condition. -/
theorem caps_phase48_b_fourteen_b1_sixth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h48 : (rows.getD (b+48) []).take 5=[7,12,5,1,14])
    (h43 : (rows.getD (b+43) []).take 5=[11,12,14,10,9])
    (h43one : highCarry (b+43) (rows.getD (b+43) []) 5=1)
    (h45two : (rows.getD (b+45) []).getD 3 0=2) :
    let s := (rows.getD (b+43) []).getD 5 0
    let q := highCarry (b+43) (rows.getD (b+43) []) 6
    (s=10 ∧ q=0) ∨ (s=12 ∧ q=0) ∨ (s=14 ∧ q=1) := by
  let Q := rows.getD (b+45) []
  have profile := Terminal48B14HeadProfile.caps_phase48_b_fourteen_head_nine_profile
    width rows hc b hb h48
  have h45 : Q.take 4=[9,7,3,2] ∧ highCarry (b+45) Q 4=0 := by
    rcases profile with h | h | h
    · exact h
    · have hh := congrArg (fun P : List Nat => P.getD 3 0) h.1
      have bad : Q.getD 3 0=6 := by
        simpa only [getD_take_lt Q 4 3 (by decide)] using hh
      omega
    · have hh := congrArg (fun P : List Nat => P.getD 3 0) h.1
      have bad : Q.getD 3 0=12 := by
        simpa only [getD_take_lt Q 4 3 (by decide)] using hh
      omega
  obtain ⟨hw6,h47,h47carry,h46second,h46third,h46fourth,h46fifth,h47sixth⟩ :=
    Terminal48B14Back.caps_phase48_b_fourteen_history width rows hc b hb h48
  exact caps_phase43_b1_sixth_restricted width rows hc hw6 b hb
    h43 h43one h45.1 h45.2 h46fifth

#print axioms caps_phase43_b1_sixth_restricted
#print axioms caps_phase48_b_fourteen_b1_sixth
end W20ScalarT240.Terminal43B1Sixth
