import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFour
import P196.W20ScalarT240.JointPhysical

/-!
The actual40 prefix [2,0,7] fixes its SAME38/39 predecessors and their
actual suffix carries. No C5 branch, free inlet or nine-tail contradiction
is assumed. Private projections and the two stationary inverse helpers are
copied unchanged, with credit, from Terminal40ZeroThird (86137f3f).
SOURCE ONLY: compilation, official replay and axiom audit are pending.
-/
namespace W20ScalarT240.Terminal40ZeroSevenHistory
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem coordinates39 (a z c : Nat) (dst : List Nat)
    (he : partialEdgeB 39 [10,a,z] dst c=true) :
    dst.getD 1 0=(a+1)%10+(a+(z+c)/10)%10 ∧
      dst.getD 2 0=(z+(a+1)/10)%10+(z+c)%10 := by
  have h := stationary_output 39 [10,a,z] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl⟩

private theorem phase39_zero_second (a z c : Nat) (dst : List Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 39 [10,a,z] dst c=true)
    (hzero : dst.getD 1 0=0) :
    a=9 ∧ (z+c)/10=1 ∧
      dst.getD 2 0=(z+1)%10+(z+c)%10 := by
  obtain ⟨e1,e2⟩ := coordinates39 a z c dst he
  have hin : (z+c)/10≤1 := by omega
  rw [hzero] at e1
  have hmod : (a+1)%10=0 := by omega
  have ha9 : a=9 := by omega
  rw [ha9] at e1 e2
  have hhigh : (z+c)/10=1 := by omega
  exact ⟨ha9,hhigh,by simpa only [] using e2⟩

private theorem coordinates38 (a z c : Nat) (dst : List Nat)
    (he : partialEdgeB 38 [6,a,z] dst c=true) :
    dst.getD 1 0=a%10+(6+(a+(z+c)/10)/10)%10 ∧
      dst.getD 2 0=(z+a/10)%10+(a+(z+c)/10)%10 := by
  have h := stationary_output 38 [6,a,z] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl⟩

private theorem phase38_nine_second (a z c target : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 38 [6,a,z] [10,9,target] c=true) :
    target≤13 ∧ (target=13 → a=3 ∧ z=9 ∧ c=1) := by
  obtain ⟨e1,e2⟩ := coordinates38 a z c [10,9,target] he
  change 9=a%10+(6+(a+(z+c)/10)/10)%10 at e1
  change target=(z+a/10)%10+(a+(z+c)/10)%10 at e2
  have h2 : (z+c)/10≤1 := by omega
  have h1 : (a+(z+c)/10)/10≤1 := by omega
  have hsmall : 6+(a+(z+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt hsmall] at e1
  have abit : a=3 ∨ a=12 := by
    have bit : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bit with h0 | h1'
    · rw [h0] at e1
      exact Or.inl (by omega)
    · rw [h1'] at e1
      exact Or.inr (by omega)
  rcases abit with rfl | rfl
  · change target=z%10+(3+(z+c)/10)%10 at e2
    rw [Nat.mod_eq_of_lt (by omega : 3+(z+c)/10<10)] at e2
    have hlow : z%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro htarget
    have hz9 : z=9 := by omega
    have hc1 : c=1 := by omega
    exact ⟨rfl,hz9,hc1⟩
  · change target=(z+1)%10+(12+(z+c)/10)%10 at e2
    have hhigh : (12+(z+c)/10)%10≤3 := by omega
    have hlow : (z+1)%10<10 := Nat.mod_lt _ (by decide)
    exact ⟨by omega,by intro h; omega⟩

private theorem phase39_third_seven (z c : Nat)
    (hz : z≤13) (hc : c≤1) (hcarry : (z+c)/10=1)
    (hout : 7=(z+1)%10+(z+c)%10) :
    z=13 ∧ c=0 := by
  have hz9 : 9≤z := by omega
  by_cases heq : z=9
  · have hc1 : c=1 := by omega
    rw [heq,hc1] at hout
    have impossible : (7 : Nat)=0 := by simpa only [] using hout
    omega
  · have hz10 : 10≤z := by omega
    have hlin : 26=2*z+c := by omega
    exact ⟨by omega,by omega⟩

/-- Necessary SAME38/39 history of the actual40 prefix [2,0,7].
The target high carry at39 is0, so no stationary-nine dual conclusion is asserted. -/
theorem caps_phase40_zero_seven_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h40 : (rows.getD (b+40) []).take 3=[2,0,7]) :
    (rows.getD (b+39) []).take 3=[10,9,13] ∧
    highCarry (b+39) (rows.getD (b+39) []) 3=0 ∧
    (rows.getD (b+38) []).take 3=[6,3,9] ∧
    highCarry (b+38) (rows.getD (b+38) []) 3=1 := by
  let Q (j : Nat) := rows.getD (b+j) []
  let c (j : Nat) := highCarry (b+j) (Q j) 3
  let a39 := (Q 39).getD 1 0
  let z39 := (Q 39).getD 2 0
  let a38 := (Q 38).getD 1 0
  let z38 := (Q 38).getD 2 0
  change (Q 40).take 3=[2,0,7] at h40
  change (Q 39).take 3=[10,9,13] ∧ c 39=0 ∧
    (Q 38).take 3=[6,3,9] ∧ c 38=1
  have hw4 := caps_width_four width rows hc
  have hw3 : 3≤width := by omega
  have hlen (j : Nat) (hj : j≤40) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have head39 := caps_head_eq_bulk_outside_exceptions width rows hc (b+39)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk39 : (leftRow (b+39)).getD (cut (b+39)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head39
  rw [bulk39] at head39
  change (Q 39).getD 0 0=10 at head39
  have p39 : (Q 39).take 3=[10,a39,z39] := by
    have h := three_prefix (Q 39) (by have := hlen 39 (by decide); omega)
    change (Q 39).take 3=[(Q 39).getD 0 0,a39,z39] at h
    rw [head39] at h
    exact h
  have edge39 := caps_window_partial_edge width rows hc b hb
    39 (by decide) 3 (by decide) hw3
  change partialEdgeB 39 ((Q 39).take 3) ((Q 40).take 3) (c 39)=true at edge39
  rw [p39] at edge39
  have g39 := partial_bounds 39 _ _ _ edge39
  have targetZero : ((Q 40).take 3).getD 1 0=0 := by
    rw [h40] <;> rfl
  have targetSeven : ((Q 40).take 3).getD 2 0=7 := by
    rw [h40] <;> rfl
  obtain ⟨ha9,hcarry39,hout39⟩ := phase39_zero_second
    a39 z39 (c 39) ((Q 40).take 3)
    (g39.1 _ (by simp)) (g39.1 _ (by simp)) g39.2 edge39 targetZero
  have output40 : 7=(z39+1)%10+(z39+c 39)%10 := by
    simpa only [targetSeven] using hout39
  have p39nine : (Q 39).take 3=[10,9,z39] := by
    simpa only [ha9] using p39
  have head38 := caps_head_eq_bulk_outside_exceptions width rows hc (b+38)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bulk38 : (leftRow (b+38)).getD (cut (b+38)%20) 0=6 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  simp only [headDigit] at head38
  rw [bulk38] at head38
  change (Q 38).getD 0 0=6 at head38
  have p38 : (Q 38).take 3=[6,a38,z38] := by
    have h := three_prefix (Q 38) (by have := hlen 38 (by decide); omega)
    change (Q 38).take 3=[(Q 38).getD 0 0,a38,z38] at h
    rw [head38] at h
    exact h
  have edge38 := caps_window_partial_edge width rows hc b hb
    38 (by decide) 3 (by decide) hw3
  change partialEdgeB 38 ((Q 38).take 3) ((Q 39).take 3) (c 38)=true at edge38
  rw [p38,p39nine] at edge38
  have g38 := partial_bounds 38 _ _ _ edge38
  have predecessor38 := phase38_nine_second a38 z38 (c 38) z39
    (g38.1 _ (by simp)) (g38.1 _ (by simp)) g38.2 edge38
  obtain ⟨hz13,hc39zero⟩ := phase39_third_seven z39 (c 39)
    predecessor38.1 g39.2 hcarry39 output40
  obtain ⟨ha3,hz9,hc38one⟩ := predecessor38.2 hz13
  refine ⟨?_,hc39zero,?_,hc38one⟩
  · simpa only [hz13] using p39nine
  · simpa only [ha3,hz9] using p38

#print axioms caps_phase40_zero_seven_history
end W20ScalarT240.Terminal40ZeroSevenHistory
