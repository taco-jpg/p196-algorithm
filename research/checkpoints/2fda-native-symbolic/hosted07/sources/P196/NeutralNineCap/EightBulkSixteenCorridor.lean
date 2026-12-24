import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorrelatedPredecessors

/-! Actual-prefix carry correlations for the surviving root16 branch.
The complete accepted rows and the first-crop continuation are retained.
The phase4 image begins with9; no leading10 replacement is used. -/
namespace NeutralNineCap.EightBulkSixteenCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingSixteenPhaseOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.phase_one_corridor))
macro "existingSixteenOddPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.odd_one_pair))
macro "existingSixteenEvenPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.even_two_pair))
macro "existingSixteenOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorrelatedPredecessors
    `NeutralNineCap.EightBulkCorrelatedPredecessors.odd_three_pair))

private theorem select_sixteen (s t L A c1 c2 c3 c4 : Nat)
    (hs : 6≤s) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1)
    (ht : t=2*s+c1) (ht18 : t≤18)
    (hL : L=3+(t+c2)/10+(t+1)%10)
    (hA : A=(L+c3)%10+L%10)
    (hq3 : (L+c3)/10=1) (hq4 : (A+c4)/10=1) :
    s=7 ∧ c1=0 ∧ L=9 ∧ c3=1 ∧ A=9 ∧ c4=1 := by
  have htlo : 12≤t := by omega
  have htq : (t+c2)/10=1 := by omega
  have htm : (t+1)%10=t-9 := by omega
  have hLform : L=t-5 := by omega
  have hLlo : 7≤L := by omega
  have hLhi : L≤13 := by omega
  have hLlt : L<10 := by
    apply Classical.byContradiction
    intro hn
    have hLge : 10≤L := by omega
    have hm : L%10=L-10 := by omega
    have hm' : (L+c3)%10=L+c3-10 := by omega
    have hsmall : A+c4<10 := by omega
    have hz : (A+c4)/10=0 := Nat.div_eq_of_lt hsmall
    omega
  have hL9 : L=9 := by omega
  have hc31 : c3=1 := by omega
  have hA9 : A=9 := by
    simpa only [hL9,hc31,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hA
  exact ⟨by omega,by omega,hL9,hc31,hA9,by omega⟩

private theorem even_four_nines :
    evenTail [9,9,6,14,10] 1 0 4=[9,16,11,6,5] := by
  rfl

/-- The actual phase1 suffix with second coefficient6 has a unique first
coefficient and correlated prefix exits through the first physical crop. -/
theorem phase_one_six_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (s : Nat) (hs : 6≤s)
    (hsource : word 1++R 1=P1++[s,6,10,1,2,5]) :
    s=7 ∧ exitCarry P1 0=0 ∧
      ∃ P3 P4 P5,
        word 3++R 3=P3++[9,4,3,7,5] ∧ exitCarry P3 0=1 ∧
        word 4++R 4=P4++[9,9,6,14,10] ∧ exitCarry P4 1=1 ∧
        word 5++R 5=P5++[9,16,11,6] ∧ exitCarry P5 0=0 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hshort : word 1++R 1=(P1++[s])++[6,10,1,2,5] := by
    simpa only [List.append_assoc,List.singleton_append] using hsource
  obtain ⟨ho,Q3,Q4,hQ3,hcQ3,hQ4,hcQ4⟩ :=
    existingSixteenPhaseOne k R hk h (P1++[s]) 6 (Or.inr rfl) hshort
  have hcQ1 : exitCarry (P1++[s]) 0=0 := by
    rcases ho with ⟨hn,_⟩|⟨_,hz⟩
    · omega
    · exact hz
  change X 1=P1++[s,6,10,1,2,5] at hsource
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [hsource]
    exact List.mem_append_left [s,6,10,1,2,5] ha)
  have hq1 : (s+c1)/10=0 := by
    rw [exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hsc : s+c1<10 := by omega
  have hm : s%10=s := Nat.mod_eq_of_lt (by omega)
  have hm' : (s+c1)%10=s+c1 := Nat.mod_eq_of_lt hsc
  let t := 2*s+c1
  have hsum : s+c1+s=t := by dsimp only [t]; omega
  have hw1 := hW.window1
  rw [hsource] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,6,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[t,13,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [s,6,10,1,2,5] c1 5=X 2++[10] at he
    have hf := existingSixteenOddPair s 6 c1 (by decide) (by omega)
    simp only [hq1,hm,hm',hsum,Nat.reduceMul,Nat.add_zero,Nat.reduceAdd] at hf
    rw [hf] at he
    have hh : (P2++[t,13,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [t,13,0,3,4,10] ha)
  have ht18 : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let L := 3+(t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [13,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[L,4,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,13,0,3,4,10] c2 1 0=X 3++[2] at he
    have hf := existingSixteenEvenPair t 13 c2 ht18 (Or.inr rfl) hc2
    simp only [Nat.reduceMod,Nat.reduceDiv] at hf
    rw [hf] at he
    have hh : (P3++[L,4,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [h3]
    exact List.mem_append_left [L,4,3,7,5] ha)
  have hpref3 : Q3=P3++[L] := by
    have he : Q3++[4,3,7,5]=(P3++[L])++[4,3,7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right he
  have hq3 : (L+c3)/10=1 := by
    rw [hpref3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  let A := (L+c3)%10+L%10
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [L,4,3,7,5] (C 3) 2
  have h4 : X 4=P4++[A,9,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [L,4,3,7,5] c3 2=X 4++[4] at he
    rw [existingSixteenOddThree L c3 hq3] at he
    have hh : (P4++[A,9,6,14,10])++[4]=X 4++[4] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro a ha
    apply hW.source_bounded 4 (by decide) a
    rw [h4]
    exact List.mem_append_left [A,9,6,14,10] ha)
  have hpref4 : Q4=P4++[A] := by
    have he : Q4++[9,6,14,10]=(P4++[A])++[9,6,14,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ4.symm.trans h4
    exact List.append_cancel_right he
  have hq4 : (A+c4)/10=1 := by
    rw [hpref4,exit_append] at hcQ4
    simpa only [exitCarry,c4,C] using hcQ4
  obtain ⟨hs7,hc10,hL9,hc31,hA9,hc41⟩ :=
    select_sixteen s t L A c1 c2 c3 c4 hs hc1 hc2 hc3 hc4
      rfl ht18 rfl rfl hq3 hq4
  have h4' : X 4=P4++[9,9,6,14,10] := by
    simpa only [hA9] using h4
  have hw4 := hW.window4
  rw [h4'] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [9,6,14,10] 9 (C 4) 0 4 9
  have h5 : X 5=P5++[9,16,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [9,9,6,14,10] c4 0 4=X 5++[5] at he
    rw [hc41,even_four_nines] at he
    have hh : (P5++[9,16,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs5 : wordAt 0 5++R 5=(P5++[9,16])++[11,6] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using h5
  obtain ⟨Q5,b,_,_,_,_,_,hb,hbo,_,_,_,_,_,_⟩ :=
    EightBulkCorridorRefinement.first_crop_corridor_refined 0
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P5++[9,16]) hs5
      (existingCorridorMiddleEdge k R hk h 5 (by decide))
      (existingCorridorMiddleEdge k R hk h 6 (by decide))
      (existingCorridorMiddleEdge k R hk h 7 (by decide))
      (existingCorridorMiddleEdge k R hk h 8 (by decide))
      (existingCorridorMiddleEdge k R hk h 9 (by decide))
      (existingCorridorMiddleEdge k R hk h 10 (by decide))
      (existingCorridorMiddleEdge k R hk h 11 (by decide))
      (existingCorridorMiddleEdge k R hk h 12 (by decide))
  have hpref5 : (P5++[9])++[16]=Q5++[b] := by
    have he : ((P5++[9])++[16])++[11,6]=(Q5++[b])++[11,6] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using h5.symm.trans hb
    exact List.append_cancel_right he
  have hb16 : b=16 := by
    have hh := congrArg (fun T : List Nat => T.getLastD 0) hpref5
    simpa only [List.getLastD_concat] using hh.symm
  have hQ5 : Q5=P5++[9] := by
    rw [hb16] at hpref5
    exact (List.append_cancel_right hpref5).symm
  have hcQ5 : exitCarry Q5 (lowInAt 0 5)=0 := by
    rcases hbo with h11|h16
    · omega
    · exact h16.2.1
  rw [hQ5] at hcQ5
  change exitCarry (P5++[9]) 0=0 at hcQ5
  rw [exit_append] at hcQ5
  have hq5 : (9+exitCarry P5 0)/10=0 := by
    simpa only [exitCarry] using hcQ5
  have hc5 : exitCarry P5 0≤1 := exit_bound P5 0 (by decide) (by
    intro a ha
    apply hW.source_bounded 5 (by decide) a
    rw [h5]
    exact List.mem_append_left [9,16,11,6] ha)
  have hc50 : exitCarry P5 0=0 := by omega
  refine ⟨hs7,hc10,P3,P4,P5,?_,hc31,h4',hc41,h5,hc50⟩
  simpa only [hL9] using h3

/-- Complete-return root16 consumer. The second root option also fixes its
actual incoming carry; every later carry is tied to its displayed row. -/
theorem returning_full_sixteen_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,16,9,0,1,1,4]) :
    (a=0 ∨ a=9) ∧ (a=9 → exitCarry P 1=1) ∧
      ∃ P1 P3 P4 P5,
        word 1++R 1=P1++[7,6,10,1,2,5] ∧ exitCarry P1 0=0 ∧
        word 3++R 3=P3++[9,4,3,7,5] ∧ exitCarry P3 0=1 ∧
        word 4++R 4=P4++[9,9,6,14,10] ∧ exitCarry P4 1=1 ∧
        word 5++R 5=P5++[9,16,11,6] ∧ exitCarry P5 0=0 := by
  have haopts := (EightBulkCorrelatedPredecessors.returning_full_correlated_predecessors
    k R hk h P a 16 hroot).2.2.2 rfl
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[a,16,9,0,1,1,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro z hz
    apply hW.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left [a,16,9,0,1,1,4] hz)
  let s := 6+(a+c0)/10+(a+1)%10
  have hs : 6≤s := by dsimp only [s]; omega
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [16,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=P1++[s,6,10,1,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [a,16,9,0,1,1,4] c0 1 0=X 1++[5] at he
    have hf := existingCorrelatedFirstPair a 6 c0 ha (by decide) hc0
    rw [hf] at he
    have hh : (P1++[s,6,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  obtain ⟨hs7,hc10,P3,P4,P5,h3,hc31,h4,hc41,h5,hc50⟩ :=
    phase_one_six_corridor k R hk h P1 s hs h1
  have ha9carry : a=9 → exitCarry P 1=1 := by
    intro ha9
    change c0=1
    have hs9 : 6+(9+c0)/10=7 := by
      simpa only [s,ha9,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hs7
    have hq : (9+c0)/10=c0 := by omega
    omega
  refine ⟨haopts,ha9carry,P1,P3,P4,P5,?_,hc10,h3,hc31,h4,hc41,h5,hc50⟩
  simpa only [hs7] using h1

/-- The free-cap form keeps the original bulk in the actual root prefix. -/
theorem returning_cap_sixteen_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a,16,9,0,1,1,4]) :
    (a=0 ∨ a=9) ∧ (a=9 → exitCarry (word 0++P) 1=1) ∧
      ∃ P1 P3 P4 P5,
        word 1++R 1=P1++[7,6,10,1,2,5] ∧ exitCarry P1 0=0 ∧
        word 3++R 3=P3++[9,4,3,7,5] ∧ exitCarry P3 0=1 ∧
        word 4++R 4=P4++[9,9,6,14,10] ∧ exitCarry P4 1=1 ∧
        word 5++R 5=P5++[9,16,11,6] ∧ exitCarry P5 0=0 := by
  apply returning_full_sixteen_corridor k R hk h (word 0++P) a
  simp only [hroot,List.append_assoc]

#print axioms phase_one_six_corridor
#print axioms returning_full_sixteen_corridor
#print axioms returning_cap_sixteen_corridor
end NeutralNineCap.EightBulkSixteenCorridor
