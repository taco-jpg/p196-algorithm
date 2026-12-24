import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorPredecessors
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! Correlated actual prefix carries for the six-cell root suffix.
The old loose seven-edge projection is retained as a weaker scope:
the later physical edges through12 are essential here. This file does
not assert an exclusion of [10,9,0,1,1,4]. -/
namespace NeutralNineCap.EightBulkTenCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTenCorridorFirstPrefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.first_single_prefix))
macro "existingTenCorridorOddOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.odd1_single))
macro "existingTenCorridorEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.even2_single))
macro "existingTenCorridorOddThree" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.odd3_quad))
macro "existingTenCorridorEvenFour" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.even4_quad))

/-- All three displayed prefixes are the actual prefixes of their own rows.
The theorem imposes no equality between distinct temporal rows. -/
theorem returning_full_ten_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[10,9,0,1,1,4]) :
    ∃ P1 P3 P5,
      word 1++R 1=P1++[0,10,1,2,5] ∧ exitCarry P1 0=1 ∧
      word 3++R 3=P3++[2,3,7,5] ∧ exitCarry P3 0=1 ∧
      word 5++R 5=P5++[11,11,6] ∧ exitCarry P5 0=1 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  obtain ⟨P1,h1⟩ := existingTenCorridorFirstPrefix k R hk h P 0 (by decide)
    (by simpa only [Nat.add_zero] using hroot)
  change X 1=P1++[0,10,1,2,5] at h1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro a ha
    apply hW.source_bounded 1 (by decide) a
    rw [h1]
    exact List.mem_append_left [0,10,1,2,5] ha)
  let t := c1+1
  have htlo : 1≤t := by dsimp only [t]; omega
  have hthi : t≤2 := by dsimp only [t]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [0,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[t,0,3,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [0,10,1,2,5] c1 5=X 2++[10] at he
    have hf : oddTail [0,10,1,2,5] c1 5=[t,0,3,4,10,10] := by
      simpa only [t,Nat.reduceMul,Nat.zero_add] using
        existingTenCorridorOddOne 0 c1 (by decide) hc1
    rw [hf] at he
    have hh : (P2++[t,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro a ha
    apply hW.source_bounded 2 (by decide) a
    rw [h2]
    exact List.mem_append_left [t,0,3,4,10] ha)
  have htmod : t%10=t := Nat.mod_eq_of_lt (by omega)
  have htdiv : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[t,3,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,0,3,4,10] c2 1 0=X 3++[2] at he
    have hf : evenTail [t,0,3,4,10] c2 1 0=[t,3,7,5,2] := by
      simpa only [htmod,htdiv,Nat.add_zero] using
        existingTenCorridorEvenTwo t c2 (by omega) hc2
    rw [hf] at he
    have hh : (P3++[t,3,7,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro a ha
    apply hW.source_bounded 3 (by decide) a
    rw [h3]
    exact List.mem_append_left [t,3,7,5] ha)
  let p := 2*t+c3
  have hplo : 2≤p := by dsimp only [p]; omega
  have hphi : p≤5 := by dsimp only [p]; omega
  have htmod3 : (t+c3)%10=t+c3 := Nat.mod_eq_of_lt (by omega)
  have htdiv3 : (t+c3)/10=0 := Nat.div_eq_of_lt (by omega)
  have hsum : t+c3+t=p := by dsimp only [p]; omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [t,3,7,5] (C 3) 2
  have h4 : X 4=P4++[p,6,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [t,3,7,5] c3 2=X 4++[4] at he
    have hf : oddTail [t,3,7,5] c3 2=[p,6,14,10,4] := by
      simpa only [htmod3,htmod,htdiv3,Nat.add_zero,hsum] using
        existingTenCorridorOddThree t c3 (by omega) hc3
    rw [hf] at he
    have hh : (P4++[p,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro a ha
    apply hW.source_bounded 4 (by decide) a
    rw [h4]
    exact List.mem_append_left [p,6,14,10] ha)
  have hpmod : p%10=p := Nat.mod_eq_of_lt (by omega)
  have hpdiv : (p+c4)/10=0 := Nat.div_eq_of_lt (by omega)
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [6,14,10] p (C 4) 0 4 9
  have h5 : X 5=P5++[p+6,11,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [p,6,14,10] c4 0 4=X 5++[5] at he
    have hf : evenTail [p,6,14,10] c4 0 4=[p+6,11,6,5] := by
      simpa only [hpmod,hpdiv,Nat.add_zero] using
        existingTenCorridorEvenFour p 0 c4 (by omega) (by decide) hc4
    rw [hf] at he
    have hh : (P5++[p+6,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hs5 : wordAt 0 5++R 5=(P5++[p+6])++[11,6] := by
    simpa only [List.append_assoc,List.singleton_append] using h5
  have e5 := existingCorridorMiddleEdge k R hk h 5 (by decide)
  have e6 := existingCorridorMiddleEdge k R hk h 6 (by decide)
  have e7 := existingCorridorMiddleEdge k R hk h 7 (by decide)
  have e8 := existingCorridorMiddleEdge k R hk h 8 (by decide)
  have e9 := existingCorridorMiddleEdge k R hk h 9 (by decide)
  have e10 := existingCorridorMiddleEdge k R hk h 10 (by decide)
  have e11 := existingCorridorMiddleEdge k R hk h 11 (by decide)
  have e12 := existingCorridorMiddleEdge k R hk h 12 (by decide)
  obtain ⟨Q5,d,_,b,_,_,_,hq5,hopts,_,_,_,_,_,_⟩ :=
    EightBulkCorridorRefinement.first_crop_corridor_refined 0
      (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P5++[p+6]) hs5 e5 e6 e7 e8 e9 e10 e11 e12
  have hprefix : P5++[p+6]=Q5++[d] := by
    have he : (P5++[p+6])++[11,6]=(Q5++[d])++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using h5.symm.trans hq5
    exact List.append_cancel_right he
  have hpd : p+6=d := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hprefix
    simpa only [List.getLastD_concat] using hh
  have hd : d=11 ∧ exitCarry Q5 (lowInAt 0 5)=1 := by
    rcases hopts with h11|h16
    · exact ⟨h11.1,h11.2.1⟩
    · omega
  have hp5 : p=5 := by omega
  have hpref : P5=Q5 := by
    have he : P5++[11]=Q5++[11] := by
      simpa only [hp5,hd.1,Nat.reduceAdd] using hprefix
    exact List.append_cancel_right he
  have hc11 : c1=1 := by
    dsimp only [p,t] at hp5
    omega
  have hc31 : c3=1 := by
    dsimp only [p,t] at hp5
    omega
  refine ⟨P1,P3,P5,h1,hc11,?_,hc31,?_,?_⟩
  · simpa only [t,hc11,Nat.reduceAdd] using h3
  · simpa only [hp5,Nat.reduceAdd] using h5
  · rw [hpref]
    exact hd.2

/-- The free-cap version keeps the full bulk in the unspecified root prefix. -/
theorem returning_cap_ten_corridor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[10,9,0,1,1,4]) :
    ∃ P1 P3 P5,
      word 1++R 1=P1++[0,10,1,2,5] ∧ exitCarry P1 0=1 ∧
      word 3++R 3=P3++[2,3,7,5] ∧ exitCarry P3 0=1 ∧
      word 5++R 5=P5++[11,11,6] ∧ exitCarry P5 0=1 := by
  apply returning_full_ten_corridor k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_full_ten_corridor
#print axioms returning_cap_ten_corridor
end NeutralNineCap.EightBulkTenCorridor
