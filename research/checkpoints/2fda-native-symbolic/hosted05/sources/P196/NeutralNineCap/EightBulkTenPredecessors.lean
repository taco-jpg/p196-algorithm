import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorPredecessors

/-! A necessary alphabet before [10,9,0,1,1,4], derived from the actual
same-row prefix carries and the already established phase3 carry law.
No finite table or transition census is regenerated. -/
namespace NeutralNineCap.EightBulkTenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkCorridorPredecessors

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTenPrefixFirstPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.first_pair))

private theorem odd_one (s c : Nat) (hq : (s+c)/10≤1) :
    oddTail [s,0,10,1,2,5] c 5=
      [(s+c)%10+s%10,(s+c)/10+1,0,3,4,10,10] := by
  have hm : ((s+c)/10)%10=(s+c)/10 := by omega
  have hz : ((s+c)/10)/10=0 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hz]

private theorem even_two (t q c : Nat) (ht : t≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [t,q+1,0,3,4,10] c 1 0=
      [t%10+(q+1)+(t+c)/10,q+1,3,7,5,2] := by
  have hr : (t+c)/10≤1 := by omega
  have hm : (q+1+(t+c)/10)%10=q+1+(t+c)/10 := by omega
  have hz : (q+1+(t+c)/10)/10=0 := by omega
  have hm' : (q+1)%10=q+1 := by omega
  have hz' : (q+1)/10=0 := by omega
  have hs : (q+1+(t+c)/10)+t%10=t%10+(q+1)+(t+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hm,hz,hm',hz',hs]

/-- The whole actual return supplies the later moving crop used by the
phase3 incoming-carry law. No condition is added on the unknown prefix. -/
theorem returning_full_ten_predecessor_options (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,10,9,0,1,1,4]) :
    a∈[3,7,8,12,16,17,18] := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[a,10,9,0,1,1,4] at hroot
  have ha : a≤18 := by
    apply hW.source_bounded 0 (by decide) a
    rw [hroot]
    simp
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro x hx
    apply hW.source_bounded 0 (by decide) x
    rw [hroot]
    exact List.mem_append_left [a,10,9,0,1,1,4] hx)
  let s := (a+c0)/10+(a+1)%10
  have hs : s≤10 := by dsimp only [s]; omega
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨V1,hV1⟩ := even_window_split P [10,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=V1++[s,0,10,1,2,5] := by
    have he := hV1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change V1++evenTail [a,10,9,0,1,1,4] c0 1 0=X 1++[5] at he
    have hf := existingTenPrefixFirstPair a 0 c0 ha (by decide) hc0
    simp only [Nat.add_zero,Nat.zero_add] at hf
    rw [hf] at he
    have hh : (V1++[s,0,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [s,0,10,1,2,5] hx)
  let q := (s+c1)/10
  let t := (s+c1)%10+s%10
  have hq : q≤1 := by dsimp only [q]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [s,0,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[t,q+1,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [s,0,10,1,2,5] c1 5=X 2++[10] at he
    rw [odd_one s c1 hq] at he
    have hh : (V2++[t,q+1,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [t,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have ht : t≤18 := by
    apply hW.source_bounded 2 (by decide) t
    rw [h2]
    simp
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [t,q+1,0,3,4,10] hx)
  let L := t%10+(q+1)+(t+c2)/10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [q+1,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=V3++[L,q+1,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [t,q+1,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [even_two t q c2 ht hq hc2] at he
    have hh : (V3++[L,q+1,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry V3 (C 3)
  have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [L,q+1,3,7,5] hx)
  have hsource3 : word 3++R 3=(V3++[L])++[q+1,3,7,5] := by
    simpa only [List.append_assoc,List.singleton_append] using h3
  have hcarry3 := (phase_three_predecessor k R hk h (V3++[L]) (q+1) hsource3).2.2.2
  have hsopts : s=4 ∨ s=8 ∨ s=9 ∨ s=10 := by
    by_cases hq0 : q=0
    · have hh : exitCarry (V3++[L]) 0=1 := hcarry3 (by omega)
      have hLcarry : (L+c3)/10=1 := by
        simpa only [exit_append,exitCarry,c3] using hh
      have hsmall : s+c1≤9 := by
        have hquot : (s+c1)/10=0 := hq0
        omega
      have htval : t=2*s+c1 := by
        dsimp only [t]
        omega
      dsimp only [L] at hLcarry
      by_cases ht10 : t<10
      · by_cases ht9 : t=9
        · have hs4 : s=4 := by omega
          exact Or.inl hs4
        · have hm : t%10=t := Nat.mod_eq_of_lt ht10
          have hd : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
          rw [hq0,hm,hd] at hLcarry
          have hs4 : s=4 := by omega
          exact Or.inl hs4
      · have hm : t%10=t-10 := by omega
        have hd : (t+c2)/10=1 := by omega
        rw [hq0,hm,hd] at hLcarry
        have hs89 : s=8 ∨ s=9 := by omega
        rcases hs89 with hs8|hs9
        · exact Or.inr (Or.inl hs8)
        · exact Or.inr (Or.inr (Or.inl hs9))
    · have hq1 : q=1 := by omega
      have hquot : (s+c1)/10=1 := hq1
      omega
  have haopts : a=3 ∨ a=7 ∨ a=8 ∨ a=12 ∨ a=16 ∨ a=17 ∨ a=18 := by
    by_cases ha9 : a=9
    · have hm : (a+1)%10=0 := by omega
      have hd : (a+c0)/10≤1 := by omega
      dsimp only [s] at hsopts
      rw [hm] at hsopts
      rcases hsopts with hs4|hs8|hs9|hs10 <;> omega
    · by_cases hal : a<9
      · have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
        have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [s] at hsopts
        rw [hd,hm] at hsopts
        rcases hsopts with hs4|hs8|hs9|hs10 <;> omega
      · have hd : (a+c0)/10=1 := by omega
        have hm : (a+1)%10=a-9 := by omega
        dsimp only [s] at hsopts
        rw [hd,hm] at hsopts
        rcases hsopts with hs4|hs8|hs9|hs10 <;> omega
  simpa only [List.mem_cons,List.mem_nil_iff,or_false] using haopts

/-- The free-cap formulation preserves the full collar in its prefix. -/
theorem returning_cap_ten_predecessor_options (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : R 0=P++[a,10,9,0,1,1,4]) :
    a∈[3,7,8,12,16,17,18] := by
  apply returning_full_ten_predecessor_options k R hk h (word 0++P) a
  rw [hroot,List.append_assoc]

#print axioms returning_full_ten_predecessor_options
#print axioms returning_cap_ten_predecessor_options
end NeutralNineCap.EightBulkTenPredecessors
