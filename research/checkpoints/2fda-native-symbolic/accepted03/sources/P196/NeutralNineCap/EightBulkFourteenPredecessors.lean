import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorPredecessors
import P196.NeutralNineCap.EightBulkDoubleNineTail

/-! The necessary predecessor18 before [14,9,0,1,1,4], derived from the actual
same-row prefix carries and the reused phase3 carry law.
No finite table or transition census is regenerated. -/
namespace NeutralNineCap.EightBulkFourteenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkCorridorPredecessors
open NeutralNineCap.EightBulkFiveTailCorridor

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFourteenFirstPair" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorPredecessors
    `NeutralNineCap.EightBulkCorridorPredecessors.first_pair))

macro "existingFourteenEvenNine" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkDoubleNineTail
    `NeutralNineCap.EightBulkDoubleNineTail.even_two))

private theorem odd_one (s c : Nat) (hq : (s+c)/10≤1) :
    oddTail [s,4,10,1,2,5] c 5=
      [(s+c)%10+s%10,9+(s+c)/10,0,3,4,10,10] := by
  have hm : (4+(s+c)/10)%10=4+(s+c)/10 := by omega
  have hz : (4+(s+c)/10)/10=0 := by omega
  have hs : (4+(s+c)/10)+5=9+(s+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hz,hs]

private theorem even_ten (t c : Nat) (ht : t≤18) (hc : c≤1) :
    evenTail [t,10,0,3,4,10] c 1 0=
      [(t+c)/10+(t+1)%10,1,3,7,5,2] := by
  have hq : (t+c)/10≤1 := by omega
  have hm : (10+(t+c)/10)%10=(t+c)/10 := by omega
  have hd : (10+(t+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

/-- The whole actual return supplies the later moving crop used by the
phase3 incoming-carry law. No condition is added on the unknown prefix. -/
theorem returning_full_fourteen_predecessor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,14,9,0,1,1,4]) :
    a=18 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[a,14,9,0,1,1,4] at hroot
  have hfive : word 0++R 0=(P++[a,14])++[9,0,1,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hcorr : Corridor X C (P++[a,14]) 9 :=
    returning_full_five_tail_corridor k R hk h (P++[a,14]) 9 hfive
  obtain ⟨_,_,Q3,_,_,_,_,_,_,hQ3,_,_,_,_,_,hcQ3,_,_⟩ := hcorr.route
  have ha : a≤18 := by
    apply hW.source_bounded 0 (by decide) a
    rw [hroot]
    simp
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro x hx
    apply hW.source_bounded 0 (by decide) x
    rw [hroot]
    exact List.mem_append_left [a,14,9,0,1,1,4] hx)
  have hqa : (a+c0)/10≤1 := by omega
  let s := 4+(a+c0)/10+(a+1)%10
  have hslo : 4≤s := by dsimp only [s]; omega
  have hshi : s≤14 := by dsimp only [s]; omega
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨V1,hV1⟩ := even_window_split P [14,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=V1++[s,4,10,1,2,5] := by
    have he := hV1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change V1++evenTail [a,14,9,0,1,1,4] c0 1 0=X 1++[5] at he
    have hf := existingFourteenFirstPair a 4 c0 ha (by decide) hc0
    change evenTail [a,14,9,0,1,1,4] c0 1 0=
      [4+(a+c0)/10+(a+1)%10,4,10,1,2,5,5] at hf
    rw [hf] at he
    have hh : (V1++[s,4,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [s,4,10,1,2,5] hx)
  let q := (s+c1)/10
  let t := (s+c1)%10+s%10
  have hq : q≤1 := by dsimp only [q]; omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [s,4,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[t,9+q,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [s,4,10,1,2,5] c1 5=X 2++[10] at he
    rw [odd_one s c1 hq] at he
    have hh : (V2++[t,9+q,0,3,4,10])++[10]=X 2++[10] := by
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
    exact List.mem_append_left [t,9+q,0,3,4,10] hx)
  have hq1 : q=1 := by
    by_cases hq0 : q=0
    · have h2' : X 2=V2++[t,9,0,3,4,10] := by
        simpa only [hq0,Nat.add_zero] using h2
      let r := (t+c2)/10
      have hr : r≤1 := by dsimp only [r]; omega
      let L := t%10+(9+r)%10
      have hw2 := hW.window2
      rw [h2'] at hw2
      obtain ⟨V3,hV3⟩ := even_window_split V2 [9,0,3,4,10] t (C 2) 1 0 9
      have h3 : X 3=V3++[L,9+r,3,7,5] := by
        have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
        change V3++evenTail [t,9,0,3,4,10] c2 1 0=X 3++[2] at he
        rw [existingFourteenEvenNine t c2 hr] at he
        have hh : (V3++[L,9+r,3,7,5])++[2]=X 3++[2] := by
          simpa only [L,r,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have hprefix3 : Q3=V3++[L,9+r] := by
        have hh := hQ3.symm.trans h3
        have he : Q3++[3,7,5]=(V3++[L,9+r])++[3,7,5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
        exact List.append_cancel_right he
      let c3 := exitCarry V3 (C 3)
      have hex : (9+r+(L+c3)/10)/10=0 := by
        rw [hprefix3] at hcQ3
        simpa only [exit_append,exitCarry,c3] using hcQ3
      have hr0 : r=0 := by omega
      have hinner : (L+c3)/10=0 := by omega
      have ht9 : t≤9 := by
        have hh : (t+c2)/10=0 := hr0
        omega
      have hsmall : s+c1<10 := by
        have hh : (s+c1)/10=0 := hq0
        omega
      have htlo : 8≤t := by
        dsimp only [t]
        rw [Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt (show s<10 by omega)]
        omega
      have htm : t%10=t := Nat.mod_eq_of_lt (by omega)
      have hL : L=t+9 := by
        simp only [L,hr0,Nat.add_zero,Nat.reduceMod,htm]
      omega
    · omega
  have h2' : X 2=V2++[t,10,0,3,4,10] := by
    simpa only [hq1,Nat.reduceAdd] using h2
  have ht9 : t≤9 := by
    have hqs : (s+c1)/10=1 := hq1
    by_cases hs10 : 10≤s
    · have hm : s%10=s-10 := by omega
      have hm' : (s+c1)%10=s+c1-10 := by omega
      dsimp only [t]
      rw [hm,hm']
      omega
    · have hs9 : s=9 := by omega
      have hc11 : c1=1 := by omega
      dsimp only [t]
      omega
  let L := (t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [h2'] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [10,0,3,4,10] t (C 2) 1 0 9
  have h3 : X 3=V3++[L,1,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [t,10,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [even_ten t c2 ht hc2] at he
    have hh : (V3++[L,1,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry V3 (C 3)
  have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
    intro x hx
    apply hW.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [L,1,3,7,5] hx)
  have hsource3 : word 3++R 3=(V3++[L])++[1,3,7,5] := by
    simpa only [List.append_assoc,List.singleton_append] using h3
  have hp3 := phase_three_predecessor k R hk h (V3++[L]) 1 hsource3
  have hcL : (L+c3)/10=1 := by
    have hh := hp3.2.2.2 rfl
    simpa only [exit_append,exitCarry,c3] using hh
  have ht8 : t=8 := by
    by_cases ht_eq9 : t=9
    · have hd : (t+c2)/10≤1 := by omega
      have hm : (t+1)%10=0 := by omega
      dsimp only [L] at hcL
      omega
    · have hd : (t+c2)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
      dsimp only [L] at hcL
      omega
  have hs14 : s=14 := by
    have hqs : (s+c1)/10=1 := hq1
    by_cases hs10 : 10≤s
    · have hm : s%10=s-10 := by omega
      have hm' : (s+c1)%10=s+c1-10 := by omega
      dsimp only [t] at ht8
      rw [hm,hm'] at ht8
      omega
    · have hs9 : s=9 := by omega
      have hc11 : c1=1 := by omega
      dsimp only [t] at ht8
      omega
  have hqa1 : (a+c0)/10=1 := by
    dsimp only [s] at hs14
    omega
  have hma9 : (a+1)%10=9 := by
    dsimp only [s] at hs14
    omega
  have haopts : a=8 ∨ a=18 := by omega
  rcases haopts with ha8|ha18
  · have hd : (a+c0)/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  · exact ha18

/-- The free-cap suffix keeps the full collar in its unknown prefix. -/
theorem returning_cap_fourteen_predecessor (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : R 0=P++[a,14,9,0,1,1,4]) : a=18 := by
  apply returning_full_fourteen_predecessor k R hk h (word 0++P) a
  rw [hroot,List.append_assoc]

#print axioms returning_full_fourteen_predecessor
#print axioms returning_cap_fourteen_predecessor
end NeutralNineCap.EightBulkFourteenPredecessors
