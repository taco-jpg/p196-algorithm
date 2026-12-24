import P196.NeutralNineCap.EightBulkFiveTailCorridor

/-! Remove the doubled-nine branch from the surviving five-tail corridor.
The extra predecessor is supplied by the physical eight-cell bulk. The
contradiction uses the exits of the same actual row prefixes at phases1
and3, together with the complete-return corridor through the true crop.
No independently selected carry stream or new finite table is introduced.
-/
namespace NeutralNineCap.EightBulkDoubleNineTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiveTailCorridor

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem even_zero (a c : Nat) (hq : (a+c)/10=1) :
    evenTail [a,9,9,0,1,1,4] c 1 0=
      [a%10,9,10,1,2,5,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem odd_one (s c : Nat) (hq : (s+c)/10=0) :
    oddTail [s,9,10,1,2,5] c 5=
      [(s+c)%10+(s+1)%10,9,0,3,4,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_two (z c : Nat) (hq : (z+c)/10≤1) :
    evenTail [z,9,0,3,4,10] c 1 0=
      [z%10+(9+(z+c)/10)%10,9+(z+c)/10,3,7,5,2] := by
  have hd : (9+(z+c)/10)/10=(z+c)/10 := by omega
  have hm : ((z+c)/10)%10=(z+c)/10 := by omega
  have hz : ((z+c)/10)/10=0 := by omega
  have hs : (9+(z+c)/10)%10+z%10=z%10+(9+(z+c)/10)%10 := by omega
  have hs' : (z+c)/10+9=9+(z+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hz,hs,hs']

private theorem predecessor_false (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,9,9,0,1,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[a,9,9,0,1,1,4] at hroot
  have hfive : word 0++R 0=(P++[a,9])++[9,0,1,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hcorr : Corridor X C (P++[a,9]) 9 :=
    returning_full_five_tail_corridor k R hk h (P++[a,9]) 9 hfive
  obtain ⟨Q1,_,Q3,_,_,_,_,hQ1,_,hQ3,_,_,_,_,hcQ1,hcQ3,_,_⟩ := hcorr.route
  have ha : a≤18 := by
    apply hW.source_bounded 0 (by decide) a
    rw [hroot]
    simp
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro x hx
    apply hW.source_bounded 0 (by decide) x
    rw [hroot]
    exact List.mem_append_left [a,9,9,0,1,1,4] hx)
  have hgate : (9+(a+c0)/10)/10=1 := by
    simpa only [exit_append,exitCarry,c0] using hcorr.root_gate.2
  have hqa : (a+c0)/10=1 := by omega
  let s := a%10
  have hs : s≤9 := by
    dsimp only [s]
    omega
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨V1,hV1⟩ := even_window_split P [9,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=V1++[s,9,10,1,2,5] := by
    have he := hV1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change V1++evenTail [a,9,9,0,1,1,4] c0 1 0=X 1++[5] at he
    rw [even_zero a c0 hqa] at he
    have hh : (V1++[s,9,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hprefix1 : Q1=V1++[s,9] := by
    have hh := hQ1.symm.trans h1
    have he : Q1++[10,1,2,5]=(V1++[s,9])++[10,1,2,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact List.append_cancel_right he
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro x hx
    apply hW.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [s,9,10,1,2,5] hx)
  have hafter1 : (9+(s+c1)/10)/10=0 := by
    rw [hprefix1] at hcQ1
    simpa only [exit_append,exitCarry,c1] using hcQ1
  have hqs : (s+c1)/10=0 := by omega
  let z := (s+c1)%10+(s+1)%10
  have hzpos : 1≤z := by
    dsimp only [z]
    omega
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨V2,hV2⟩ := odd_window_split V1 [s,9,10,1,2,5] (C 1) 5
  have h2 : X 2=V2++[z,9,0,3,4,10] := by
    have he := hV2.symm.trans hw1
    change V2++oddTail [s,9,10,1,2,5] c1 5=X 2++[10] at he
    rw [odd_one s c1 hqs] at he
    have hh : (V2++[z,9,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [z,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hz : z≤18 := by
    apply hW.source_bounded 2 (by decide) z
    rw [h2]
    simp
  let c2 := exitCarry V2 (C 2)
  have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
    intro x hx
    apply hW.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [z,9,0,3,4,10] hx)
  let q := (z+c2)/10
  let L := z%10+(9+q)%10
  have hq : q≤1 := by dsimp only [q]; omega
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨V3,hV3⟩ := even_window_split V2 [9,0,3,4,10] z (C 2) 1 0 9
  have h3 : X 3=V3++[L,9+q,3,7,5] := by
    have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change V3++evenTail [z,9,0,3,4,10] c2 1 0=X 3++[2] at he
    rw [even_two z c2 hq] at he
    have hh : (V3++[L,9+q,3,7,5])++[2]=X 3++[2] := by
      simpa only [L,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hprefix3 : Q3=V3++[L,9+q] := by
    have hh := hQ3.symm.trans h3
    have he : Q3++[3,7,5]=(V3++[L,9+q])++[3,7,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact List.append_cancel_right he
  let c3 := exitCarry V3 (C 3)
  have hafter3 : (9+q+(L+c3)/10)/10=0 := by
    rw [hprefix3] at hcQ3
    simpa only [exit_append,exitCarry,c3] using hcQ3
  have hq0 : q=0 := by omega
  have hsmall : z≤9 := by
    have hh : (z+c2)/10=0 := hq0
    omega
  have hL : L=z+9 := by
    dsimp only [L]
    rw [hq0,Nat.mod_eq_of_lt (by omega : z<10)]
    omega
  rw [hq0,hL] at hafter3
  omega

/-- No complete positive304*k return can have this full root suffix.
The physical bulk length guarantees a predecessor even for an empty
free-cap prefix; no extra minimum-width premise is imposed. -/
theorem returning_full_not_double_nine_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) : word 0++R 0≠P++[9,9,0,1,1,4] := by
  intro hroot
  have hbulk : (word 0).length=8 := rfl
  have hn : P≠[] := by
    intro hp
    have hl := congrArg List.length hroot
    simp only [List.length_append,hbulk,hp,List.length_cons,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨U,a,hP⟩
  · exact hn hz
  · rw [List.concat_eq_append] at hP
    apply predecessor_false k R hk h U a
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot

/-- The same exclusion when the doubled-nine suffix is specified inside
the free right cap. The entire physical bulk remains in its prefix. -/
theorem returning_cap_not_double_nine_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) : R 0≠P++[9,9,0,1,1,4] := by
  intro hroot
  apply returning_full_not_double_nine_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms returning_full_not_double_nine_tail
#print axioms returning_cap_not_double_nine_tail
end NeutralNineCap.EightBulkDoubleNineTail
