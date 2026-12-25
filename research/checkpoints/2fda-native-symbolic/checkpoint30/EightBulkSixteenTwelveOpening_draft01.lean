import P196.NeutralNineCap.EightBulkTwelveOnePrefixProfile
import P196.NeutralNineCap.EightBulkSixteenTwelvePredecessors

/-! The first three original opening windows sharpen the actual closing
predecessor options for [16,12,1,4]. Both selected carries belong to
the same actual phase1 and phase3 prefixes. -/
namespace NeutralNineCap.EightBulkSixteenTwelveOpening
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem first_extended_formula (s c : Nat) (hs : s≤18) (hc : c≤1) :
    evenTail [s,16,12,1,4] c 1 0=
      [6+(s+c)/10+(s+1)%10,10,4,5,5] := by
  have hq : (s+c)/10≤1 := by omega
  have hd : (16+(s+c)/10)/10=1 := by omega
  have hm : (16+(s+c)/10)%10=6+(s+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem second_extended_formula (L c : Nat)
    (hq : (L+c)/10=0) :
    oddTail [L,10,4,5] c 5=
      [(L+c)%10+(L+1)%10,0,9,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem third_extended_formula (A c : Nat) (hA : A≤18) (hc : c≤1) :
    evenTail [A,0,9,10] c 1 0=
      [(A+c)/10+A%10,10,0,2] := by
  have hq : (A+c)/10≤1 := by omega
  have hd : ((A+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : ((A+c)/10)%10=(A+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem opening_selection
    (s c0 c1 c2 c3 L A B : Nat)
    (hsopts : s≤3 ∨ s=9)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1)
    (hL : L=6+(s+c0)/10+(s+1)%10)
    (hcarry1 : (L+c1)/10=0)
    (hA : A=(L+c1)%10+(L+1)%10)
    (hB : B=(A+c2)/10+A%10)
    (hcarry3 : (B+c3)/10=1) : s=1 ∨ s=2 := by
  have hsmall : L+c1<10 := by omega
  rcases hsopts with hs|hs
  · have hq0 : (s+c0)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm0 : (s+1)%10=s+1 := Nat.mod_eq_of_lt (by omega)
    have hLs : L=s+7 := by omega
    have hs2 : s≤2 := by omega
    by_cases hs0 : s=0
    · have hL7 : L=7 := by omega
      have hm1 : (L+c1)%10=7+c1 := by omega
      have hm1' : (L+1)%10=8 := by omega
      have hA' : A=15+c1 := by omega
      have hq2 : (A+c2)/10=1 := by omega
      have hm2 : A%10=5+c1 := by omega
      have hB' : B=6+c1 := by omega
      omega
    · omega
  · have hq0 : (s+c0)/10=c0 := by omega
    have hm0 : (s+1)%10=0 := by omega
    have hLs : L=6+c0 := by omega
    have hm1 : (L+c1)%10=L+c1 := Nat.mod_eq_of_lt hsmall
    have hm1' : (L+1)%10=L+1 := Nat.mod_eq_of_lt (by omega)
    have hA' : A=13+2*c0+c1 := by omega
    have hq2 : (A+c2)/10=1 := by omega
    have hm2 : A%10=3+2*c0+c1 := by omega
    have hB' : B=4+2*c0+c1 := by omega
    omega

/-- This opening argument keeps the closing alternatives explicit. -/
private theorem opening_predecessor_one_or_two
    (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J)
    (P : List Nat) (s : Nat) (hsopts : s≤3 ∨ s=9)
    (hroot : X 0=P++[s,16,12,1,4])
    (hprofile : EightBulkTwelveOnePrefixProfile.PrefixProfile X C 16) :
    s=1 ∨ s=2 := by
  obtain ⟨Q1,Q3,hQ1,hQ1carry,hQ3,hQ3carry⟩ :
      ∃ Q1 Q3, X 1=Q1++[10,4,5] ∧ exitCarry Q1 (C 1)=0 ∧
        X 3=Q3++[10,0] ∧ exitCarry Q3 (C 3)=1 := by
    unfold EightBulkTwelveOnePrefixProfile.PrefixProfile at hprofile
    rcases hprofile with ⟨_,hp⟩|⟨hf,_⟩|⟨hf,_⟩
    · exact hp
    · omega
    · omega
  have hs : s≤18 := h.source_bounded 0 (by decide) s (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (h.low_binary 0 (by decide)) (by
    intro z hz
    apply h.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left _ hz)
  let L := 6+(s+c0)/10+(s+1)%10
  obtain ⟨P1,hw0⟩ := even_window_split P [16,12,1,4] s (C 0) 1 0 (J 0)
  have h1 : X 1=P1++[L,10,4,5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [s,16,12,1,4] c0 1 0=X 1++[5] at hh
    rw [first_extended_formula s c0 hs hc0] at hh
    have hh' : (P1++[L,10,4,5])++[5]=X 1++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ1eq : Q1=P1++[L] := by
    have hh : Q1++[10,4,5]=(P1++[L])++[10,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide)) (by
    intro z hz
    apply h.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left _ hz)
  have hcarry1 : (L+c1)/10=0 := by
    rw [hQ1eq,exit_append] at hQ1carry
    exact hQ1carry
  let A := (L+c1)%10+(L+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [L,10,4,5] (C 1) 5
  have h2 : X 2=P2++[A,0,9,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [L,10,4,5] c1 5=X 2++[10] at hh
    rw [second_extended_formula L c1 hcarry1] at hh
    have hh' : (P2++[A,0,9,10])++[10]=X 2++[10] := by
      simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hA : A≤18 := h.source_bounded 2 (by decide) A (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide)) (by
    intro z hz
    apply h.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left _ hz)
  let B := (A+c2)/10+A%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [0,9,10] A (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[B,10,0] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using h.window2)
    change P3++evenTail [A,0,9,10] c2 1 0=X 3++[2] at hh
    rw [third_extended_formula A c2 hA hc2] at hh
    have hh' : (P3++[B,10,0])++[2]=X 3++[2] := by
      simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ3eq : Q3=P3++[B] := by
    have hh : Q3++[10,0]=(P3++[B])++[10,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (h.low_binary 3 (by decide)) (by
    intro z hz
    apply h.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left _ hz)
  have hcarry3 : (B+c3)/10=1 := by
    rw [hQ3eq,exit_append] at hQ3carry
    exact hQ3carry
  exact opening_selection s c0 c1 c2 c3 L A B hsopts
    hc0 hc1 hc2 hc3 rfl hcarry1 rfl rfl hcarry3

theorem returning_full_sixteen_twelve_predecessor_one_or_two
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat)
    (hroot : word 0++R 0=P++[s,16,12,1,4]) : s=1 ∨ s=2 := by
  have hsopts :=
    EightBulkSixteenTwelvePredecessors.returning_full_sixteen_twelve_predecessor_options
      k R hk h P s hroot
  have hshort : word 0++R 0=(P++[s])++[16,12,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hprofile := EightBulkTwelveOnePrefixProfile.returning_full_twelve_one_prefix_profile
    k R hk h (P++[s]) 16 hshort
  exact opening_predecessor_one_or_two _ _ _
    (existingClosingOpeningWindows k R hk h) P s hsopts hroot hprofile

theorem returning_cap_sixteen_twelve_predecessor_one_or_two
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (s : Nat) (hroot : R 0=P++[s,16,12,1,4]) : s=1 ∨ s=2 := by
  apply returning_full_sixteen_twelve_predecessor_one_or_two k R hk h (word 0++P) s
  simp only [hroot,List.append_assoc]

#print axioms returning_full_sixteen_twelve_predecessor_one_or_two
#print axioms returning_cap_sixteen_twelve_predecessor_one_or_two
end NeutralNineCap.EightBulkSixteenTwelveOpening
