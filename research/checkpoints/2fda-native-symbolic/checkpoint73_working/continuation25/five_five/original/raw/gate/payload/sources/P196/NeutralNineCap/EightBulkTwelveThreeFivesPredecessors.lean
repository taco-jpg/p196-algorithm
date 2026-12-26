import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFiveFiveTwoCrop

/-! The actual opening rows force the coefficient before12,5,5,5,1,4
to be18. All prefix carries belong to the original returning family. -/
namespace NeutralNineCap.EightBulkTwelveThreeFivesPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkFiveFivePredecessors
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem quotient_bound (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem image0 (w c : Nat) (hw : w≤18) (hc : c≤1) :
    evenTail [w,12,5,5,5,1,4] c 1 0=
      [2+(w+c)/10+(w+1)%10,8,10,10,6,5,5] := by
  have hq := quotient_bound w c hw hc
  have hd : (12+(w+c)/10)/10=1 := by omega
  have hm : (12+(w+c)/10)%10=2+(w+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image1 (A c : Nat) (hA : A≤18) (hc : c≤1) :
    oddTail [A,8,10,10,6,5] c 5=
      [(A+c)%10+A%10,17+(A+c)/10,1,1,13,10,10] := by
  have hq := quotient_bound A c hA hc
  have hd : (8+(A+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (8+(A+c)/10)%10=8+(A+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem image2 (B c r : Nat)
    (hB : B≤18) (hc : c≤1) (hr : r≤1) :
    evenTail [B,17+r,1,1,13,10] c 1 0=
      [7+r+(B+c)/10+(B+1)%10,9+r,2,5,5,2] := by
  have hq := quotient_bound B c hB hc
  have hd : (17+r+(B+c)/10)/10=1 := by omega
  have hm : (17+r+(B+c)/10)%10=7+r+(B+c)/10 := by omega
  have hdr : (17+r)/10=1 := by omega
  have hmr : (17+r)%10=7+r := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hdr,hmr] <;> omega

private theorem image3 (F c : Nat) (hq : (F+c)/10=1) :
    oddTail [F,10,2,5,5] c 2=
      [(F+c)%10+(F+1)%10,1,5,10,10,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image4 (K c : Nat) (hK : K≤18) (hc : c≤1) :
    evenTail [K,1,5,10,10] c 0 4=
      [1+(K+c)/10+K%10,6,6,2,5] := by
  have hq := quotient_bound K c hK hc
  have hd : (1+(K+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(K+c)/10)%10=1+(K+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem root_image_bound (w c : Nat) (hw : w≤18) (hc : c≤1) :
    2+(w+c)/10+(w+1)%10≤12 := by
  have hq := quotient_bound w c hw hc
  have hm := Nat.mod_lt (w+1) (by decide : 0<10)
  omega

private theorem fifth_carry_forces_thirteen
    (F c3 K c4 D c5 : Nat) (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1)
    (hFcarry : (F+c3)/10=1)
    (hK : K=(F+c3)%10+(F+1)%10)
    (hD : D=1+(K+c4)/10+K%10)
    (hDcarry : (D+c5)/10=1) : 13≤F := by
  by_cases hF13 : 13≤F
  · exact hF13
  · have hF12 : F≤12 := by omega
    have hF9 : 9≤F := by omega
    by_cases h9 : F=9
    · have hc31 : c3=1 := by omega
      have hK0 : K=0 := by
        simpa only [h9,hc31,Nat.reduceAdd,Nat.reduceMod] using hK
      have hKq : (K+c4)/10=0 := by omega
      have hKm : K%10=0 := by rw [hK0]
      rw [hKq,hKm] at hD
      omega
    · have hF10 : 10≤F := by omega
      have hm : (F+c3)%10=F+c3-10 := by omega
      have hmn : (F+1)%10=F-9 := by omega
      have hK6 : K≤6 := by
        rw [hm,hmn] at hK
        omega
      have hKq : (K+c4)/10=0 := by omega
      have hKm : K%10=K := Nat.mod_eq_of_lt (by omega)
      rw [hKq,hKm] at hD
      omega

private theorem eleven_bounds_phase3
    (A c1 B c2 F : Nat) (hA : A≤11) (hc1 : c1≤1) (hc2 : c2≤1)
    (hcarry : (A+c1)/10=1)
    (hB : B=(A+c1)%10+A%10)
    (hF : F=8+(B+c2)/10+(B+1)%10) : F≤12 := by
  have hA9 : 9≤A := by omega
  by_cases h9 : A=9
  · have hc11 : c1=1 := by omega
    have hB9 : B=9 := by
      simpa only [h9,hc11,Nat.reduceAdd,Nat.reduceMod] using hB
    have hq : (B+c2)/10≤1 := by omega
    have hm : (B+1)%10=0 := by rw [hB9]
    rw [hm] at hF
    omega
  · have hA10 : 10≤A := by omega
    have hm1 : (A+c1)%10=A+c1-10 := by omega
    have hm0 : A%10=A-10 := by omega
    have hB3 : B≤3 := by
      rw [hm1,hm0] at hB
      omega
    have hq : (B+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (B+1)%10=B+1 := Nat.mod_eq_of_lt (by omega)
    rw [hq,hm] at hF
    omega

private theorem root_image_twelve (w c : Nat) (hw : w≤18) (hc : c≤1)
    (h : 2+(w+c)/10+(w+1)%10=12) : w=18 := by
  by_cases hs : w≤8
  · have hd : (w+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (w+1)%10=w+1 := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at h
    omega
  · by_cases h9 : w=9
    · have hq := quotient_bound w c hw hc
      have hm : (w+1)%10=0 := by rw [h9]
      rw [hm] at h
      omega
    · have hw10 : 10≤w := by omega
      have hd : (w+c)/10=1 := by omega
      have hm : (w+1)%10=w-9 := by omega
      rw [hd,hm] at h
      omega

/-- The original12 branch forces the genuine preceding coefficient to18.
The phase3 and phase5 prefix carries are taken from the same returned family. -/
theorem returning_full_twelve_three_fives_predecessor_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : word 0++R 0=P++[w,12,5,5,5,1,4]) : w=18 := by
  have hbase : word 0++R 0=(P++[w])++[12,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hroute := EightBulkFiveFiveTwoCrop.returning_three_fives_crop_routes
    k R hk h (P++[w]) 12 hbase
  rcases hroute with h10|⟨_,Q3,Q5,_,hQ3,hQ3carry,hQ5,hQ5carry,_,_⟩
  · exact False.elim ((by decide : ¬(12=10)) h10)
  · let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    change X 0=P++[w,12,5,5,5,1,4] at hroot
    change X 3=Q3++[10,2,5,5] at hQ3
    change X 5=Q5++[6,6,2] at hQ5
    have hw18 : w≤18 := hW.source_bounded 0 (by decide) w (by rw [hroot]; simp)
    let c0 := exitCarry P (C 0)
    have hc0 : c0≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 0 (by decide) P _ hroot
    let A := 2+(w+c0)/10+(w+1)%10
    have hA12 : A≤12 := root_image_bound w c0 hw18 hc0
    obtain ⟨P1,hw0⟩ := even_window_split P [12,5,5,5,1,4] w (C 0) 1 0 9
    have h1 : X 1=P1++[A,8,10,10,6,5] := by
      have he := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using hW.window0)
      change P1++evenTail [w,12,5,5,5,1,4] c0 1 0=X 1++[5] at he
      rw [image0 w c0 hw18 hc0] at he
      have hh : (P1++[A,8,10,10,6,5])++[5]=X 1++[5] := by
        simpa only [A,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c1 := exitCarry P1 (C 1)
    have hc1 : c1≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 1 (by decide) P1 _ h1
    let q1 := (A+c1)/10
    have hq1 : q1≤1 := quotient_bound A c1 (by omega) hc1
    let B := (A+c1)%10+A%10
    obtain ⟨P2,hw1⟩ := odd_window_split P1 [A,8,10,10,6,5] (C 1) 5
    have h2 : X 2=P2++[B,17+q1,1,1,13,10] := by
      have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
      change P2++oddTail [A,8,10,10,6,5] c1 5=X 2++[10] at he
      rw [image1 A c1 (by omega) hc1] at he
      have hh : (P2++[B,17+q1,1,1,13,10])++[10]=X 2++[10] := by
        simpa only [B,q1,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hB18 : B≤18 := hW.source_bounded 2 (by decide) B (by rw [h2]; simp)
    let c2 := exitCarry P2 (C 2)
    have hc2 : c2≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 2 (by decide) P2 _ h2
    let F := 7+q1+(B+c2)/10+(B+1)%10
    obtain ⟨P3,hw2⟩ := even_window_split P2 [17+q1,1,1,13,10] B (C 2) 1 0 9
    have h3 : X 3=P3++[F,9+q1,2,5,5] := by
      have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
      change P3++evenTail [B,17+q1,1,1,13,10] c2 1 0=X 3++[2] at he
      rw [image2 B c2 q1 hB18 hc2 hq1] at he
      have hh : (P3++[F,9+q1,2,5,5])++[2]=X 3++[2] := by
        simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hpair3 : (P3++[F])++[9+q1]=Q3++[10] := by
      have hh : ((P3++[F])++[9+q1])++[2,5,5]=(Q3++[10])++[2,5,5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using h3.symm.trans hQ3
      exact List.append_cancel_right hh
    have hq11 : q1=1 := by
      have hh := last_cell_eq _ _ _ _ hpair3
      omega
    have h3' : X 3=P3++[F,10,2,5,5] := by
      simpa only [hq11,Nat.reduceAdd] using h3
    have hQ3P : Q3=P3++[F] := by
      have hh : Q3++[10,2,5,5]=(P3++[F])++[10,2,5,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3'
      exact List.append_cancel_right hh
    let c3 := exitCarry P3 (C 3)
    have hc3 : c3≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 3 (by decide) P3 _ h3'
    have hcarry3 : (F+c3)/10=1 := by
      have hh := hQ3carry
      rw [hQ3P,exit_append] at hh
      change (F+c3)/10=1 at hh
      exact hh
    let K := (F+c3)%10+(F+1)%10
    obtain ⟨P4,hw3⟩ := odd_window_split P3 [F,10,2,5,5] (C 3) 2
    have h4 : X 4=P4++[K,1,5,10,10] := by
      have he := hw3.symm.trans (by simpa only [h3'] using hW.window3)
      change P4++oddTail [F,10,2,5,5] c3 2=X 4++[4] at he
      rw [image3 F c3 hcarry3] at he
      have hh : (P4++[K,1,5,10,10])++[4]=X 4++[4] := by
        simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hK18 : K≤18 := hW.source_bounded 4 (by decide) K (by rw [h4]; simp)
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 4 (by decide) P4 _ h4
    let D := 1+(K+c4)/10+K%10
    obtain ⟨P5,hw4⟩ := even_window_split P4 [1,5,10,10] K (C 4) 0 4 9
    have h5 : X 5=P5++[D,6,6,2] := by
      have he := hw4.symm.trans (by simpa only [h4,Nat.zero_add] using hW.window4)
      change P5++evenTail [K,1,5,10,10] c4 0 4=X 5++[5] at he
      rw [image4 K c4 hK18 hc4] at he
      have hh : (P5++[D,6,6,2])++[5]=X 5++[5] := by
        simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hQ5P : Q5=P5++[D] := by
      have hh : Q5++[6,6,2]=(P5++[D])++[6,6,2] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
      exact List.append_cancel_right hh
    let c5 := exitCarry P5 (C 5)
    have hc5 : c5≤1 :=
      existingGeneralFiveFivePrefixBound X C _ hW 5 (by decide) P5 _ h5
    have hcarry5 : (D+c5)/10=1 := by
      have hh := hQ5carry
      rw [hQ5P,exit_append] at hh
      change (D+c5)/10=1 at hh
      exact hh
    have hF13 : 13≤F :=
      fifth_carry_forces_thirteen F c3 K c4 D c5 hc3 hc4 hc5 hcarry3 rfl rfl hcarry5
    have hAeq : A=12 := by
      by_cases hA11 : A≤11
      · have hFformula : F=8+(B+c2)/10+(B+1)%10 := by
          dsimp only [F]
          rw [hq11]
        have hh := eleven_bounds_phase3 A c1 B c2 F hA11 hc1 hc2 hq11 rfl hFformula
        omega
      · omega
    exact root_image_twelve w c0 hw18 hc0 hAeq

theorem returning_cap_twelve_three_fives_predecessor_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (w : Nat)
    (hroot : R 0=P++[w,12,5,5,5,1,4]) : w=18 := by
  apply returning_full_twelve_three_fives_predecessor_eighteen k R hk h (word 0++P) w
  simp only [hroot,List.append_assoc]

theorem returning_full_twelve_three_fives_has_eighteen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[12,5,5,5,1,4]) :
    ∃ Q : List Nat, word 0++R 0=Q++[18,12,5,5,5,1,4] := by
  have hbulk : (word 0).length=8 := by rfl
  have hlen : 2≤P.length := by
    have hh := congrArg List.length hroot
    simp only [List.length_append,hbulk,List.length_cons,List.length_nil] at hh
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,w,hP⟩
  · rw [hz] at hlen
    exact False.elim ((by decide : ¬(2≤0)) hlen)
  · rw [List.concat_eq_append] at hP
    have hs : word 0++R 0=Q++[w,12,5,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hroot
    have hw := returning_full_twelve_three_fives_predecessor_eighteen k R hk h Q w hs
    exact ⟨Q,by simpa only [hw] using hs⟩

#print axioms returning_full_twelve_three_fives_predecessor_eighteen
#print axioms returning_cap_twelve_three_fives_predecessor_eighteen
#print axioms returning_full_twelve_three_fives_has_eighteen
end NeutralNineCap.EightBulkTwelveThreeFivesPredecessors
