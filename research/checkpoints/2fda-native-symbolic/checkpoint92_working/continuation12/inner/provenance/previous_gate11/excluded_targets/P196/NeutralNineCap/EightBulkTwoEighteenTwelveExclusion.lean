import P196.NeutralNineCap.EightBulkCorridorMiddle
import P196.NeutralNineCap.EightBulkTwoEighteenTwelveProfile
import P196.NeutralNineCap.EightBulkFirstCropFive
import P196.NeutralNineCap.EightBulkPhaseFiveOneTwo

/-! Exclude the original [2,18,12,1,4] branch using actual predecessor
coefficients. The first crop and the phase5 corridor use the same original
rows and prefixes; no cropped word is treated as a new return. -/
namespace NeutralNineCap.EightBulkTwoEighteenTwelveExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem phase2_formula (d c : Nat) (hd : d≤18) (hc : c≤1) :
    evenTail [d,4,5,9,10] c 1 0=
      [4+(d+c)/10+d%10,9,15,0,2] := by
  have hq : (d+c)/10≤1 := by omega
  have hd4 : (4+(d+c)/10)/10=0 := by omega
  have hm4 : (4+(d+c)/10)%10=4+(d+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd4,hm4]

private theorem phase3_formula (a c : Nat) (hq : (a+c)/10=0) :
    oddTail [a,9,15,0] c 2=
      [(a+c)%10+(a+1)%10,9,10,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem phase3_output_lower (a c K : Nat)
    (ha : 4≤a) (hc : c≤1) (hq : (a+c)/10=0)
    (hK : K=(a+c)%10+(a+1)%10) : 9≤K := by
  have hsmall : a+c<10 := by omega
  have hm : (a+c)%10=a+c := by omega
  by_cases ha9 : a=9
  · have hc0 : c=0 := by omega
    have hm1 : (a+1)%10=0 := by omega
    omega
  · have ha8 : a≤8 := by omega
    have hm1 : (a+1)%10=a+1 := by omega
    omega

private theorem phase4_formula (K c : Nat) (hK : K≤18) (hc : c≤1) :
    evenTail [K,9,10,1] c 0 4=
      [(9+(K+c)/10)%10+(K+1)%10,(K+c)/10,2,5] := by
  have hq : (K+c)/10≤1 := by omega
  have hd9 : (9+(K+c)/10)/10=(K+c)/10 := by omega
  have hd10 : (10+(K+c)/10)/10=1 := by omega
  have hm10 : (10+(K+c)/10)%10=(K+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd9,hd10,hm10]

private theorem phase6_formula (c : Nat) (hc : c≤1) :
    evenTail [9,1,4] c 1 0=[10+(9+c)/10,5,5] := by
  have hq : (9+c)/10≤1 := by omega
  have hd : (1+(9+c)/10)/10=0 := by omega
  have hm : (1+(9+c)/10)%10=1+(9+c)/10 := by omega
  have he : 1+(9+c)/10+9=10+(9+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm,he]

private theorem actual_profile_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (Q2 Q3 Q5 : List Nat) (W : Nat)
    (hroot2 : word 2++R 2=Q2++[4,5,9,10])
    (hroot3 : word 3++R 3=Q3++[9,15,0])
    (hcarry3 : exitCarry Q3 0=0)
    (hroot5 : word 5++R 5=Q5++[W,2])
    (hcarry5 : exitCarry Q5 0=1) : False := by
  have ow := existingClosingOpeningWindows k R hk h
  have hQ2ne : Q2≠[] := by
    intro hz
    have hl := congrArg List.length hroot2
    have hword : (word 2).length=8 := by decide
    simp only [List.length_append,hword,hz,List.length_cons,List.length_nil] at hl
    omega
  obtain ⟨S2,d,hQ2⟩ : ∃ S2 d, Q2=S2++[d] := by
    rcases List.eq_nil_or_concat Q2 with hz|⟨S2,d,hd⟩
    · exact False.elim (hQ2ne hz)
    · exact ⟨S2,d,by simpa only [List.concat_eq_append] using hd⟩
  have hsource2 : word 2++R 2=S2++[d,4,5,9,10] := by
    simpa only [hQ2,List.append_assoc,List.singleton_append] using hroot2
  have hd : d≤18 := ow.source_bounded 2 (by decide) d (by rw [hsource2]; simp)
  let c2 := exitCarry S2 1
  have hc2 : c2≤1 := exit_bound S2 1 (by decide) (by
    intro z hz
    apply ow.source_bounded 2 (by decide) z
    rw [hsource2]
    exact List.mem_append_left _ hz)
  let a := 4+(d+c2)/10+d%10
  have ha4 : 4≤a := by dsimp only [a]; omega
  obtain ⟨S3,hw2⟩ := even_window_split S2 [4,5,9,10] d 1 1 0 9
  have h3 : word 3++R 3=S3++[a,9,15,0] := by
    have hh := hw2.symm.trans (by simpa only [hsource2,Nat.zero_add] using ow.window2)
    change S3++evenTail [d,4,5,9,10] c2 1 0=(word 3++R 3)++[2] at hh
    rw [phase2_formula d c2 hd hc2] at hh
    have hh' : (S3++[a,9,15,0])++[2]=(word 3++R 3)++[2] := by
      simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hQ3 : Q3=S3++[a] := by
    have hh : Q3++[9,15,0]=(S3++[a])++[9,15,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hroot3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry S3 0
  have hc3 : c3≤1 := exit_bound S3 0 (by decide) (by
    intro z hz
    apply ow.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left _ hz)
  have hqa : (a+c3)/10=0 := by
    rw [hQ3,exit_append] at hcarry3
    exact hcarry3
  let K := (a+c3)%10+(a+1)%10
  have hKge : 9≤K := phase3_output_lower a c3 K ha4 hc3 hqa rfl
  obtain ⟨S4,hw3⟩ := odd_window_split S3 [a,9,15,0] 0 2
  have h4 : word 4++R 4=S4++[K,9,10,1] := by
    have hh := hw3.symm.trans (by simpa only [h3] using ow.window3)
    change S4++oddTail [a,9,15,0] c3 2=(word 4++R 4)++[4] at hh
    rw [phase3_formula a c3 hqa] at hh
    have hh' : (S4++[K,9,10,1])++[4]=(word 4++R 4)++[4] := by
      simpa only [K,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hK : K≤18 := ow.source_bounded 4 (by decide) K (by rw [h4]; simp)
  let c4 := exitCarry S4 1
  have hc4 : c4≤1 := exit_bound S4 1 (by decide) (by
    intro z hz
    apply ow.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left _ hz)
  let q := (K+c4)/10
  have hq : q≤1 := by dsimp only [q]; omega
  let D := (9+q)%10+(K+1)%10
  obtain ⟨S5,hw4⟩ := even_window_split S4 [9,10,1] K 1 0 4 9
  have h5 : word 5++R 5=S5++[D,q,2] := by
    have hh := hw4.symm.trans (by simpa only [h4] using ow.window4)
    change S5++evenTail [K,9,10,1] c4 0 4=(word 5++R 5)++[5] at hh
    rw [phase4_formula K c4 hK hc4] at hh
    have hh' : (S5++[D,q,2])++[5]=(word 5++R 5)++[5] := by
      simpa only [D,q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hqW : W=q := by
    have hh : (Q5++[W])++[2]=((S5++[D])++[q])++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot5.symm.trans h5
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) (List.append_cancel_right hh)
    simpa only [List.getLastD_concat] using hlast
  have hQ5 : Q5=S5++[D] := by
    have hh : Q5++[q,2]=(S5++[D])++[q,2] := by
      simpa only [hqW,List.append_assoc,List.singleton_append] using hroot5.symm.trans h5
    exact List.append_cancel_right hh
  let c5 := exitCarry S5 0
  have hc5 : c5≤1 := exit_bound S5 0 (by decide) (by
    intro z hz
    apply ow.source_bounded 5 (by decide) z
    rw [h5]
    exact List.mem_append_left _ hz)
  have hDcarry : (D+c5)/10=1 := by
    rw [hQ5,exit_append] at hcarry5
    exact hcarry5
  have e5 : Accept (rightFrameAtCut 0 5)
      (wordAt 0 5++R 5) (wordAt 0 6++R 6) := by
    change Accept (rightFrameAt 5) (word 5++R 5) (word 6++R 6)
    exact existingCorridorActualEdge k R hk h 5 (by decide)
  have e6 : Accept (rightFrameAtCut 0 6)
      (wordAt 0 6++R 6) (wordAt 0 7++R 7) := by
    change Accept (rightFrameAt 6) (word 6++R 6) (word 7++R 7)
    exact existingCorridorActualEdge k R hk h 6 (by decide)
  have e7 : Accept (rightFrameAtCut 0 7)
      (wordAt 0 7++R 7) (wordAt 0 8++R 8) := by
    change Accept (rightFrameAt 7) (word 7++R 7) (word 8++R 8)
    exact existingCorridorActualEdge k R hk h 7 (by decide)
  have e8 : Accept (rightFrameAtCut 0 8)
      (wordAt 0 8++R 8) (wordAt 0 9++R 9) := by
    change Accept (rightFrameAt 8) (word 8++R 8) (word 9++R 9)
    exact existingCorridorActualEdge k R hk h 8 (by decide)
  have e9 : Accept (rightFrameAtCut 0 9)
      (wordAt 0 9++R 9) (wordAt 0 10++R 10) := by
    change Accept (rightFrameAt 9) (word 9++R 9) (word 10++R 10)
    exact existingCorridorActualEdge k R hk h 9 (by decide)
  have e10 : Accept (rightFrameAtCut 0 10)
      (wordAt 0 10++R 10) (wordAt 0 11++R 11) := by
    change Accept (rightFrameAt 10) (word 10++R 10) (word 11++R 11)
    exact existingCorridorActualEdge k R hk h 10 (by decide)
  have e11 : Accept (rightFrameAtCut 0 11)
      (wordAt 0 11++R 11) (wordAt 0 12++R 12) := by
    change Accept (rightFrameAt 11) (word 11++R 11) (word 12++R 12)
    exact existingCorridorMiddleEdge k R hk h 11 (by decide)
  have e12 : Accept (rightFrameAtCut 0 12)
      (wordAt 0 12++R 12) (wordAt 0 13++R 13) := by
    change Accept (rightFrameAt 12) (word 12++R 12) (word 13++R 13)
    exact existingCorridorMiddleEdge k R hk h 12 (by decide)
  have hqcases : q=0 ∨ q=1 := by omega
  rcases hqcases with hq0|hq1
  · have hK9 : K=9 := by
      dsimp only [q] at hq0
      omega
    have hD9 : D=9 := by
      simp only [D,hq0,hK9,Nat.reduceAdd,Nat.reduceMod]
    have hc51 : c5=1 := by omega
    have hs5 : word 5++R 5=S5++[9,0,2] := by
      simpa only [hD9,hq0] using h5
    obtain ⟨S6,hw5⟩ := odd_window_split S5 [9,0,2] 0 5
    have hs6 : word 6++R 6=S6++[9,1,4] := by
      have hh := hw5.symm.trans (by simpa only [hs5] using ow.window5)
      change S6++oddTail [9,0,2] c5 5=(word 6++R 6)++[10] at hh
      have hf : oddTail [9,0,2] 1 5=[9,1,4,10] := by decide
      rw [hc51,hf] at hh
      have hh' : (S6++[9,1,4])++[10]=(word 6++R 6)++[10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right hh').symm
    let c6 := exitCarry S6 1
    have hc6 : c6≤1 := exit_bound S6 1 (by decide) (by
      intro z hz
      apply ow.source_bounded 6 (by decide) z
      rw [hs6]
      exact List.mem_append_left _ hz)
    let b := 10+(9+c6)/10
    have hb : 10≤b := by dsimp only [b]; omega
    obtain ⟨S7,hw6⟩ := even_window_split S6 [1,4] 9 1 1 0 9
    have hs7 : word 7++R 7=S7++[b,5] := by
      have hh := hw6.symm.trans (by simpa only [hs6,Nat.zero_add] using ow.window6)
      change S7++evenTail [9,1,4] c6 1 0=(word 7++R 7)++[5] at hh
      rw [phase6_formula c6 hc6] at hh
      have hh' : (S7++[b,5])++[5]=(word 7++R 7)++[5] := by
        simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right hh').symm
    have hfirst : wordAt 0 7++R 7=(S7++[b])++[5] := by
      change word 7++R 7=(S7++[b])++[5]
      simpa only [List.append_assoc,List.singleton_append] using hs7
    obtain ⟨V7,b7,_V8,_V9,_V10,_z,_u,hrow7,hb7,_⟩ :=
      EightBulkFirstCropFive.first_crop_five_extension 0
        (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
        (S7++[b]) hfirst e7 e8 e9 e10 e11 e12
    have heq : b=b7 := by
      have hh : (S7++[b])++[5]=(V7++[b7])++[5] := by
        simpa only [List.append_assoc,List.singleton_append] using hs7.symm.trans hrow7
      have hl := congrArg (fun L : List Nat => L.getLastD 0) (List.append_cancel_right hh)
      simpa only [List.getLastD_concat] using hl
    rcases hb7 with ⟨hb2,_⟩|⟨hb4,_⟩|⟨hb6,_⟩ <;> omega
  · have hDsmall : D≤9 := by
      have hm : (K+1)%10<10 := Nat.mod_lt _ (by decide)
      have hD : D=(K+1)%10 := by
        simp only [D,hq1,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
      omega
    have hs5 : word 5++R 5=S5++[D,1,2] := by
      simpa only [hq1] using h5
    have hone : wordAt 0 5++R 5=(S5++[D])++[1,2] := by
      change word 5++R 5=(S5++[D])++[1,2]
      simpa only [List.append_assoc,List.singleton_append] using hs5
    have honecarry : exitCarry (S5++[D]) (lowInAt 0 5)=1 := by
      change exitCarry (S5++[D]) 0=1
      simpa only [hQ5] using hcarry5
    obtain ⟨V5,d5,_V6,_u,_V7,_V8,_V9,_V10,hrow5,hd5,_⟩ :=
      EightBulkPhaseFiveOneTwo.phase5_one_two_corridor 0
        (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
        (S5++[D]) hone honecarry e5 e6 e7 e8 e9 e10 e11 e12
    have heq : D=d5 := by
      have hh : (S5++[D])++[1,2]=(V5++[d5])++[1,2] := by
        simpa only [List.append_assoc,List.singleton_append] using hs5.symm.trans hrow5
      have hl := congrArg (fun L : List Nat => L.getLastD 0) (List.append_cancel_right hh)
      simpa only [List.getLastD_concat] using hl
    rcases hd5 with ⟨hd12,_,_⟩|⟨hd16,_,_⟩ <;> omega

theorem returning_full_not_two_eighteen_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[2,18,12,1,4]) : False := by
  obtain ⟨P2,P3,P5,W,h2,h3,hc3,h5,_hW,hc5⟩ :=
    EightBulkTwoEighteenTwelveProfile.returning_full_two_eighteen_twelve_profile k R hk h P hroot
  exact actual_profile_impossible k R hk h P2 P3 P5 W h2 h3 hc3 h5 hc5

theorem returning_cap_not_two_eighteen_twelve
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[2,18,12,1,4]) : False := by
  apply returning_full_not_two_eighteen_twelve k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_two_eighteen_twelve
#print axioms returning_cap_not_two_eighteen_twelve
end NeutralNineCap.EightBulkTwoEighteenTwelveExclusion
