import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources

/-!
The original K7 producer already fixes Q47=16::11::K and the complete
phase48 residual.  Its selected following reverse port one, together
with the actual Q49 third coefficient twelve, forces K.head=8.
No Q47-arrival premise, K3 conversion, or reconstructed original D7
attachment is used.  The following-port-zero arm is not excluded.
SOURCE_ONLY_NATIVE_PENDING.
-/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyEightTwelvePositiveFollowingEight

private theorem reverse_digits_cons (n : Nat) (D : List Nat) (i : Nat) :
    (digits (n::D).reverse i).reverse =
      ((n+exitCarry D.reverse i)%10)::(digits D.reverse i).reverse := by
  simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
    List.reverse_nil,List.nil_append,List.append_nil,List.cons_append]

private theorem positive_following_twelve_scalar
    (j t : Nat) (hj : j≤8) (ht : t≤1)
    (h : 12=(2*j+2)%10+(3+(2*j+2+t)/10)%10) : j=8 := by
  have hq : (2*j+2+t)/10≤1 := by omega
  have hm : (3+(2*j+2+t)/10)%10=3+(2*j+2+t)/10 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hm] at h
  have hjCases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨
      j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  rcases hjCases with hjc|hjc|hjc|hjc|hjc|hjc|hjc|hjc|hjc <;>
    rcases htCases with htc|htc <;>
    subst j <;> subst t <;>
    simp only [Nat.reduceMul,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at h <;>
    omega

/-- The reverse-one following port belongs to the literal tail of K.
The full phase48 equation retains its terminal4 and both actual words. -/
theorem phase48_three_twelve_positive_following_eight
    (K D R : List Nat) (hK : bounded K) (hD : bounded D)
    (hKne : K≠[]) (hRne : R≠[])
    (hKr : exitCarry K.reverse 1=0)
    (hFollowing : exitCarry K.tail.reverse 1=1)
    (hTwelve : R.headD 0=12)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned K 1 1)
    (hMap : sevenPhase48Residual (3::D) 14=(8::R)++[4]) :
    K.headD 0=8 := by
  obtain ⟨j,A,hKword⟩ := List.exists_cons_of_ne_nil hKne
  have hAr : exitCarry A.reverse 1=1 := by
    simpa only [hKword,List.tail_cons] using hFollowing
  have hjq : (j+1)/10=0 := by
    simpa only [hKword,List.reverse_cons,exit_append,exitCarry,hAr] using hKr
  have hj : j≤8 := by omega
  have hjm : (j+1)%10=j+1 := Nat.mod_eq_of_lt (by omega)
  have hjd : (j+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hsum : (j+1)+(j+1)=2*j+2 := by omega
  have hDcons :
      D=(2*j+2)::N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
    have hh := hDword.trans
      (congrArg (fun W : List Nat =>
        N152CarrySeparation.NeutralRunInverse.aligned W 1 1) hKword)
    simpa only [aligned_cons,hAr,hjm,hjd,hsum] using hh
  have hE : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) := by
    intro x hx
    apply hD x
    rw [hDcons]
    exact List.mem_cons_of_mem (2*j+2) hx
  let t := exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0
  have ht : t≤1 := exit_bound
    (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 0
    (by decide) (fun x hx => hE x (List.mem_reverse.mp hx))
  have hDr : exitCarry D.reverse 0=(2*j+2+t)/10 := by
    rw [hDcons] <;>
      simp only [List.reverse_cons,exit_append,exitCarry,t]
  obtain ⟨r,Z,hRword⟩ := List.exists_cons_of_ne_nil hRne
  have hFull := hMap
  unfold sevenPhase48Residual at hFull
  rw [reverse_digits_cons 3 D 0] at hFull
  have hh := congrArg (fun W : List Nat => W.tail.headD 0) hFull
  have hHead :
      R.headD 0=(2*j+2)%10+(3+exitCarry D.reverse 0)%10 := by
    simpa only [hDcons,hRword,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using hh.symm
  have hScalar : 12=(2*j+2)%10+(3+(2*j+2+t)/10)%10 := by
    simpa only [hDr] using hTwelve.symm.trans hHead
  have hj8 := positive_following_twelve_scalar j t hj ht hScalar
  simpa only [hKword,List.headD_cons] using hj8

/-- Preserve both complete accepted records and use their SAME suffixes.
The selected port is the original Q47.drop3 port, not an image carry. -/
theorem seven_eight_twelve_positive_following_phase47_eight
    (Q : Nat → List Nat)
    (hEven : SevenEvenOpeningTrace Q)
    (hOpening : SevenEightOpeningFacts Q)
    (hEight : (Q 49).tail.headD 0=8)
    (hTwelve : (Q 49).tail.tail.headD 0=12)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=1) :
    SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q ∧
      Q 47=16::11::8::(Q 47).drop 3 := by
  have hEvenKeep := hEven
  have hOpeningKeep := hOpening
  obtain ⟨w,q,n,r,y,e,h,P,A,K,D,R,h45,h46,h47,h48,h49,
    hP,hA,hK,hD,hR,hPne,hAne,hKne,hDne,hRne,hq,hr,he,
    hqb,hrb,heb,hPf,hKf,hRf,hAword,hDword,hMap46,hMap48,
    hAP,hKP,hDK,hRK,hRows⟩ := hEven
  obtain ⟨h45Five,h43Heads,h44Nine,h44Reverse,h45Following,
    h46Eleven,h47Eleven,h47Reverse,h48Three,h48Reverse,h49Reverse⟩ := hOpening
  have hn : n=11 := by
    simpa only [h47,List.tail_cons,List.headD_cons] using h47Eleven
  have hy : y=3 := by
    simpa only [h48,List.tail_cons,List.headD_cons] using h48Three
  have hh : h=8 := by
    simpa only [h49,List.tail_cons,List.headD_cons] using hEight
  have hKr : exitCarry K.reverse 1=0 := by
    simpa only [h47,List.tail_cons] using h47Reverse
  have hDropK : (Q 47).drop 3=K.tail := by
    rw [h47] <;> cases K <;> rfl
  have hKFollowing : exitCarry K.tail.reverse 1=1 :=
    (congrArg (fun W : List Nat => exitCarry W.reverse 1) hDropK).symm.trans hFollowing
  have hR12 : R.headD 0=12 := by
    simpa only [h49,List.tail_cons] using hTwelve
  have hMap : sevenPhase48Residual (3::D) 14=(8::R)++[4] := by
    simpa only [hy,hh] using hMap48
  have hK8 := phase48_three_twelve_positive_following_eight
    K D R hK hD hKne hRne hKr hKFollowing hR12 hDword hMap
  have hKword : K=8::K.tail := by
    cases hKcase : K with
    | nil => exact False.elim (hKne hKcase)
    | cons k L =>
      have hk : k=8 := by
        simpa only [hKcase,List.headD_cons] using hK8
      simpa only [hKcase,List.tail_cons,hk]
  have h47n : Q 47=16::11::K := by
    simpa only [hn] using h47
  have h47word : Q 47=16::11::8::K.tail :=
    h47n.trans (congrArg (fun W : List Nat => 16::11::W) hKword)
  have hDrop : (Q 47).drop 3=K.tail := by
    simpa only [List.drop_succ_cons,List.drop_zero] using
      congrArg (fun W : List Nat => W.drop 3) h47word
  exact ⟨hEvenKeep,hOpeningKeep,
    h47word.trans (congrArg (fun W : List Nat => 16::11::8::W) hDrop.symm)⟩

/-- Actual original-K7 guards are passed directly to the accepted producer.
The existing selected following port remains explicit.  The conclusion
does not cover its complementary zero-port arm. -/
theorem returning_phase49_twelve_positive_following_phase47_eight
    (Q : Nat → List Nat) (hReturn : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (hEight : (Q 49).tail.headD 0=8)
    (hTwelve : (Q 49).tail.tail.headD 0=12)
    (hFollowing : exitCarry ((Q 47).drop 3).reverse 1=1) :
    SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q ∧
      Q 47=16::11::8::(Q 47).drop 3 := by
  have hKeep := returning_phase43_seven_eight_opening_five
    Q hReturn hsix hp hk7 hEight
  exact seven_eight_twelve_positive_following_phase47_eight Q
    hKeep.2.2.1 hKeep.2.2.2 hEight hTwelve hFollowing

#print axioms phase48_three_twelve_positive_following_eight
#print axioms seven_eight_twelve_positive_following_phase47_eight
#print axioms returning_phase49_twelve_positive_following_phase47_eight

end PhaseFortyEightTwelvePositiveFollowingEight
end UniformCapLeftTailDynamics
