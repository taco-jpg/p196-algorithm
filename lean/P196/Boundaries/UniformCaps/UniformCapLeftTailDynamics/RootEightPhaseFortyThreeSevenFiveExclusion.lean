import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveZeroCarry

/-! The same phase44 suffix has incompatible reverse1 outlets.
The complete residual equation supplies the essential nonempty suffix.
This excludes Q49.head5 and combines with accepted620 to force Q49.head7. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenFiveEarlierRows
open PhaseFortyThreeSevenFiveTenSources
open PhaseFortyThreeSevenFiveZeroCarry
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenFiveExclusion

/-- The actual reverse0 outlet links the source head to its aligned head.
The original source may have an empty following suffix. -/
theorem aligned_nine_ten_small_head
    (R S : List Nat) (hR : bounded R)
    (hHeads : R.headD 0=9 ∨ R.headD 0=10)
    (hRr : exitCarry R.reverse 0=1)
    (hSdef : S=N152CarrySeparation.NeutralRunInverse.aligned R 0 0) :
    S≠[] ∧ (S.headD 0=9 ∨ S.headD 0≤1) := by
  have hRne : R≠[] := by
    intro hn
    have hh := hRr
    simp only [hn,List.reverse_nil,exitCarry] at hh
    omega
  obtain ⟨r,K,hRword⟩ := List.exists_cons_of_ne_nil hRne
  have hK : bounded K := by
    intro x hx
    apply hR x
    rw [hRword]
    exact List.mem_cons_of_mem r hx
  have hz : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hquotient : (r+exitCarry K.reverse 0)/10=1 := by
    simpa only [hRword,List.reverse_cons,exit_append,exitCarry] using hRr
  have hr : r=9 ∨ r=10 := by
    simpa only [hRword,List.headD_cons] using hHeads
  have hSword :
      S=(r%10+(r+exitCarry K.reverse 0)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned K (r/10) 0 := by
    simpa only [hRword,aligned_cons,Nat.add_zero] using hSdef
  constructor
  · intro hn
    rw [hSword] at hn
    cases hn
  · simp only [hSword,List.headD_cons]
    rcases hr with hr9 | hr10
    · left
      omega
    · right
      omega

/-- The whole terminal16 relation forces W.tail nonempty. Its actual
head is at most8, so its actual reverse1 outlet is0. -/
theorem fifteen_following_tail_reverse_zero
    (S W : List Nat) (hS : bounded S) (hW : bounded W)
    (hSne : S≠[]) (hHeads : S.headD 0=9 ∨ S.headD 0≤1)
    (hmap : sevenFollowingResidual (15::S) 0=W++[16]) :
    exitCarry W.tail.reverse 1=0 := by
  have hlen : W.length=S.length+1 := by
    have hh := congrArg List.length hmap
    simp only [sevenFollowingResidual,List.length_zipWith,List.length_append,
      List.length_cons,List.length_nil,digits_length,List.length_reverse,
      Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
    omega
  have hWne : W≠[] := by
    intro hn
    have hh := hlen
    simp only [hn,List.length_nil] at hh
    omega
  obtain ⟨w,T,hWword⟩ := List.exists_cons_of_ne_nil hWne
  have hTlen : T.length=S.length := by
    have hh := hlen
    simp only [hWword,List.length_cons] at hh
    omega
  have hTne : T≠[] := by
    intro hn
    apply hSne
    apply List.length_eq_zero_iff.mp
    simpa only [hn,List.length_nil] using hTlen.symm
  obtain ⟨s,V,hSword⟩ := List.exists_cons_of_ne_nil hSne
  obtain ⟨t,U,hTword⟩ := List.exists_cons_of_ne_nil hTne
  have hU : bounded U := by
    intro x hx
    apply hW x
    rw [hWword,hTword]
    exact List.mem_cons_of_mem w (List.mem_cons_of_mem t hx)
  have hq : exitCarry S.reverse 0≤1 := exit_bound S.reverse 0 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have hu : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hreverse :
      (digits (15::S).reverse 0).reverse=
        ((15+exitCarry S.reverse 0)%10)::(digits S.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  have hhead : (s+1)%10+(15+exitCarry S.reverse 0)%10=t := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) hmap
    unfold sevenFollowingResidual at hh
    rw [hreverse] at hh
    simpa only [hSword,hWword,hTword,digits,List.cons_append,
      List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      Nat.reduceAdd,Nat.reduceDiv] using hh
  have hs : s=9 ∨ s≤1 := by
    simpa only [hSword,List.headD_cons] using hHeads
  have ht : t≤8 := by
    rcases hs with hs9 | hs1 <;> omega
  have hzero : (t+exitCarry U.reverse 1)/10=0 := by omega
  have hTzero : exitCarry T.reverse 1=0 := by
    simpa only [hTword,List.reverse_cons,exit_append,exitCarry] using hzero
  simpa only [hWword,List.tail_cons] using hTzero

/-- Recover the bounds from the same actual phase43 and phase45 words.
No fresh physical-bound assumption is added to the caller. -/
private theorem earlier_word_bounds
    (Q : Nat → List Nat) (hCont : SevenContinuationTrace Q)
    (L M W : List Nat)
    (h43 : Q 43=6::7::L) (h45 : Q 45=8::8::W)
    (hMdef : M=N152CarrySeparation.NeutralRunInverse.aligned L 0 0) :
    bounded L ∧ bounded M ∧ bounded W := by
  obtain ⟨hHead12,hSix,hRows,h50,h47,h5153,h4952,hActual⟩ := hCont
  obtain ⟨h39,h39r,h41,h41r,L0,U0,W0,V0,c,hQ43,hL0,hL0ne,hcdef,hcb,
    hQ44,hQ45,hU0,hU0ne,hUf,hUr,hUword,hW0,hW0ne,hWf,hWrb,hCimp,
    hVword,hV,hQ46,hFull46,hQ47inner,hQ48,hFull48,
    hFollowing,h46,h48,hLater⟩ := hActual
  have hLsame : L0=L :=
    (List.cons.inj (List.cons.inj (hQ43.symm.trans h43)).2).2
  have hUword0 : U0=8::W := (List.cons.inj (hQ45.symm.trans h45)).2
  have hL : bounded L := by simpa only [hLsame] using hL0
  have hW : bounded W := by
    intro x hx
    apply hU0 x
    rw [hUword0]
    exact List.mem_cons_of_mem 8 hx
  obtain ⟨hSixTail,L1,M1,c1,W1,hKinner,hL1,hL1ne,hL1f,hL1r,hc1,
    hM1def,hM1,hM1ne,hKAligned,hUinner,hW1,hW1ne,hW1f,hW1r,hciImp,
    h44res,hMW,hLW⟩ := hFollowing
  have hL1same : L1=L := (List.cons.inj hKinner).2.symm.trans hLsame
  have hM1same : M1=M := by
    have hh : M1=N152CarrySeparation.NeutralRunInverse.aligned L 0 0 := by
      simpa only [hL1same] using hM1def
    exact hh.trans hMdef.symm
  have hM : bounded M := by simpa only [hM1same] using hM1
  exact ⟨hL,hM,hW⟩

/-- The complete earlier trace requires the same W.tail reverse1 outlet1.
The zero-carry head rows force that nonempty suffix's outlet0. -/
theorem seven_five_zero_carry_impossible
    (Q : Nat → List Nat) (hEarlier : SevenFiveEarlierCompleteTrace Q)
    (hZero : SevenFiveZeroCarryTrace Q) : False := by
  have hCont := hEarlier.1.1
  obtain ⟨L,M,W,N,Z,Y,H,h43,h45,h46,h47,h48,h49,
    hMdef,hNdef,hYdef,h44,h46map,h48map,hMr,hRows⟩ := hEarlier.2.2
  have hBounds := earlier_word_bounds Q hCont L M W h43 h45 hMdef
  have hLhead : L.headD 0=7 := by
    simpa only [h43,List.tail_cons] using hZero.2.2.1
  have hLne : L≠[] := by
    intro hn
    have hh : (0:Nat)=7 := by
      simpa only [hn,List.headD_nil] using hLhead
    exact (by decide : (0:Nat)≠7) hh
  obtain ⟨l,R,hLword0⟩ := List.exists_cons_of_ne_nil hLne
  have hl : l=7 := by simpa only [hLword0,List.headD_cons] using hLhead
  have hLword : L=7::R := by simpa only [hl] using hLword0
  have hR : bounded R := by
    intro x hx
    apply hBounds.1 x
    rw [hLword]
    exact List.mem_cons_of_mem 7 hx
  have hSelected : exitCarry R.reverse 0=1 ∧
      W.headD 0=11 ∧ exitCarry W.tail.reverse 1=1 := by
    rcases hRows with h7 | h8
    · exact ⟨by simpa only [hLword,List.tail_cons] using h7.2.1,
        h7.2.2.2.1,h7.2.2.2.2.1⟩
    · have hbad : (7:Nat)=8 := hLhead.symm.trans h8.1
      exact False.elim ((by decide : (7:Nat)≠8) hbad)
  obtain ⟨d,T,m,V,k,K,hDword,hNword,hRword,hT,hV,hK,hVdef,hcut,hHeads⟩ :=
    hZero.2.2.2
  have hRhead : R.headD 0=k := by
    simpa only [h43,hLword,List.tail_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hRword
  have hk : k=9 ∨ k=10 := by
    rcases hHeads with ⟨hd,hz,hm,hk,hw⟩ | ⟨hd,hz,hm,hk,hw⟩ | ⟨hd,hz,hm,hk⟩
    · exact Or.inl hk
    · exact Or.inl hk
    · exact Or.inr hk
  have hRheads : R.headD 0=9 ∨ R.headD 0=10 := by
    rcases hk with hk9 | hk10
    · exact Or.inl (hRhead.trans hk9)
    · exact Or.inr (hRhead.trans hk10)
  let S := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
  have hMword : M=15::S := by
    simpa only [hLword,aligned_cons,hSelected.1,S,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMdef
  have hS : bounded S := by
    intro x hx
    apply hBounds.2.1 x
    rw [hMword]
    exact List.mem_cons_of_mem 15 hx
  have hSheads := aligned_nine_ten_small_head R S hR hRheads hSelected.1 rfl
  have hmap : sevenFollowingResidual (15::S) 0=W++[16] := by
    simpa only [hMword] using h44
  have hzero := fifteen_following_tail_reverse_zero S W hS hBounds.2.2
    hSheads.1 hSheads.2 hmap
  have hone := hSelected.2.2
  exact (by decide : (0:Nat)≠1) (hzero.symm.trans hone)

theorem seven_later_phase49_choices
    (Q : Nat → List Nat) (hCont : SevenContinuationTrace Q) :
    (Q 49).headD 0=2 ∨ (Q 49).headD 0=5 ∨ (Q 49).headD 0=7 := by
  obtain ⟨hHead12,hSix,hRows,h50,h47,h5153,h4952,hActual⟩ := hCont
  obtain ⟨h39,h39r,h41,h41r,L,U,W,V,c,hQ43,hL,hLne,hcdef,hcb,
    hQ44,hQ45,hU,hUne,hUf,hUr,hUword,hW,hWne,hWf,hWrb,hCimp,
    hVword,hV,hQ46,hFull46,hQ47inner,hQ48,hFull48,
    hFollowing,h46,h48,hLater⟩ := hActual
  rcases hLater with ⟨hc,hq,hr,ha,hb,hv,hz,hk⟩ |
      ⟨hc,hq,hr,ha,hb,hz,hk⟩ | ⟨hc,hq,hr,ha,hb,hz,hk⟩
  · exact Or.inl hz
  · exact Or.inr (Or.inl hz)
  · exact Or.inr (Or.inr hz)

theorem returning_phase43_seven_phase49_ne_five
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) : (Q 49).headD 0≠5 := by
  intro h5
  have hnew := returning_phase43_seven_five_zero_carry Q h hsix hp hk7 h5
  exact seven_five_zero_carry_impossible Q hnew.1.1 hnew.2.1

theorem returning_phase12_two_second9_seven_phase49_ne_five
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) : (Q 49).headD 0≠5 := by
  intro h5
  have hnew := returning_phase12_two_second9_seven_five_zero_carry
    Q h P hrow12 h9 hk7 h5
  exact seven_five_zero_carry_impossible Q hnew.1.2.1 hnew.2.1

/-- Retain the entire accepted620 parent before selecting the surviving
head7 row. No physical occurrence or complete K7 exclusion is asserted. -/
theorem returning_phase43_seven_phase49_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    (SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7 := by
  have hkeep := returning_phase43_seven_phase49_ne_two_earlier Q h hsix hp hk7
  have hne5 := returning_phase43_seven_phase49_ne_five Q h hsix hp hk7
  rcases seven_later_phase49_choices Q hkeep.1 with h2 | h5 | h7
  · exact False.elim (hkeep.2.2 h2)
  · exact False.elim (hne5 h5)
  · exact ⟨hkeep,h7⟩

theorem returning_phase12_two_second9_seven_phase49_seven
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    (SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7 := by
  have hkeep := returning_phase12_two_second9_seven_phase49_ne_two_earlier
    Q h P hrow12 h9 hk7
  have hne5 := returning_phase12_two_second9_seven_phase49_ne_five
    Q h P hrow12 h9 hk7
  rcases seven_later_phase49_choices Q hkeep.2.1 with h2 | h5 | h7
  · exact False.elim (hkeep.2.2.2 h2)
  · exact False.elim (hne5 h5)
  · exact ⟨hkeep,h7⟩

#print axioms aligned_nine_ten_small_head
#print axioms fifteen_following_tail_reverse_zero
#print axioms seven_five_zero_carry_impossible
#print axioms seven_later_phase49_choices
#print axioms returning_phase43_seven_phase49_ne_five
#print axioms returning_phase12_two_second9_seven_phase49_ne_five
#print axioms returning_phase43_seven_phase49_seven
#print axioms returning_phase12_two_second9_seven_phase49_seven
end PhaseFortyThreeSevenFiveExclusion
end UniformCapLeftTailDynamics
