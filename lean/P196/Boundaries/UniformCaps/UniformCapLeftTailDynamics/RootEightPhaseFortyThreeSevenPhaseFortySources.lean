import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenFiveEarlierRows

/-! The complete phase40 terminal10 equation restricts the same physical
Q41 double tail. This is separate from its phase42 preimage classification.
The original K7 and head5 predicates remain available as literal conjuncts. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyHeadExclusion PhaseFortyOneFortyFiveComplete
open PhaseThirtyThreeTwelveFortyFiveHeads PhaseThirtyThreeTwelveCoupledTrace
open PhaseThirtyNineFiveSixSources PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseFortyThreeSevenFiveEarlierRows
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenPhaseFortySources

def phase40AfterFourteen (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[4+exitCarry B 1])
    ((4+exitCarry B.reverse 1)::(digits B.reverse 1).reverse)

def phase40FourteenTail (b : Nat) (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D ((b+1)/10)++[4+exitCarry D ((b+1)/10)])
    (((b+exitCarry D.reverse 1)%10)::(digits D.reverse 1).reverse)

private theorem phase40_two_fourteen_factor
    (B : List Nat) (hBr : exitCarry B.reverse 1≤1) :
    phase40Prefix (2::14::B)=10::7::phase40AfterFourteen B := by
  have hc : exitCarry B.reverse 1=0 ∨ exitCarry B.reverse 1=1 := by omega
  rcases hc with hc | hc
  all_goals
    have htwo := ffba_twelve_nine_nine_reverse_digits_cons 2 (14::B) 1
    have hfourteen := ffba_twelve_nine_nine_reverse_digits_cons 14 B 1
    unfold phase40Prefix phase40AfterFourteen
    rw [htwo,hfourteen]
    simp only [digits,List.reverse_cons,exit_append,exitCarry,hc,
      List.cons_append,List.zipWith_cons_cons,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

/-- The full terminal10 map supplies both nonempty words and their equal
length. Its first source cell is at least4, including the true inlet1. -/
theorem phase40_fourteen_complete
    (B C : List Nat) (hB : bounded B)
    (hCr : exitCarry C.reverse 1=0)
    (hmap : phase40Prefix (2::14::B)=(10::7::C)++[10]) :
    phase40AfterFourteen B=C++[10] ∧
      B≠[] ∧ C≠[] ∧ B.length=C.length ∧
      4≤C.headD 0 ∧ C.headD 0≤14 := by
  have hBr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hfactor := phase40_two_fourteen_factor B hBr
  have hres := congrArg (fun A : List Nat => A.tail.tail) (hfactor.symm.trans hmap)
  change phase40AfterFourteen B=C++[10] at hres
  have hlen : B.length=C.length := by
    have hh := congrArg List.length hres
    simp [phase40AfterFourteen,digits_length] at hh
    omega
  have hCne : C≠[] := by
    intro hc
    have hz : (1:Nat)=0 := by
      simpa only [hc,List.reverse_nil,exitCarry] using hCr
    omega
  have hBne : B≠[] := by
    intro hb
    apply hCne
    apply List.length_eq_zero_iff.mp
    simpa only [hb,List.length_nil] using hlen.symm
  have hbounds : 4≤C.headD 0 ∧ C.headD 0≤14 := by
    cases C with
    | nil => exact False.elim (hCne rfl)
    | cons c R =>
      cases B with
      | nil => exact False.elim (hBne rfl)
      | cons b D =>
        have hh := congrArg (fun A : List Nat => A.headD 0) hres
        have he : (b+1)%10+4+exitCarry (b::D).reverse 1=c := by
          simpa only [phase40AfterFourteen,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,Nat.add_assoc] using hh
        have hm : (b+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
        change 4≤c ∧ c≤14
        constructor <;> omega
  exact ⟨hres,hBne,hCne,hlen,hbounds⟩

private theorem phase40_fourteen_cons_factor (b : Nat) (D : List Nat) :
    phase40AfterFourteen (b::D)=
      ((b+1)%10+4+exitCarry (b::D).reverse 1)::phase40FourteenTail b D := by
  have hr := ffba_twelve_nine_nine_reverse_digits_cons b D 1
  unfold phase40AfterFourteen phase40FourteenTail
  rw [hr]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,Nat.add_assoc]

abbrev FourteenFiveRows (a d b r : Nat) : Prop :=
  (a=10 ∧ d=0 ∧ b=0) ∨
  (a=9 ∧ d=1 ∧ b=9 ∧ r=1) ∨
  (a=14 ∧ d=1 ∧ b=9 ∧ r=1)

private theorem phase40_five_preimage_scalar
    (a d b r : Nat) (ha : a≤18) (hd : d≤1) (hb : b≤18) (hr : r≤1)
    (haout : (a+d)/10=1) (hbdef : b=a%10+(a+d)%10)
    (hc : (b+1)%10+4+(b+r)/10=5) :
    FourteenFiveRows a d b r := by
  have hbrows : b=0 ∨ (b=9 ∧ r=1) := by
    clear ha hd haout hbdef
    clear a d
    by_cases hbsmall : b<9
    · have hmod : (b+1)%10=b+1 := by omega
      have hquot : (b+r)/10=0 := by omega
      exact Or.inl (by omega)
    · by_cases hb9 : b=9
      · have hmod : (b+1)%10=0 := by
          simp only [hb9,Nat.reduceAdd,Nat.reduceMod]
        have hr1 : r=1 := by omega
        exact Or.inr ⟨hb9,hr1⟩
      · have hbten : 10≤b := by omega
        have hmod : (b+1)%10=b-9 := by omega
        have hquot : (b+r)/10=1 := by omega
        have hbad : b=9 := by omega
        exact False.elim (hb9 hbad)
  have ha9 : 9≤a := by omega
  by_cases h9 : a=9
  · have hd1 : d=1 := by omega
    have hb9 : b=9 := by
      simpa only [h9,hd1,Nat.reduceAdd,Nat.reduceMod] using hbdef
    have hr1 : r=1 := by omega
    exact Or.inr (Or.inl ⟨h9,hd1,hb9,hr1⟩)
  · have ha10 : 10≤a := by omega
    have ham : a%10=a-10 := by omega
    have hadm : (a+d)%10=a+d-10 := by omega
    have hb20 : b+20=2*a+d := by omega
    rcases hbrows with hb0|⟨hb9,hr1⟩
    · have haeq : a=10 := by omega
      have hd0 : d=0 := by omega
      exact Or.inl ⟨haeq,hd0,hb0⟩
    · have haeq : a=14 := by omega
      have hd1 : d=1 := by omega
      exact Or.inr (Or.inr ⟨haeq,hd1,hb9,hr1⟩)

abbrev Phase40FivePreimage (A B R : List Nat) : Prop :=
  ∃ a P b D r,
    A=a::P ∧ bounded P ∧ B=b::D ∧ bounded D ∧
    D=aligned P (a/10) 1 ∧ r=exitCarry D.reverse 1 ∧ r≤1 ∧
    (a+exitCarry P.reverse 1)/10=1 ∧
    b=a%10+(a+exitCarry P.reverse 1)%10 ∧
    phase40AfterFourteen B=(5::R)++[10] ∧
    phase40FourteenTail b D=R++[10] ∧
    FourteenFiveRows a (exitCarry P.reverse 1) b r

/-- A conditional first-cell pullback. The suffix D keeps the actual a/10
inlet, and the target R keeps the entire remaining terminal10 equation. -/
theorem phase40_five_preimage
    (A B R : List Nat) (hA : bounded A) (hB : bounded B)
    (hAr : exitCarry A.reverse 1=1) (hBword : B=aligned A 0 1)
    (hres : phase40AfterFourteen B=(5::R)++[10]) :
    Phase40FivePreimage A B R := by
  have hBne : B≠[] := by
    intro hb
    have hh := congrArg List.length hres
    simp [hb,phase40AfterFourteen,digits,exitCarry] at hh <;> omega
  cases A with
  | nil =>
    have hb : B=[] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,List.reverse_nil,
        digits,List.zipWith_nil_left] using hBword
    exact False.elim (hBne hb)
  | cons a P =>
    have ha : a≤18 := hA a List.mem_cons_self
    have hP : bounded P := by
      intro x hx
      exact hA x (List.mem_cons_of_mem a hx)
    let d := exitCarry P.reverse 1
    have hd : d≤1 := exit_bound P.reverse 1 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx))
    have haout : (a+d)/10=1 := by
      simpa only [d,List.reverse_cons,exit_append,exitCarry] using hAr
    let b := a%10+(a+d)%10
    let D := aligned P (a/10) 1
    have hAligned : aligned (a::P) 0 1=b::D := by
      simpa only [b,D,d,Nat.add_zero] using aligned_cons a P 0 1
    have hBshape : B=b::D := hBword.trans hAligned
    have hb : b≤18 := by
      apply hB b
      rw [hBshape]
      exact List.mem_cons_self
    have hD : bounded D := by
      intro x hx
      apply hB x
      rw [hBshape]
      exact List.mem_cons_of_mem b hx
    let r := exitCarry D.reverse 1
    have hr : r≤1 := exit_bound D.reverse 1 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx))
    have hcell : (b+1)%10+4+(b+r)/10=5 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hres
      rw [hBshape] at hh
      simpa only [phase40AfterFourteen,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,r,Nat.add_assoc] using hh
    have hrows := phase40_five_preimage_scalar a d b r ha hd hb hr haout rfl hcell
    have htail : phase40FourteenTail b D=R++[10] := by
      have hh := hres
      rw [hBshape,phase40_fourteen_cons_factor] at hh
      simpa only [List.tail_cons,List.cons_append] using congrArg List.tail hh
    exact ⟨a,P,b,D,r,rfl,hP,hBshape,hD,rfl,rfl,hr,
      haout,rfl,hres,htail,hrows⟩

abbrev SevenPhase40Trace (Q : Nat → List Nat) : Prop :=
  ∃ A B C : List Nat,
    Q 39=11::6::A ∧ A=(Q 39).tail.tail ∧ bounded A ∧ A≠[] ∧
    exitCarry A.reverse 1=1 ∧
    Q 40=2::14::B ∧ B=aligned A 0 1 ∧ bounded B ∧ B≠[] ∧
    Q 41=10::7::C ∧ C=(Q 41).tail.tail ∧ bounded C ∧ C≠[] ∧
    exitCarry C 0=1 ∧ exitCarry C.reverse 1=0 ∧
    phase40Prefix (Q 40)=(Q 41)++[10] ∧
    phase40AfterFourteen B=C++[10] ∧ B.length=C.length ∧
    4≤C.headD 0 ∧ C.headD 0≤14 ∧
    (C.headD 0=5 → Phase40FivePreimage A B C.tail)

private theorem seven_actual_phase40_sources
    (Q : Nat → List Nat) (hPrior : SevenContinuationTrace Q)
    (hLower : SevenPhase42LowerTrace Q)
    (hsix : (Q 37).tail.headD 0=6) : SevenPhase40Trace Q := by
  obtain ⟨hHead12,hSix,hRows,h50,h47,h5153,h4952,hActual⟩ := hPrior
  obtain ⟨h39six,h39one,h41seven,h41zero,hActualRest⟩ := hActual
  obtain ⟨C,N,L,hQ41,hCliteral,hCne,hCf,hCr,hNdef,hN,hNne,
    hQ42,hQ43,hL,hLne,hmap42,hres42,hlenNC,hlenLN,hlower,hliteral⟩ := hLower
  have hLate : TwelveLateTrace Q := hHead12.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hLateFirst,hLateRows,hLateRest⟩ := hLate
  have hHeads := ffba_five_six_late_row ((Q 37).tail.headD 0)
    ((Q 39).headD 0) (exitCarry (Q 39).tail.reverse 1)
    ((Q 40).headD 0) (exitCarry (Q 40).reverse 1)
    ((Q 41).headD 0) (exitCarry (Q 41).tail.reverse 1)
    ((Q 42).headD 0) (exitCarry (Q 42).reverse 0) hLateRows hsix
  have h39eleven := ffba_five_six_word_of_head (Q 39) 11 hHeads.1 (by decide)
  have h39tail := ffba_five_six_word_of_head (Q 39).tail 6 h39six (by decide)
  let A := (Q 39).tail.tail
  have hQ39 : Q 39=11::6::A :=
    h39eleven.trans (congrArg (fun X : List Nat => 11::X) h39tail)
  have hAr : exitCarry A.reverse 1=1 := h39one
  have h3740 := hHead12.2.2.1
  obtain ⟨T,R,V,h37,hT,hTne,hTf,hTr,hRword,hR,h38,hVdef,hV,
    h39word,hVf,hVr,h40aligned,hrest3740⟩ := h3740
  have hb39 : bounded (Q 39) := by simpa only [h39word] using hV
  have hA : bounded A := by
    intro x hx
    apply hb39 x
    rw [hQ39]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 6 hx)
  have h40direct : Q 40=aligned (Q 39) 0 1 :=
    h40aligned.trans (congrArg (fun X : List Nat => aligned X 0 1) h39word.symm)
  let B := aligned A 0 1
  have h6r : exitCarry (6::A).reverse 1=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hAr,
      Nat.reduceAdd,Nat.reduceDiv]
  have h6aligned : aligned (6::A) 1 1=14::B := by
    simpa only [hAr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,B]
      using aligned_cons 6 A 1 1
  have h40whole : Q 40=aligned (11::6::A) 0 1 := by
    simpa only [hQ39] using h40direct
  have hQ40 : Q 40=2::14::B := by
    have hh := h40whole.trans (aligned_cons 11 (6::A) 0 1)
    simpa only [h6r,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,h6aligned] using hh
  have h40 : FortyHeadTrace Q := hHead12.2.2.2.1
  obtain ⟨hb40,hb41,hmap40,hrest40⟩ := h40
  have hB : bounded B := by
    intro x hx
    apply hb40 x
    rw [hQ40]
    exact List.mem_cons_of_mem 2 (List.mem_cons_of_mem 14 hx)
  have hC : bounded C := by
    intro x hx
    apply hb41 x
    rw [hQ41]
    exact List.mem_cons_of_mem 10 (List.mem_cons_of_mem 7 hx)
  have hmap : phase40Prefix (2::14::B)=(10::7::C)++[10] := by
    simpa only [hQ40,hQ41] using hmap40
  have hraw := phase40_fourteen_complete B C hB hCr hmap
  have hAne : A≠[] := by
    intro ha
    apply hraw.2.1
    simp only [B,ha,N152CarrySeparation.NeutralRunInverse.aligned,
      List.reverse_nil,digits,List.zipWith_nil_left]
  have hpreimage : C.headD 0=5 → Phase40FivePreimage A B C.tail := by
    intro h5
    have hCword := ffba_five_six_word_of_head C 5 h5 (by decide)
    have hres5 : phase40AfterFourteen B=(5::C.tail)++[10] :=
      hraw.1.trans (congrArg (fun X : List Nat => X++[10]) hCword)
    exact phase40_five_preimage A B C.tail hA hB hAr rfl hres5
  exact ⟨A,B,C,hQ39,rfl,hA,hAne,hAr,hQ40,rfl,hB,hraw.2.1,
    hQ41,hCliteral,hC,hCne,hCf,hCr,hmap40,hraw.1,hraw.2.2.2.1,
    hraw.2.2.2.2.1,hraw.2.2.2.2.2,hpreimage⟩

/-- The prior complete K7 continuation and phase42 lower trace are literal
conjuncts. The new lower bound concerns their identical Q41 double tail. -/
theorem returning_phase43_seven_phase40_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    (SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q) ∧ SevenPhase40Trace Q := by
  have hkeep := returning_phase43_seven_phase42_lower Q h hsix hp hk7
  exact ⟨hkeep,seven_actual_phase40_sources Q hkeep.1 hkeep.2 hsix⟩

/-- Preserve the complete current head5 producer before adding the new
phase40 words and its conditional C.head5 first-cell pullback. -/
theorem returning_phase43_seven_five_phase40_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    SevenFiveEarlierCompleteTrace Q ∧ SevenPhase40Trace Q := by
  have hkeep := returning_phase43_seven_five_earlier_rows Q h hsix hp hk7 h5
  exact ⟨hkeep,seven_actual_phase40_sources Q hkeep.1.1 hkeep.2.1 hsix⟩

theorem returning_phase12_two_second9_seven_five_phase40_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    (SecondNineContinuationTrace Q ∧ SevenFiveEarlierCompleteTrace Q) ∧
      SevenPhase40Trace Q := by
  have hkeep := returning_phase12_two_second9_seven_five_earlier_rows
    Q h P hrow12 h9 hk7 h5
  have hsix : (Q 37).tail.headD 0=6 := hkeep.1.1.2.1.2.2.1
  exact ⟨hkeep,seven_actual_phase40_sources Q hkeep.2.1.1 hkeep.2.2.1 hsix⟩

#print axioms phase40_fourteen_complete
#print axioms phase40_five_preimage
#print axioms returning_phase43_seven_phase40_sources
#print axioms returning_phase43_seven_five_phase40_sources
#print axioms returning_phase12_two_second9_seven_five_phase40_sources
end PhaseFortyThreeSevenPhaseFortySources
end UniformCapLeftTailDynamics
