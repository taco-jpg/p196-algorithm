import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeTwoZeroCarryHeads

/-! Pull the same actual K2 first-cell restriction backwards through the
complete phase48 terminal4 map and the phase47 aligned word. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSixLaterHeads PhaseFortyThreeTwoLaterHeads
open PhaseFortyThreeTwoSevenOpening PhaseFortyThreeTwoUniformFiltered
open PhaseFortyThreeTwoLateZero PhaseFortyThreeTwoSameJ
open PhaseFortyThreeTwoTrailingSources PhaseFortyThreeTwoFiftyFive
open PhaseFortyThreeTwoSixty PhaseFortyThreeTwoZeroCarryHeads
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeTwoPhaseFortyEightPullback

/-- The whole residual after the actual phase48 coefficient13. -/
def phase48ThirteenResidual (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 1++[2+exitCarry B 1])
    (((13+exitCarry B.reverse 0)%10)::(digits B.reverse 0).reverse)

private theorem phase48_thirteen_factor (B : List Nat) :
    sixPhase48Residual (13::B) 5=
      (3+(5+(13+exitCarry B.reverse 0)/10))::phase48ThirteenResidual B := by
  have hhi := ffba_twelve_nine_nine_reverse_digits_cons 13 B 0
  unfold sixPhase48Residual phase48ThirteenResidual
  rw [hhi]
  simp only [digits,List.reverse_cons,exit_append,exitCarry,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero,Nat.add_assoc]

private theorem phase48_thirteen_head_scalar
    (b e q r : Nat) (hb : b≤18) (he : e≤1) (hq : q≤1)
    (hqdef : q=(b+e)/10) (hr : r=0 ∨ r=4)
    (hmap : r=(b+1)%10+(13+q)%10) :
    r=4 ∧ ((b=0 ∧ q=0) ∨ (b=9 ∧ e=1 ∧ q=1)) := by
  have hm13 : (13+q)%10=3+q := by omega
  rw [hm13] at hmap
  have hr4 : r=4 := by rcases hr with hh|hh <;> omega
  refine ⟨hr4,?_⟩
  by_cases hb9 : b=9
  · have hqe : q=e := by
      rw [hb9] at hqdef
      omega
    have hq1 : q=1 := by
      have hh : r=3+q := by
        simpa only [hb9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hmap
      omega
    exact Or.inr ⟨hb9,by omega,hq1⟩
  · by_cases hsmall : b<10
    · have hm : (b+1)%10=b+1 := Nat.mod_eq_of_lt (by omega)
      have hq0 : q=0 := by
        have hh : (b+e)/10=0 := Nat.div_eq_of_lt (by omega)
        exact hqdef.trans hh
      rw [hm,hq0] at hmap
      exact Or.inl ⟨by omega,hq0⟩
    · have hm : (b+1)%10=b-9 := by omega
      have hq1 : q=1 := by omega
      rw [hm,hq1] at hmap
      exact False.elim (by omega)

/-- Necessary actual-word ports. Z is the phase47 tail, Y the phase48
tail, and R the phase49 double tail. All following outlets are genuine. -/
abbrev Phase48ThirdPorts (Z Y R : List Nat) : Prop :=
  R.headD 0=4 ∧
    ((Z.tail.headD 0=0 ∧ exitCarry Z.tail.tail.reverse 1=0 ∧
       Y.tail.headD 0=0 ∧ exitCarry Y.tail.reverse 0=0) ∨
     (Z.tail.headD 0=4 ∧ exitCarry Z.tail.tail.reverse 1=1 ∧
       Y.tail.headD 0=9 ∧ exitCarry Y.tail.tail.reverse 0=1 ∧
       exitCarry Y.tail.reverse 0=1))

/-- Keep the complete original map, its full shortened residual and the
same aligned words, alongside the literal decompositions. -/
abbrev Phase48ThirdSources (Z Y R : List Nat) : Prop :=
  Phase48ThirdPorts Z Y R ∧
  Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 ∧
  sixPhase48Residual Y 5=(9::R)++[4] ∧
  ∃ (G B F E A : List Nat) (g b : Nat),
    Z=6::G ∧ Y=13::B ∧ G=g::F ∧ B=b::E ∧ R=4::A ∧
    bounded G ∧ bounded B ∧ bounded F ∧ bounded E ∧
    B=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 ∧
    exitCarry G.reverse 1=0 ∧
    phase48ThirteenResidual B=R++[4]

/-- The coefficient13 contributes at least3 to the same next target
cell, excluding the actual r0 arm. No new nonempty physical premise is used. -/
theorem phase48_thirteen_actual_pullback
    (Z Y R : List Nat)
    (hZ : bounded Z) (hY : bounded Y)
    (hZtwo : 2≤Z.length) (hYtwo : 2≤Y.length)
    (hZhead : Z.headD 0=6) (hZnext : exitCarry Z.tail.reverse 1=0)
    (hYhead : Y.headD 0=13)
    (hYmap : Y=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1)
    (hmap : sixPhase48Residual Y 5=(9::R)++[4])
    (hRne : R≠[]) (hRheads : R.headD 0=0 ∨ R.headD 0=4) :
    Phase48ThirdSources Z Y R := by
  have hZne : Z≠[] := by
    intro hh
    simp only [hh,List.length_nil] at hZtwo
    omega
  have hYne : Y≠[] := by
    intro hh
    simp only [hh,List.length_nil] at hYtwo
    omega
  obtain ⟨z,G,hZcons⟩ := List.exists_cons_of_ne_nil hZne
  obtain ⟨y,B,hYcons⟩ := List.exists_cons_of_ne_nil hYne
  have hz6 : z=6 := by simpa only [hZcons,List.headD_cons] using hZhead
  have hy13 : y=13 := by simpa only [hYcons,List.headD_cons] using hYhead
  subst z y
  have hGne : G≠[] := by
    intro hh
    simp only [hZcons,hh,List.length_cons,List.length_nil] at hZtwo
    omega
  have hBne : B≠[] := by
    intro hh
    simp only [hYcons,hh,List.length_cons,List.length_nil] at hYtwo
    omega
  obtain ⟨g,F,hGcons⟩ := List.exists_cons_of_ne_nil hGne
  obtain ⟨b,E,hBcons⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨r,A,hRcons⟩ := List.exists_cons_of_ne_nil hRne
  have hG : bounded G := by
    intro a ha
    apply hZ a
    rw [hZcons]
    exact List.mem_cons_of_mem 6 ha
  have hB : bounded B := by
    intro a ha
    apply hY a
    rw [hYcons]
    exact List.mem_cons_of_mem 13 ha
  have hF : bounded F := by
    intro a ha
    apply hG a
    rw [hGcons]
    exact List.mem_cons_of_mem g ha
  have hE : bounded E := by
    intro a ha
    apply hB a
    rw [hBcons]
    exact List.mem_cons_of_mem b ha
  have hb : b≤18 := hB b (by rw [hBcons]; simp)
  have he : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun a ha => hE a (List.mem_reverse.mp ha))
  have hq : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun a ha => hB a (List.mem_reverse.mp ha))
  have hu : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
    (fun a ha => hF a (List.mem_reverse.mp ha))
  have hBalign : B=N152CarrySeparation.NeutralRunInverse.aligned G 0 1 := by
    have hh := congrArg List.tail hYmap
    simpa only [hYcons,hZcons,aligned_cons,List.tail_cons,
      Nat.reduceAdd,Nat.reduceDiv] using hh
  have hGzero : exitCarry G.reverse 1=0 := by
    simpa only [hZcons,List.tail_cons] using hZnext
  have hresidual : phase48ThirteenResidual B=R++[4] := by
    have hh := congrArg List.tail hmap
    rw [hYcons,phase48_thirteen_factor] at hh
    simpa only [List.cons_append,List.tail_cons] using hh
  have hqdef : exitCarry B.reverse 0=(b+exitCarry E.reverse 0)/10 := by
    rw [hBcons]
    simp only [List.reverse_cons,exit_append,exitCarry]
  have hrmap : r=(b+1)%10+(13+exitCarry B.reverse 0)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hresidual
    rw [hBcons,hRcons] at hh
    rw [hqdef]
    simpa only [phase48ThirteenResidual,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry] using hh.symm
  have hrset : r=0 ∨ r=4 := by
    simpa only [hRcons,List.headD_cons] using hRheads
  obtain ⟨hr4,hbrows⟩ := phase48_thirteen_head_scalar
    b (exitCarry E.reverse 0) (exitCarry B.reverse 0) r
    hb he hq hqdef hrset hrmap
  have hRfour : R=4::A := by simpa only [hr4] using hRcons
  have hgzero : (g+exitCarry F.reverse 1)/10=0 := by
    have hh := hGzero
    rw [hGcons] at hh
    simpa only [List.reverse_cons,exit_append,exitCarry] using hh
  have hbmap : b=g%10+(g+exitCarry F.reverse 1)%10 := by
    have hh := congrArg (fun T : List Nat => T.headD 0) hBalign
    rw [hBcons,hGcons] at hh
    simpa only [aligned_cons,List.headD_cons,Nat.add_zero] using hh
  have hsum : g+exitCarry F.reverse 1<10 := by omega
  have hgm : g%10=g := Nat.mod_eq_of_lt (by omega)
  have hgum : (g+exitCarry F.reverse 1)%10=g+exitCarry F.reverse 1 :=
    Nat.mod_eq_of_lt hsum
  rw [hgm,hgum] at hbmap
  have hports : Phase48ThirdPorts Z Y R := by
    refine ⟨by simpa only [hRfour,List.headD_cons],?_⟩
    rcases hbrows with ⟨hb0,hq0⟩|⟨hb9,he1,hq1⟩
    · have hg0 : g=0 := by omega
      have hu0 : exitCarry F.reverse 1=0 := by omega
      left
      simpa only [hZcons,hYcons,hGcons,hBcons,List.tail_cons,List.headD_cons]
        using And.intro hg0 (And.intro hu0 (And.intro hb0 hq0))
    · have hg4 : g=4 := by omega
      have hu1 : exitCarry F.reverse 1=1 := by omega
      right
      simpa only [hZcons,hYcons,hGcons,hBcons,List.tail_cons,List.headD_cons]
        using And.intro hg4 (And.intro hu1 (And.intro hb9 (And.intro he1 hq1)))
  exact ⟨hports,hYmap,hmap,G,B,F,E,A,g,b,hZcons,hYcons,hGcons,hBcons,hRfour,
    hG,hB,hF,hE,hBalign,hGzero,hresidual⟩

abbrev TwoPhase48ThirdPorts (Q : Nat → List Nat) : Prop :=
  Phase48ThirdPorts (Q 47).tail (Q 48).tail (Q 49).tail.tail ∧
    exitCarry (Q 49).tail.tail.tail.reverse 0=1 ∧
    (Q 50).tail.tail.headD 0=9

abbrev TwoPhase48ThirdTrace (Q : Nat → List Nat) : Prop :=
  TwoPhase48ThirdPorts Q ∧
  SixPhase48Sources (Q 47).tail (Q 48) (Q 49) 1 0 ∧
  ∃ R X J Y S : List Nat,
    Q 49=7::9::R ∧ Q 50=15::18::X ∧ Q 51=7::15::J ∧
    Q 52=15::10::Y ∧ Q 53=9::7::S ∧
    ZeroCarryFirstWords R X J Y S ∧
    Phase48ThirdSources (Q 47).tail (Q 48).tail R

/-- Join the exact phase48 supplier from the old K2 producer with the
same R/X/J/Y/S first-cell witness. No independently chosen word is used. -/
theorem two_phase48_same_sources
    (Q : Nat → List Nat) (hlate : TwoLateZeroTrace Q)
    (hheads : TwoZeroCarryHeadsTrace Q) :
    TwoLateZeroTrace Q ∧ TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q := by
  have hLateKeep := hlate
  have hHeadsKeep := hheads
  have huniform : TwoUniformPorts Q := hlate.1.2.2
  have hlater : TwoLaterCompleteTrace Q := hlate.1.1.2.1
  have hactual : TwoLaterActualTrace Q := hlater.2.2.2.2.2.2.1
  obtain ⟨L,U,W,V,h43,hFollowing,hUword,h45,hW,hWne,hWf,hWr,
    hVword,hV,hQ46,hQ47,h46,h48,hrowsLater⟩ := hactual
  have h48keep := h48
  obtain ⟨N,Z,hNword,hN,hNne,hVshape,hAword,hZword,hZ,
    hZtwo,hZlen,hZf⟩ := h46
  have hQ47word : Q 47=12::Z := by
    simpa only [Nat.reduceMul,Nat.reduceAdd,Nat.add_zero] using hAword
  have hZphysical : (Q 47).tail=Z := by
    simpa only [List.tail_cons] using congrArg List.tail hQ47word
  obtain ⟨g0,b0,Y48,H49,hgdef,hg,hbdef,hb,hYdef,hY48,hYlen,
    h48word,h49word,hH49,hHtwo,hHlen,hHf,hHr,hres48,hrows48⟩ := h48
  have hgzero : g0=0 := hgdef.trans huniform.1
  have hb5 : b0=5 := by
    simpa only [hgzero,Nat.reduceMul,Nat.reduceAdd,Nat.zero_add,Nat.add_zero]
      using hbdef
  have hYphysical : (Q 48).tail=Y48 := by
    simpa only [List.tail_cons] using congrArg List.tail h48word
  have hYtwo : 2≤Y48.length := by
    rw [hYlen,hZphysical]
    exact hZtwo
  have hYmap : Y48=N152CarrySeparation.NeutralRunInverse.aligned Z 1 1 := by
    simpa only [hZphysical] using hYdef
  obtain ⟨h43zero,h43following,h45third,h45following,h47second,h47following,h48second,
    h48following,h49second,h49following,h41third,h41following,
    h42third,h42following⟩ := hlate.2.2
  have hZhead : Z.headD 0=6 := by simpa only [hZphysical] using h47second
  have hZnext : exitCarry Z.tail.reverse 1=0 := by
    simpa only [hZphysical] using h47following
  have hYhead : Y48.headD 0=13 := by simpa only [hYphysical] using h48second
  obtain ⟨R,X,J,Y,S,h49,h50,h51,h52,h53,hzero⟩ := hheads
  have hzeroKeep := hzero
  have hHactual : H49=9::R := by
    have hh := congrArg List.tail (h49word.symm.trans h49)
    simpa only [List.tail_cons] using hh
  have hmap : sixPhase48Residual Y48 5=(9::R)++[4] := by
    simpa only [hb5,hHactual] using hres48
  obtain ⟨r,x,j,y,s,A,B,C,D,E,hRc,hXc,hJc,hYc,hSc,
    hA,hB,hC,hD,hE,hrho,hsigma,htau,hups,halpha,hrows⟩ := hzero.2.2.2.2.2.2
  have hrset : r=0 ∨ r=4 := by
    rcases hrows with hh|hh|hh|hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
    · exact Or.inr hh.1
    · exact Or.inr hh.1
  have hRne : R≠[] := by
    rw [hRc]
    intro hh
    cases hh
  have hRheads : R.headD 0=0 ∨ R.headD 0=4 := by
    simpa only [hRc,List.headD_cons] using hrset
  have hnew := phase48_thirteen_actual_pullback Z Y48 R
    hZ hY48 hZtwo hYtwo hZhead hZnext hYhead hYmap hmap hRne hRheads
  have hr4 : r=4 := by simpa only [hRc,List.headD_cons] using hnew.1.1
  have hforced : exitCarry A.reverse 0=1 ∧ x=9 := by
    rcases hrows with hh|hh|hh|hh
    · have hr0 := hh.1
      exact False.elim (by omega)
    · exact ⟨hh.2.1,hh.2.2.1⟩
    · exact ⟨hh.2.1,hh.2.2.1⟩
    · exact ⟨hh.2.1,hh.2.2.1⟩
  have hportsPhysical :
      Phase48ThirdPorts (Q 47).tail (Q 48).tail (Q 49).tail.tail := by
    simpa only [hZphysical,hYphysical,h49,List.tail_cons] using hnew.1
  have hRfollowing : exitCarry (Q 49).tail.tail.tail.reverse 0=1 := by
    simpa only [h49,hRc,List.tail_cons] using hforced.1
  have hXhead : (Q 50).tail.tail.headD 0=9 := by
    simpa only [h50,hXc,List.tail_cons,List.headD_cons] using hforced.2
  have hnewPhysical : Phase48ThirdSources (Q 47).tail (Q 48).tail R := by
    simpa only [hZphysical,hYphysical] using hnew
  exact ⟨hLateKeep,hHeadsKeep,⟨hportsPhysical,hRfollowing,hXhead⟩,
    h48keep,R,X,J,Y,S,h49,h50,h51,h52,h53,hzeroKeep,hnewPhysical⟩

/-- Keep all eight earlier K2 predicates before the new actual
phase48/47 pullback. The original physical hypotheses are unchanged. -/
theorem returning_phase43_two_phase48_pullback
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk2 : (Q 43).tail.headD 0=2) :
    TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q := by
  have hprior := returning_phase43_two_zero_carry_heads Q h hsix hp hk2
  have hnew := two_phase48_same_sources Q hprior.1.1 hprior.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2,hnew.2.2⟩

/-- Keep the terminal2/second9 producer and all nine earlier predicates
before adding the same actual phase48/47 restriction. -/
theorem returning_phase12_two_second9_two_phase48_pullback
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk2 : (Q 43).tail.headD 0=2) :
    SecondNineContinuationTrace Q ∧ TwoSameJTrace Q ∧ TwoTrailingTrace Q ∧
      FiftyFourFiftyFiveTrace Q ∧ TwoFiftyFiveWords Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧ TwoSixtyWords Q ∧
      TwoZeroCarryHeadsTrace Q ∧ TwoPhase48ThirdTrace Q := by
  have hprior := returning_phase12_two_second9_two_zero_carry_heads Q h P hrow12 h9 hk2
  have hnew := two_phase48_same_sources Q hprior.2.1.1 hprior.2.2.2.2.2.2.2.2
  exact ⟨hprior.1,hprior.2.1,hprior.2.2.1,hprior.2.2.2.1,hprior.2.2.2.2.1,
    hprior.2.2.2.2.2.1,hprior.2.2.2.2.2.2.1,hprior.2.2.2.2.2.2.2.1,
    hprior.2.2.2.2.2.2.2.2,hnew.2.2⟩

#print axioms phase48_thirteen_actual_pullback
#print axioms two_phase48_same_sources
#print axioms returning_phase43_two_phase48_pullback
#print axioms returning_phase12_two_second9_two_phase48_pullback
end PhaseFortyThreeTwoPhaseFortyEightPullback
end UniformCapLeftTailDynamics
