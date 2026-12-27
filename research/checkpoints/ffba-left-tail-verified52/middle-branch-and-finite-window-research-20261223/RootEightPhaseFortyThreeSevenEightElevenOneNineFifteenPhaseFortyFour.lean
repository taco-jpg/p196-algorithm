import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenTerminal
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixRefined

/-! The coefficient15 branch is pulled back through the same complete
phase44 map. The new restriction concerns the identical suffix in the
phase46/48 equations. Forward and reverse carries are kept separate.
This source has not been compiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNineFifteen
open PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion
open PhaseFiftyFourTrailingRaw PhaseFortyThreeThreeTrailingSources
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour

def fivePhase44Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[8+exitCarry B 0])
    ((5+exitCarry B.reverse 0)::(digits B.reverse 0).reverse)

def fivePhase44AfterHead (b : Nat) (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D (b/10)++[8+exitCarry D (b/10)])
    (((b+exitCarry D.reverse 0)%10)::(digits D.reverse 0).reverse)

def FifteenLeadingRows (t u c j q f e r z : Nat) : Prop :=
  (t=12 ∧ u=0 ∧ c=4 ∧ j=13 ∧ q=1 ∧ f=8 ∧ e=0 ∧ r=9 ∧ z=1) ∨
  (t=12 ∧ u=1 ∧ c=5 ∧ j=14 ∧ q=0 ∧ f=9 ∧ r=10+e)

private theorem nine_reverse_zero_port (r : Nat) (hr : r≤1)
    (h : (9+r)/10=0) : r=0 := by
  omega

private theorem fifteen_phase44_source_head (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hport : (a+r)/10=0)
    (hhead : 15=(a+1)%10+9) : a=5 := by
  omega

private theorem five_pad_remainder (r : Nat) (hr : r≤1) :
    (5+r)%10=5+r := by
  omega

private theorem eight_phase44_source_head (b r : Nat)
    (hb : b≤18) (hr : r≤1)
    (hhead : 8=b%10+(5+(b+r)/10)) : b=3 ∨ b=12 := by
  by_cases h : b<10
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem five_after_nil_upper (b : Nat) (hb : b=3 ∨ b=12) :
    8+b/10+b%10≤13 := by
  rcases hb with rfl | rfl <;> decide

private theorem five_after_cons_upper (b d r : Nat)
    (hb : b=3 ∨ b=12) (hr : r≤1) :
    (d+b/10)%10+(b+r)%10≤13 := by
  have hm : (d+b/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hb with rfl | rfl <;> omega

private theorem fifteen_small_phase46_bounds
    (t u c v j : Nat) (ht : t≤13) (hu : u≤1) (hv : v≤1)
    (hTr : (t+u)/10=1) (hC : c=t%10+(t+u)%10)
    (hJ : j=(c+1)%10+8+(c+v)/10) : c≤9 ∧ j≤16 := by
  have ht9 : 9≤t := by omega
  by_cases htEq : t=9
  · have hu1 : u=1 := by omega
    have hc9 : c=9 := by
      simpa only [htEq,hu1,Nat.reduceAdd,Nat.reduceMod] using hC
    constructor <;> omega
  · have ht10 : 10≤t := by omega
    have hlinear : c+20=2*t+u := by omega
    have hc7 : c≤7 := by omega
    have hquot : (c+v)/10=0 := by omega
    have hmod : (c+1)%10=c+1 := by omega
    constructor <;> omega

private theorem fifteen_aligned_head_upper
    (j q f : Nat) (hj : j≤16) (hq : q≤1)
    (hJr : (j+q)/10=1) (hF : f=(j+1)%10+(j+q)%10) : f≤14 := by
  have hj9 : 9≤j := by omega
  by_cases hjEq : j=9
  · have hq1 : q=1 := by omega
    have hf0 : f=0 := by
      simpa only [hjEq,hq1,Nat.reduceAdd,Nat.reduceMod] using hF
    omega
  · have hj10 : 10≤j := by omega
    have hlinear : f+19=2*j+q := by omega
    omega

private theorem fifteen_phase48_high_head
    (f p e r z : Nat) (hf : f≤14) (hp : p≤1) (hz : z≤1)
    (hE : e=(f+p)/10) (hR : r=f%10+1+e) (hRr : (r+z)/10=1) :
    f=8 ∨ f=9 := by
  by_cases h : f<10
  · have hf8 : 8≤f := by omega
    omega
  · have he1 : e=1 := by omega
    have hr6 : r≤6 := by omega
    omega

private theorem fifteen_leading_scalar
    (t u c v j q f p e r z : Nat)
    (ht : t≤13) (hu : u≤1) (hv : v≤1) (hq : q≤1)
    (hp : p≤1) (hz : z≤1)
    (hTr : (t+u)/10=1) (hC : c=t%10+(t+u)%10)
    (hJ : j=(c+1)%10+8+(c+v)/10) (hJr : (j+q)/10=1)
    (hF : f=(j+1)%10+(j+q)%10) (hE : e=(f+p)/10)
    (hR : r=f%10+1+e) (hRr : (r+z)/10=1) :
    FifteenLeadingRows t u c j q f e r z := by
  obtain ⟨hc9,hj16⟩ := fifteen_small_phase46_bounds t u c v j ht hu hv hTr hC hJ
  have hf14 := fifteen_aligned_head_upper j q f hj16 hq hJr hF
  have hset := fifteen_phase48_high_head f p e r z hf14 hp hz hE hR hRr
  rcases hset with hf8 | hf9
  · have hj13 : j=13 := by omega
    have hq1 : q=1 := by omega
    have hc4 : c=4 := by omega
    have ht12 : t=12 := by omega
    have hu0 : u=0 := by omega
    exact Or.inl ⟨ht12,hu0,hc4,hj13,hq1,hf8,by omega,by omega,by omega⟩
  · have hj14 : j=14 := by omega
    have hq0 : q=0 := by omega
    have hc5 : c=5 := by omega
    have ht12 : t=12 := by omega
    have hu1 : u=1 := by omega
    exact Or.inr ⟨ht12,hu1,hc5,hj14,hq0,hf9,by omega⟩

private theorem fifteen_leading_value (t u c j q f e r z : Nat)
    (h : FifteenLeadingRows t u c j q f e r z) : t=12 := by
  rcases h with h0 | h1
  · exact h0.1
  · exact h1.1

/-- The whole residual after the actual source head5 retains its low0
inlet and both padding terms. -/
theorem phase44_five_complete_factor (B : List Nat) (hB : bounded B) :
    nineZeroFiftyTail (5::B)=15::fivePhase44Tail B := by
  have hr : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hm := five_pad_remainder (exitCarry B.reverse 0) hr
  unfold nineZeroFiftyTail fivePhase44Tail
  rw [ffba_seven_six_zero_reverse_digits_cons 5 B 0] <;>
    simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hm,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add]

/-- The next inlet is the actual quotient b/10. -/
theorem phase44_five_after_head_factor (b : Nat) (D : List Nat) :
    fivePhase44Tail (b::D)=
      (b%10+(5+exitCarry (b::D).reverse 0))::fivePhase44AfterHead b D := by
  unfold fivePhase44Tail fivePhase44AfterHead
  rw [ffba_seven_six_zero_reverse_digits_cons b D 0] <;>
    simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,Nat.add_zero]

/-- The empty following source is handled by its actual singleton;
the nonempty source uses the same reflected port. -/
theorem five_phase44_after_head_upper
    (b : Nat) (D T : List Nat) (hb : b=3 ∨ b=12) (hD : bounded D)
    (hTne : T≠[]) (hmap : fivePhase44AfterHead b D=T++[16]) : T.headD 0≤13 := by
  obtain ⟨t,U,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t≤13 := by
    cases D with
    | nil =>
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      have hhead : 8+b/10+b%10=t := by
        simpa only [fivePhase44AfterHead,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          hTshape,List.cons_append,List.headD_cons,Nat.add_zero] using hh
      simpa only [hhead] using five_after_nil_upper b hb
    | cons d E =>
      have hr : exitCarry (d::E).reverse 0≤1 :=
        exit_bound (d::E).reverse 0 (by decide)
          (fun x hx => hD x (List.mem_reverse.mp hx))
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      have hhead : (d+b/10)%10+(b+exitCarry (d::E).reverse 0)%10=t := by
        simpa only [fivePhase44AfterHead,digits,List.cons_append,
          List.zipWith_cons_cons,hTshape,List.headD_cons] using hh
      simpa only [hhead] using five_after_cons_upper b d (exitCarry (d::E).reverse 0) hb hr
  simpa only [hTshape,List.headD_cons] using ht

abbrev FifteenPhase44Sources (M T : List Nat) : Prop :=
  sevenFollowingResidual M 1=(5::15::8::T)++[16] ∧
    ∃ B D : List Nat, ∃ b : Nat,
      M=9::5::B ∧ B=b::D ∧ bounded B ∧ bounded D ∧
      (b=3 ∨ b=12) ∧ fivePhase44Tail B=(8::T)++[16] ∧
      fivePhase44AfterHead b D=T++[16] ∧ T.headD 0≤13

/-- The phase44 and later suffix are the same complete word. No
reflection port is replaced by a forward port. -/
theorem phase44_five_fifteen_eight_sources
    (M T : List Nat) (hM : bounded M) (hM9 : M.headD 0=9)
    (hMr : exitCarry M.reverse 0=0) (hTne : T≠[])
    (hmap : sevenFollowingResidual M 1=(5::15::8::T)++[16]) :
    FifteenPhase44Sources M T := by
  have hMne : M≠[] := by
    intro hn
    have hbad : (0:Nat)=9 := by simpa only [hn,List.headD_nil] using hM9
    exact (by decide : (0:Nat)≠9) hbad
  obtain ⟨m,A,hMshape⟩ := List.exists_cons_of_ne_nil hMne
  have hm9 : m=9 := by simpa only [hMshape,List.headD_cons] using hM9
  have hM9shape : M=9::A := by simpa only [hm9] using hMshape
  have hA : bounded A := by
    intro x hx
    exact hM x (by rw [hM9shape]; exact List.mem_cons_of_mem 9 hx)
  have har : exitCarry A.reverse 0≤1 := exit_bound A.reverse 0 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hquot : (9+exitCarry A.reverse 0)/10=0 := by
    simpa only [hM9shape,List.reverse_cons,exit_append,exitCarry] using hMr
  have hAr : exitCarry A.reverse 0=0 := nine_reverse_zero_port _ har hquot
  have hfactor := ffba_six_phase50_nine_zero_factor A hAr
  have hcut : nineZeroFiftyTail A=(15::8::T)++[16] := by
    calc
      nineZeroFiftyTail A=(twoFiftyResidual (9::A)).tail := by
        simpa only [List.tail_cons] using (congrArg List.tail hfactor).symm
      _=(sevenFollowingResidual (9::A) 1).tail := rfl
      _=(15::8::T)++[16] := by
        simpa only [hM9shape,List.cons_append,List.tail_cons] using congrArg List.tail hmap
  have hAne : A≠[] := by
    intro hn
    have hh := congrArg (fun X : List Nat => X.headD 0) hcut
    have hbad : (18:Nat)=15 := by
      simpa only [hn,nineZeroFiftyTail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] using hh
    exact (by decide : (18:Nat)≠15) hbad
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have hB : bounded B := by
    intro x hx
    exact hA x (by rw [hAshape]; exact List.mem_cons_of_mem a hx)
  have hbr : exitCarry B.reverse 0≤1 := exit_bound B.reverse 0 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hAquot : (a+exitCarry B.reverse 0)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry] using hAr
  have hAhead : 15=(a+1)%10+9 := by
    simpa only [hAshape,nineZeroFiftyTail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons] using
      (congrArg (fun X : List Nat => X.headD 0) hcut).symm
  have ha5 := fifteen_phase44_source_head a (exitCarry B.reverse 0) ha hbr hAquot hAhead
  have hA5 : A=5::B := by simpa only [ha5] using hAshape
  have hMfull : M=9::5::B := by rw [hM9shape,hA5]
  have hcutFive : fivePhase44Tail B=(8::T)++[16] := by
    have hh := hcut
    rw [hA5,phase44_five_complete_factor B hB] at hh
    have hcat : 15::fivePhase44Tail B=15::((8::T)++[16]) := by
      simpa only [List.cons_append] using hh
    exact (List.cons.inj hcat).2
  have hBne : B≠[] := by
    intro hn
    have hh := congrArg (fun X : List Nat => X.headD 0) hcutFive
    have hbad : (13:Nat)=8 := by
      simpa only [hn,fivePhase44Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd] using hh
    exact (by decide : (13:Nat)≠8) hbad
  obtain ⟨b,D,hBshape⟩ := List.exists_cons_of_ne_nil hBne
  have hb : b≤18 := hB b (by rw [hBshape]; exact List.mem_cons_self)
  have hD : bounded D := by
    intro x hx
    exact hB x (by rw [hBshape]; exact List.mem_cons_of_mem b hx)
  have hdr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hBhead : 8=b%10+(5+(b+exitCarry D.reverse 0)/10) := by
    simpa only [hBshape,fivePhase44Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_zero] using
      (congrArg (fun X : List Nat => X.headD 0) hcutFive).symm
  have hBset := eight_phase44_source_head b (exitCarry D.reverse 0) hb hdr hBhead
  have hcutAfter : fivePhase44AfterHead b D=T++[16] := by
    simpa only [hBshape,phase44_five_after_head_factor,List.cons_append,List.tail_cons] using
      congrArg List.tail hcutFive
  have hUpper := five_phase44_after_head_upper b D T hBset hD hTne hcutAfter
  exact ⟨hmap,B,D,b,hMfull,hBshape,hB,hD,hBset,hcutFive,hcutAfter,hUpper⟩

/-- The actual phase46 and phase48 head equations include F.reverse0.
The known forward outlet of F is not used in its place. -/
theorem phase46_phase48_fifteen_leading_rows
    (T C J F R : List Nat) (hT : bounded T) (hC : bounded C)
    (hJ : bounded J) (hF : bounded F) (hR : bounded R)
    (hTne : T≠[]) (hRne : R≠[]) (hUpper : T.headD 0≤13)
    (hTr : exitCarry T.reverse 1=1) (hJr : exitCarry J.reverse 1=1)
    (hRr : exitCarry R.reverse 0=1)
    (hCword : C=aligned T 0 1) (hJword : J=eighteenPhase46Tail C)
    (hFword : F=aligned J 1 1) (h48 : onePhase48Tail F=R++[4]) :
    FifteenLeadingRows (T.headD 0) (exitCarry T.tail.reverse 1) (C.headD 0)
      (J.headD 0) (exitCarry J.tail.reverse 1) (F.headD 0)
      (exitCarry F.reverse 0) (R.headD 0) (exitCarry R.tail.reverse 0) := by
  have hCne : C≠[] := by
    intro hn
    obtain ⟨t,U,hTshape⟩ := List.exists_cons_of_ne_nil hTne
    have hh : aligned (t::U) 0 1=[] := by
      simpa only [hTshape] using hCword.symm.trans hn
    rw [aligned_cons] at hh
    cases hh
  have hJne : J≠[] := by
    intro hn
    obtain ⟨c,V,hCshape⟩ := List.exists_cons_of_ne_nil hCne
    have hh : eighteenPhase46Tail (c::V)=[] := by
      simpa only [hCshape] using hJword.symm.trans hn
    simp only [eighteenPhase46Tail,digits,List.cons_append,List.zipWith_cons_cons] at hh <;> cases hh
  have hFne : F≠[] := by
    intro hn
    obtain ⟨j,K,hJshape⟩ := List.exists_cons_of_ne_nil hJne
    have hh : aligned (j::K) 1 1=[] := by
      simpa only [hJshape] using hFword.symm.trans hn
    rw [aligned_cons] at hh
    cases hh
  have hu := ffba_seven_even_tail_bound T 1 hT (by decide)
  have hv := ffba_seven_even_tail_bound C 1 hC (by decide)
  have hq := ffba_seven_even_tail_bound J 1 hJ (by decide)
  have hp := ffba_seven_even_tail_bound F 0 hF (by decide)
  have hz := ffba_seven_even_tail_bound R 0 hR (by decide)
  have hTquot : (T.headD 0+exitCarry T.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head T 1 hTne).symm.trans hTr
  have hChead : C.headD 0=T.headD 0%10+
      (T.headD 0+exitCarry T.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using ffba_seven_even_aligned_head T C 0 1 hTne hCword
  have hJhead : J.headD 0=(C.headD 0+1)%10+8+
      (C.headD 0+exitCarry C.tail.reverse 1)/10 := by
    obtain ⟨c,V,hCshape⟩ := List.exists_cons_of_ne_nil hCne
    have hh := congrArg (fun X : List Nat => X.headD 0) hJword
    simpa only [hCshape,eighteenPhase46Tail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.tail_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_assoc] using hh
  have hJquot : (J.headD 0+exitCarry J.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head J 1 hJne).symm.trans hJr
  have hFhead := ffba_seven_even_aligned_head J F 1 1 hJne hFword
  have hFquot := ffba_seven_even_reverse_head F 0 hFne
  have hRhead : R.headD 0=F.headD 0%10+1+exitCarry F.reverse 0 := by
    have hh := ffba_seven_even_padded_head F R 0 0
      (1+exitCarry F.reverse 0) (2+exitCarry F 0) 4 hFne hRne h48
    simpa only [Nat.add_zero,Nat.add_assoc] using hh.symm
  have hRquot : (R.headD 0+exitCarry R.tail.reverse 0)/10=1 :=
    (ffba_seven_even_reverse_head R 0 hRne).symm.trans hRr
  exact fifteen_leading_scalar (T.headD 0) (exitCarry T.tail.reverse 1)
    (C.headD 0) (exitCarry C.tail.reverse 1) (J.headD 0)
    (exitCarry J.tail.reverse 1) (F.headD 0) (exitCarry F.tail.reverse 0)
    (exitCarry F.reverse 0) (R.headD 0) (exitCarry R.tail.reverse 0)
    hUpper hu hv hq hp hz hTquot hChead hJhead hJquot hFhead hFquot hRhead hRquot

abbrev NineFifteenPhase44LeadingTrace (Q : Nat → List Nat) : Prop :=
  SevenSevenEarlierTrace Q ∧ SevenEightOpeningFacts Q ∧ NineFifteenBoundaryTrace Q ∧
    ∃ M T C J F R : List Nat,
      Q 44=12::15::M ∧ Q 45=8::9::5::15::8::T ∧
      Q 46=(18::11::10::18::C)++[14] ∧ Q 47=16::11::3::10::J ∧
      Q 48=14::3::8::1::F ∧ Q 49=7::8::11::9::R ∧
      bounded M ∧ bounded T ∧ bounded C ∧ bounded J ∧ bounded F ∧ bounded R ∧
      M.headD 0=9 ∧ exitCarry M.reverse 0=0 ∧ T≠[] ∧ R≠[] ∧
      C=aligned T 0 1 ∧ J=eighteenPhase46Tail C ∧ F=aligned J 1 1 ∧
      onePhase48Tail F=R++[4] ∧
      exitCarry T.reverse 1=1 ∧ exitCarry J.reverse 1=1 ∧
      exitCarry R.reverse 0=1 ∧ exitCarry F.reverse 0≤1 ∧
      FifteenPhase44Sources M T ∧
      FifteenLeadingRows (T.headD 0) (exitCarry T.tail.reverse 1) (C.headD 0)
        (J.headD 0) (exitCarry J.tail.reverse 1) (F.headD 0)
        (exitCarry F.reverse 0) (R.headD 0) (exitCarry R.tail.reverse 0) ∧
      T.headD 0=12 ∧ (Q 45).tail.tail.tail.tail.tail.headD 0=12

/-- All three complete parent traces remain literal. Equality of Q45
identifies the phase44 suffix with the actual later boundary suffix. -/
theorem nine_fifteen_phase44_leading
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hOpening : SevenEightOpeningFacts Q) (hBoundary : NineFifteenBoundaryTrace Q) :
    NineFifteenPhase44LeadingTrace Q := by
  refine ⟨hEarlier,hOpening,hBoundary,?_⟩
  obtain ⟨L,M,W,N,Z,Y,H,he43,he44,he45,he46,he47,he48,he49,
    hL,hM,hW,hN,hZ,hY,hH,hLne,hMne,hWne,hNne,hZtwo,hYtwo,hHtwo,
    hLf,hLr,hWf,hWr,hZf,hZr,hHf,hHr,hMword,hNword,hYword,h44,h46,h48,
    hML,hWL,hNW,hZW,hYZ,hHZ,hL9,hL15,hH4⟩ := hEarlier
  obtain ⟨T,C,J,F,R,h45,h46b,h47,h48b,h49,hT,hC,hJ,hF,hR,hTne,hRne,
    hCword,hFword,hTf,hTr,hJf,hJr,hRf,hRr,hJword,hFmap,hBoundaryRaw⟩ := hBoundary
  have hWshape : W=5::15::8::T :=
    (List.cons.inj (List.cons.inj (he45.symm.trans h45)).2).2
  have hM9 : M.headD 0=9 := by
    simpa only [he44,List.tail_cons] using hOpening.2.2.1
  have hMr : exitCarry M.reverse 0=0 := by
    simpa only [he44,List.tail_cons] using hOpening.2.2.2.1
  have h44actual : sevenFollowingResidual M 1=(5::15::8::T)++[16] := by
    simpa only [hWshape] using h44
  have hRaw44 := phase44_five_fifteen_eight_sources M T hM hM9 hMr hTne h44actual
  obtain ⟨B,D,b,hMfull,hBshape,hB,hD,hBset,hCutFive,hCutAfter,hUpper⟩ := hRaw44.2
  have hRows := phase46_phase48_fifteen_leading_rows T C J F R hT hC hJ hF hR
    hTne hRne hUpper hTr hJr hRr hCword hJword hFword hFmap
  have hT12 := fifteen_leading_value (T.headD 0) (exitCarry T.tail.reverse 1)
    (C.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1) (F.headD 0)
    (exitCarry F.reverse 0) (R.headD 0) (exitCarry R.tail.reverse 0) hRows
  have h45sixth : (Q 45).tail.tail.tail.tail.tail.headD 0=12 := by
    simpa only [h45,List.tail_cons] using hT12
  have hFr : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun x hx => hF x (List.mem_reverse.mp hx))
  exact ⟨M,T,C,J,F,R,he44,h45,h46b,h47,h48b,h49,hM,hT,hC,hJ,hF,hR,
    hM9,hMr,hTne,hRne,hCword,hJword,hFword,hFmap,hTr,hJr,hRr,hFr,
    hRaw44,hRows,hT12,h45sixth⟩

theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_phase44_leading
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((  (  (  (  ((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_terminal Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  have hBoundaryKeep := hKeep.1.2 h11 hone ht9 h15
  have hJoin : ElevenOneNineJoinedTrace Q := hBoundaryKeep.1.1.1.1
  have hOpening : SevenEightOpeningFacts Q := hJoin.1.2.1.2.2.1
  have hEarlier : SevenSevenEarlierTrace Q := (returning_phase43_seven_seven_earlier Q h hsix hp hk7).2
  exact nine_fifteen_phase44_leading Q hEarlier hOpening hBoundaryKeep.2


theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_phase44_leading
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((  (  (  (  ((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_terminal Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  have hBoundaryKeep := hKeep.1.2 h11 hone ht9 h15
  have hJoin : ElevenOneNineJoinedTrace Q := hBoundaryKeep.1.1.1.1
  have hOpening : SevenEightOpeningFacts Q := hJoin.1.2.1.2.2.1
  have hEarlier : SevenSevenEarlierTrace Q := (returning_phase12_two_second9_seven_seven_earlier Q h P hrow12 h9 hk7).2
  exact nine_fifteen_phase44_leading Q hEarlier hOpening hBoundaryKeep.2

end PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.phase44_five_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.phase44_five_after_head_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.five_phase44_after_head_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.phase44_five_fifteen_eight_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.phase46_phase48_fifteen_leading_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.nine_fifteen_phase44_leading

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.returning_phase43_seven_eight_eleven_one_nine_fifteen_phase44_leading

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour.returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_phase44_leading
