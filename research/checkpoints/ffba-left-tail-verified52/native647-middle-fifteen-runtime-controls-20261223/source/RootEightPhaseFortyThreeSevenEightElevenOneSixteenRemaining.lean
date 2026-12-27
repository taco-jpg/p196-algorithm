import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPreimages
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineSeventeen

/-! The remaining t16 arms share an actual head8 suffix. Complete
phase46 and phase48 factors preserve their distinct carry inlets,
all terminal cells and the entire prior physical producers. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen

namespace PhaseFortyThreeSevenEightElevenOneSixteenRemaining

def sixteenInnerPhase46 (b : Nat) (C : List Nat) : List Nat :=
  List.zipWith (·+·) (digits C (b/10)++[4+exitCarry C (b/10)])
    (((b+exitCarry C.reverse 1)%10)::(digits C.reverse 1).reverse)

def sixteenInnerPhase48 (E : List Nat) : List Nat :=
  List.zipWith (·+·) (digits E 1++[2+exitCarry E 1])
    ((7+exitCarry E.reverse 0)::(digits E.reverse 0).reverse)

private theorem phase46_eight_source_scalar (b c : Nat)
    (hb : b≤18) (hc : c≤1)
    (hhead : b%10+6+(b+c)/10=8 ∨ (b+1)%10+5+(b+c)/10=8) :
    b=2 ∨ b=11 := by
  by_cases hlow : b≤8
  · have hq : (b+c)/10=0 := by omega
    have hm : b%10=b := by omega
    have hm1 : (b+1)%10=b+1 := by omega
    rcases hhead with hh | hh
    · rw [hq,hm] at hh
      exact Or.inl (by omega)
    · rw [hq,hm1] at hh
      exact Or.inl (by omega)
  · by_cases hnine : b=9
    · have hq : (b+c)/10≤1 := by omega
      rcases hhead with hh | hh
      · simp only [hnine,Nat.reduceMod] at hh
        omega
      · simp only [hnine,Nat.reduceAdd,Nat.reduceMod] at hh
        omega
    · have hhigh : 10≤b := by omega
      have hq : (b+c)/10=1 := by omega
      have hm : b%10=b-10 := by omega
      have hm1 : (b+1)%10=b-9 := by omega
      rcases hhead with hh | hh
      · rw [hq,hm] at hh
        exact Or.inr (by omega)
      · rw [hq,hm1] at hh
        exact Or.inr (by omega)

private theorem two_eleven_arithmetic (b c : Nat) (hc : c≤1)
    (hb : b=2 ∨ b=11) :
    (b+c)/10=b/10 ∧ b%10+(6+b/10)=8 ∧
      (b+1)%10+(5+b/10)=8 ∧ (b+1)/10=b/10 := by
  rcases hb with rfl | rfl
  · exact ⟨by omega,by decide,by decide,by decide⟩
  · exact ⟨by omega,by decide,by decide,by decide⟩

/-- Both phase46 suffixes retain the exact subsequent inlet b/10.
The reflected inlet remains1, including the empty C border. -/
theorem phase46_eight_complete_factors (b : Nat) (C : List Nat)
    (hC : bounded C) (hb : b=2 ∨ b=11) :
    sixPhase46Tail (b::C)=8::sixteenInnerPhase46 b C ∧
      phase52FifteenResidual (b::C)=8::sixteenInnerPhase46 b C := by
  have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hs := two_eleven_arithmetic b (exitCarry C.reverse 1) hc hb
  have hr : exitCarry (b::C).reverse 1=b/10 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.1
  constructor
  · unfold sixPhase46Tail sixteenInnerPhase46
    rw [hr,ffba_seven_six_zero_reverse_digits_cons b C 1]
    simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
      Nat.add_zero,hs.2.1]
  · unfold phase52FifteenResidual sixteenInnerPhase46
    rw [hr,ffba_seven_six_zero_reverse_digits_cons b C 1]
    simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
      hs.2.2.1,hs.2.2.2]

/-- The actual target head8 determines the source head2 or11. The full
word equality, not just its leading coefficient, is returned. -/
theorem phase46_six_fifteen_eight_sources (B L : List Nat) (hB : bounded B)
    (hL8 : L.headD 0=8)
    (hmap : L=sixPhase46Tail B ∨ L=phase52FifteenResidual B) :
    (L=sixPhase46Tail B ∨ L=phase52FifteenResidual B) ∧
      ∃ (b : Nat) (C : List Nat), B=b::C ∧ bounded C ∧
        (b=2 ∨ b=11) ∧ L=8::sixteenInnerPhase46 b C := by
  refine ⟨hmap,?_⟩
  cases B with
  | nil =>
    have hL11 : L=[11] := by
      rcases hmap with hh | hh
      · simpa only [sixPhase46Tail,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          Nat.reduceAdd] using hh
      · simpa only [phase52FifteenResidual,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
          Nat.reduceAdd] using hh
    have hbad : (11:Nat)=8 := by simpa only [hL11,List.headD_cons] using hL8
    exact False.elim ((by decide : (11:Nat)≠8) hbad)
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := fun x hx => hB x (List.mem_cons_of_mem b hx)
    have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hr : exitCarry (b::C).reverse 1=(b+exitCarry C.reverse 1)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    have hhead : b%10+6+(b+exitCarry C.reverse 1)/10=8 ∨
        (b+1)%10+5+(b+exitCarry C.reverse 1)/10=8 := by
      rcases hmap with hh | hh
      · have he := congrArg (fun X : List Nat => X.headD 0) hh
        have heq : L.headD 0=b%10+6+(b+exitCarry C.reverse 1)/10 := by
          simpa only [sixPhase46Tail,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,hr,Nat.add_zero,Nat.add_assoc] using he
        exact Or.inl (heq.symm.trans hL8)
      · have he := congrArg (fun X : List Nat => X.headD 0) hh
        have heq : L.headD 0=(b+1)%10+5+(b+exitCarry C.reverse 1)/10 := by
          simpa only [phase52FifteenResidual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,hr,Nat.add_assoc] using he
        exact Or.inr (heq.symm.trans hL8)
    have hrows := phase46_eight_source_scalar b (exitCarry C.reverse 1) hb hc hhead
    have hfactor := phase46_eight_complete_factors b C hC hrows
    refine ⟨b,C,rfl,hC,hrows,?_⟩
    rcases hmap with hh | hh
    · exact hh.trans hfactor.1
    · exact hh.trans hfactor.2

/-- The empty source border is exactly7 and has reverse-one exit0. -/
theorem phase46_eight_suffix_nonempty (b : Nat) (C J : List Nat)
    (hb : b=2 ∨ b=11) (hmap : J=sixteenInnerPhase46 b C)
    (hJr : exitCarry J.reverse 1=1) : C≠[] := by
  intro hn
  have hJ7 : J=[7] := by
    rcases hb with hb2 | hb11
    · simpa only [sixteenInnerPhase46,hn,hb2,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
    · simpa only [sixteenInnerPhase46,hn,hb11,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hmap
  have hbad : (0:Nat)=1 := by
    simpa only [hJ7,List.reverse_cons,List.reverse_nil,List.nil_append,
      exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hJr
  exact (by decide : (0:Nat)≠1) hbad

private theorem seventeen_inner_arithmetic (c : Nat) (hc : c≤1) :
    (17+c)/10=1 ∧ (17+c)%10=7+c := by
  exact ⟨by omega,by omega⟩

/-- The actual phase48 input17 has forward inlet1 and reflected inlet0.
Its entire terminal4 map factors through the same suffix E. -/
theorem phase48_seventeen_seventeen_complete_factor (E : List Nat)
    (hE : bounded E) :
    eightElevenPhase48Tail 17 (17::E)=16::sixteenInnerPhase48 E := by
  have hc : exitCarry E.reverse 0≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hs := seventeen_inner_arithmetic (exitCarry E.reverse 0) hc
  have hr : exitCarry (17::E).reverse 0=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.1
  unfold eightElevenPhase48Tail sixteenInnerPhase48
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 17 E 0]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

private theorem phase48_inner_head_scalar (s x r u : Nat)
    (hhead : (x+1)%10+(7+r)=s) (hzero : (s+u)/10=0) :
    7≤s ∧ s≤9 := by
  exact ⟨by omega,by omega⟩

theorem phase48_sixteen_inner_head_range (E S : List Nat)
    (hEne : E≠[]) (hSne : S≠[])
    (hSr : exitCarry S.reverse 0=0)
    (hmap : sixteenInnerPhase48 E=S++[4]) :
    sixteenInnerPhase48 E=S++[4] ∧ 7≤S.headD 0 ∧ S.headD 0≤9 := by
  have hhead := ffba_seven_even_padded_head E S 1 0
    (7+exitCarry E.reverse 0) (2+exitCarry E 1) 4 hEne hSne hmap
  have hreverse := ffba_seven_even_reverse_head S 0 hSne
  have hzero : (S.headD 0+exitCarry S.tail.reverse 0)/10=0 := hreverse.symm.trans hSr
  exact ⟨hmap,phase48_inner_head_scalar (S.headD 0) (E.headD 0)
    (exitCarry E.reverse 0) (exitCarry S.tail.reverse 0) hhead hzero⟩

def SixteenPhase45DeepRows (o t c b a : Nat) : Prop :=
  (o=13 ∧ t=0 ∧ c=1 ∧ b=2 ∧ a=6) ∨
  (o=13 ∧ t=5 ∧ c=0 ∧ b=11 ∧ a=6) ∨
  (o=17 ∧ t=10 ∧ c=1 ∧ b=2 ∧ a=15) ∨
  (o=17 ∧ t=15 ∧ c=0 ∧ b=11 ∧ a=15)

private theorem sixteen_deep_source_scalar (o a u t c b : Nat)
    (ht : t≤18) (hc : c≤1)
    (hsource : (o=13 ∧ a=6 ∧ u=0) ∨ (o=17 ∧ a=15 ∧ u=1))
    (hquot : (t+c)/10=u)
    (halign : b=(t+1)%10+(t+c)%10) (hb : b=2 ∨ b=11) :
    SixteenPhase45DeepRows o t c b a := by
  rcases hsource with ⟨ho,ha,hu⟩ | ⟨ho,ha,hu⟩
  · rw [hu] at hquot
    have htc : t+c<10 := by omega
    have ht9 : t≤9 := by omega
    have htn : t≠9 := by
      intro hn
      have hc0 : c=0 := by omega
      have hb9 : b=9 := by
        simpa only [hn,hc0,Nat.reduceAdd,Nat.reduceMod] using halign
      rcases hb with hb2 | hb11
      · omega
      · omega
    have htm : (t+1)%10=t+1 := by omega
    have htcm : (t+c)%10=t+c := Nat.mod_eq_of_lt htc
    have hlin : b=2*t+1+c := by rw [htm,htcm] at halign; omega
    rcases hb with hb2 | hb11
    · exact Or.inl ⟨ho,by omega,by omega,hb2,ha⟩
    · exact Or.inr (Or.inl ⟨ho,by omega,by omega,hb11,ha⟩)
  · rw [hu] at hquot
    have ht9 : 9≤t := by omega
    have htn : t≠9 := by
      intro hn
      have hc1 : c=1 := by omega
      have hb0 : b=0 := by
        simpa only [hn,hc1,Nat.reduceAdd,Nat.reduceMod] using halign
      rcases hb with hb2 | hb11
      · omega
      · omega
    have ht10 : 10≤t := by omega
    have htm : (t+1)%10=t-9 := by omega
    have htcm : (t+c)%10=t+c-10 := by omega
    have hlin : b+19=2*t+c := by rw [htm,htcm] at halign; omega
    rcases hb with hb2 | hb11
    · exact Or.inr (Or.inr (Or.inl ⟨ho,by omega,by omega,hb2,ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ho,by omega,by omega,hb11,ha⟩))

/-- The two retained phase46 maps both exclude the head4 preimage. -/
theorem phase46_six_fifteen_four_impossible (B L : List Nat)
    (hB : bounded B) (hL : bounded L) (hL4 : L.headD 0=4)
    (hmap : L=sixPhase46Tail B ∨ L=phase52FifteenResidual B) : False := by
  rcases hmap with hsix | hfifteen
  · have hLower := six_phase46_tail_head_lower B L hsix
    have hbad : (6:Nat)≤4 := by simpa only [hL4] using hLower
    exact (by decide : ¬((6:Nat)≤4)) hbad
  · have hUpper : L.headD 0≤5 := by
      simpa only [hL4] using (by decide : (4:Nat)≤5)
    have hFive := phase46_fifteen_tail_five_port B L hB hL hfifteen hUpper
    exact (by decide : (4:Nat)≠5) (hL4.symm.trans hFive.2.1)

abbrev SixteenRemainingTrace (Q : Nat → List Nat) : Prop :=
  ∃ (o t a b : Nat) (V C J E S : List Nat),
    Q 45=8::9::5::o::t::V ∧ Q 46=(18::11::a::b::C)++[14] ∧
    Q 47=16::11::8::8::J ∧ Q 48=14::3::17::17::E ∧
    Q 49=7::8::11::16::S ∧
    bounded V ∧ bounded C ∧ bounded J ∧ bounded E ∧ bounded S ∧
    V≠[] ∧ C≠[] ∧ J≠[] ∧ E≠[] ∧ S≠[] ∧
    SixteenPhase45DeepRows o t (exitCarry V.reverse 1) b a ∧
    C=aligned V ((t+1)/10) 1 ∧ exitCarry V ((t+1)/10)=1 ∧
    J=sixteenInnerPhase46 b C ∧ E=aligned J 0 1 ∧
    exitCarry J 0=1 ∧ exitCarry J.reverse 1=1 ∧
    sixteenInnerPhase48 E=S++[4] ∧
    exitCarry S 1=0 ∧ exitCarry S.reverse 0=0 ∧
    7≤S.headD 0 ∧ S.headD 0≤9

abbrev ElevenOneSixteenRemainingJoinedTrace (Q : Nat → List Nat) : Prop :=
  ElevenOneSixteenPreimageJoinedTrace Q ∧ SixteenRemainingTrace Q

/-- The exact old producers remain first. Both phase46 arms select the
same head8 suffix, whose complete phase48 map and actual carry ports
then determine four earlier source rows. -/
theorem eleven_one_sixteen_remaining_sources (Q : Nat → List Nat)
    (hOld : ElevenOneSixteenPreimageJoinedTrace Q) :
    ElevenOneSixteenRemainingJoinedTrace Q := by
  refine ⟨hOld,?_⟩
  have hEarlier : ElevenOneEarlierSources Q := hOld.2.1.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  obtain ⟨L,U,S,h47new,h48new,h49new,hL,hU,hLne,hUne,hLr,hUword,h48full,hPair⟩ :=
    hOld.2.2.2
  obtain ⟨S16,D16,C16,F16,H16,q16,k16,r16,
    h49six,h50six,h51six,h52six,h53six,hS16,hD16,hC16,hF16,hH16,
    hS16ne,hD16ne,hC16ne,hF16ne,hH16ne,hD16word,hF16word,hS16r,hS16f,
    hq16,hk16,hr16,hq16b,hk16b,hr16b,hD16r,hF16r,hH16f,
    hD16Len,hC16Len,hF16Len,hH16Len,hMap50,hMap52,hSixteenRows⟩ := hOld.1.2
  have hSS : S16=S := by
    have hh := congrArg (fun X : List Nat => X.tail.tail.tail.tail)
      (h49six.symm.trans h49new)
    simpa only [List.tail_cons] using hh
  have hS : bounded S := by simpa only [hSS] using hS16
  have hSne : S≠[] := by simpa only [hSS] using hS16ne
  have hSf : exitCarry S 1=0 := by simpa only [hSS] using hS16f
  have hSr : exitCarry S.reverse 0=0 := by simpa only [hSS] using hS16r
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR,hOne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hEvenRows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hw : w=5 := by simpa only [h45,List.tail_cons,List.headD_cons] using hw5
  have h47tails : n::K=11::8::L := (List.cons.inj (h47.symm.trans h47new)).2
  have hn : n=11 := (List.cons.inj h47tails).1
  have hKshape : K=8::L := (List.cons.inj h47tails).2
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem a hx
  have hActualRows : SixteenPhase46SourceRows (O.headD 0)
      (exitCarry O.tail.reverse 1) a (K.headD 0)
      (exitCarry K.tail.reverse 1) (D.headD 0) := by
    have hh := hOld.2.2.1
    unfold SixteenPhase46ActualRows at hh
    simpa only [h45,h46,hAshape,h47,h48,List.cons_append,
      List.tail_cons,List.headD_cons] using hh
  have hSource : (O.headD 0=13 ∧ a=6 ∧ exitCarry O.tail.reverse 1=0) ∨
      (O.headD 0=17 ∧ a=15 ∧ exitCarry O.tail.reverse 1=1) := by
    rcases hActualRows with h13 | h17
    · exact Or.inl ⟨h13.1,h13.2.2.1,h13.2.1⟩
    · exact Or.inr ⟨h17.1,h17.2.2.1,h17.2.1⟩
  have hKmap : K=elevenPhase46Tail A := by
    have hh : 11::K=sevenPhase46Residual (11::A) 1 0 := by
      simpa only [hn] using hMap46
    rw [phase46_eleven_complete_factor A hA] at hh
    exact (List.cons.inj hh).2
  have hCut46 : (a=6 ∧ L=sixPhase46Tail B) ∨
      (a=15 ∧ L=phase52FifteenResidual B) := by
    rcases hSource with ⟨ho,ha,hu⟩ | ⟨ho,ha,hu⟩
    · have hh : 8::L=elevenPhase46Tail (6::B) := by
        simpa only [hKshape,hAshape,ha] using hKmap
      rw [phase46_six_complete_factor B hB] at hh
      exact Or.inl ⟨ha,(List.cons.inj hh).2⟩
    · have hh : 8::L=elevenPhase46Tail (15::B) := by
        simpa only [hKshape,hAshape,ha] using hKmap
      rw [phase46_fifteen_complete_factor B hB] at hh
      exact Or.inr ⟨ha,(List.cons.inj hh).2⟩
  have hMapOr : L=sixPhase46Tail B ∨ L=phase52FifteenResidual B := by
    rcases hCut46 with hh | hh
    · exact Or.inl hh.2
    · exact Or.inr hh.2
  have hSelected : L.headD 0=8 ∧ exitCarry L.tail.reverse 1=1 ∧
      U.headD 0=17 ∧ exitCarry U.reverse 0=1 := by
    rcases hPair with h4 | h8
    · exact False.elim (phase46_six_fifteen_four_impossible B L hB hL h4.1 hMapOr)
    · exact h8
  obtain ⟨l,J,hLcons⟩ := List.exists_cons_of_ne_nil hLne
  have hl : l=8 := by simpa only [hLcons,List.headD_cons] using hSelected.1
  have hLshape : L=8::J := by simpa only [hl] using hLcons
  have hJ : bounded J := by
    intro x hx
    apply hL x
    rw [hLshape]
    exact List.mem_cons_of_mem 8 hx
  have hJr : exitCarry J.reverse 1=1 := by
    simpa only [hLshape,List.tail_cons] using hSelected.2.1
  have hJf : exitCarry J 0=1 := by
    simpa only [hKshape,hLshape,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hKf
  have hJne : J≠[] := by
    intro hnJ
    have hbad : (0:Nat)=1 := by simpa only [hnJ,exitCarry] using hJf
    exact (by decide : (0:Nat)≠1) hbad
  obtain ⟨u,E,hUcons⟩ := List.exists_cons_of_ne_nil hUne
  have hu : u=17 := by simpa only [hUcons,List.headD_cons] using hSelected.2.2.1
  have hUshape : U=17::E := by simpa only [hu] using hUcons
  have hE : bounded E := by
    intro x hx
    apply hU x
    rw [hUshape]
    exact List.mem_cons_of_mem 17 hx
  have hEword : E=aligned J 0 1 := by
    have hh : U=17::aligned J 0 1 := by
      simpa only [hLshape,aligned_cons,hJr,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hUword
    exact (List.cons.inj (hUshape.symm.trans hh)).2
  have hEne : E≠[] := by
    intro hnE
    obtain ⟨j,W,hJcons⟩ := List.exists_cons_of_ne_nil hJne
    have hh := hEword
    rw [hnE,hJcons,aligned_cons] at hh
    cases hh
  have h48inner : sixteenInnerPhase48 E=S++[4] := by
    have hh := h48full
    rw [hUshape,phase48_seventeen_seventeen_complete_factor E hE] at hh
    have hc : 16::sixteenInnerPhase48 E=16::(S++[4]) := by
      simpa only [List.cons_append] using hh
    exact (List.cons.inj hc).2
  have hRange := phase48_sixteen_inner_head_range E S hEne hSne hSr h48inner
  have hEightSources := phase46_six_fifteen_eight_sources B L hB hSelected.1 hMapOr
  obtain ⟨b,C,hBshape,hC,hBrows,hLfactor⟩ := hEightSources.2
  have hJmap : J=sixteenInnerPhase46 b C :=
    (List.cons.inj (hLshape.symm.trans hLfactor)).2
  have hCne : C≠[] := phase46_eight_suffix_nonempty b C J hBrows hJmap hJr
  obtain ⟨o,T,hOshape⟩ := List.exists_cons_of_ne_nil hOne
  have hT : bounded T := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem o hx
  have hSourceT : (o=13 ∧ a=6 ∧ exitCarry T.reverse 1=0) ∨
      (o=17 ∧ a=15 ∧ exitCarry T.reverse 1=1) := by
    simpa only [hOshape,List.headD_cons,List.tail_cons] using hSource
  have hoDiv : o/10=1 := by
    rcases hSourceT with ⟨ho,ha,hr⟩ | ⟨ho,ha,hr⟩
    · simp only [ho,Nat.reduceDiv]
    · simp only [ho,Nat.reduceDiv]
  have hBword : B=aligned T 1 1 := by
    have hh := hAword
    rw [hOshape,aligned_cons] at hh
    have htail := (List.cons.inj (hAshape.symm.trans hh)).2
    simpa only [Nat.add_zero,hoDiv] using htail
  have hTf : exitCarry T 1=1 := by
    simpa only [hOshape,exitCarry,Nat.add_zero,hoDiv] using hOf
  have hTne : T≠[] := by
    intro hnT
    have hBnil : B=[] := by
      simpa only [hnT,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hBword
    have hh : ([] : List Nat)=b::C := hBnil.symm.trans hBshape
    cases hh
  obtain ⟨t,V,hTshape⟩ := List.exists_cons_of_ne_nil hTne
  have ht : t≤18 := by
    apply hT t
    rw [hTshape]
    exact List.mem_cons_self
  have hV : bounded V := by
    intro x hx
    apply hT x
    rw [hTshape]
    exact List.mem_cons_of_mem t hx
  have hc : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hquot : (t+exitCarry V.reverse 1)/10=exitCarry T.reverse 1 := by
    simp only [hTshape,List.reverse_cons,exit_append,exitCarry]
  have hAlign : b=(t+1)%10+(t+exitCarry V.reverse 1)%10 := by
    have hh := ffba_seven_even_aligned_head T B 1 1 hTne hBword
    simpa only [hTshape,hBshape,List.headD_cons,List.tail_cons] using hh
  have hDeep := sixteen_deep_source_scalar o a (exitCarry T.reverse 1)
    t (exitCarry V.reverse 1) b ht hc hSourceT hquot hAlign hBrows
  have hCword : C=aligned V ((t+1)/10) 1 := by
    have hh := hBword
    rw [hTshape,aligned_cons] at hh
    exact (List.cons.inj (hBshape.symm.trans hh)).2
  have hVf : exitCarry V ((t+1)/10)=1 := by
    simpa only [hTshape,exitCarry] using hTf
  have hVne : V≠[] := by
    intro hnV
    apply hCne
    simpa only [hnV,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hCword
  refine ⟨o,t,a,b,V,C,J,E,S,?_,?_,?_,?_,h49new,
    hV,hC,hJ,hE,hS,hVne,hCne,hJne,hEne,hSne,hDeep,hCword,hVf,
    hJmap,hEword,hJf,hJr,h48inner,hSf,hSr,hRange.2.1,hRange.2.2⟩
  · simpa only [hw,hOshape,hTshape] using h45
  · simpa only [hn,hAshape,hBshape] using h46
  · simpa only [hLshape] using h47new
  · simpa only [hUshape] using h48new

theorem returning_phase43_seven_eight_eleven_one_sixteen_remaining
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((((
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
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_sixteen_preimages Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact eleven_one_sixteen_remaining_sources Q (hKeep.2 h11 hone h16)

theorem returning_phase12_two_second9_seven_eight_eleven_one_sixteen_remaining
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (((((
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
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_sixteen_preimages Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact eleven_one_sixteen_remaining_sources Q (hKeep.2 h11 hone h16)

end PhaseFortyThreeSevenEightElevenOneSixteenRemaining
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.phase46_eight_complete_factors
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.phase46_six_fifteen_eight_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.phase46_eight_suffix_nonempty
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.phase48_seventeen_seventeen_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.phase48_sixteen_inner_head_range
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.phase46_six_fifteen_four_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.eleven_one_sixteen_remaining_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.returning_phase43_seven_eight_eleven_one_sixteen_remaining
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneSixteenRemaining.returning_phase12_two_second9_seven_eight_eleven_one_sixteen_remaining
