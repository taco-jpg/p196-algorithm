import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneThirteenTwelveHeads
import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFront

/-! A same-word join of the opening phase6 residual with the later
phase8--13 filter in the thirteen/twelve arm. The previous full B12
producer remains a literal conclusion prefix before the added bound. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenNineElevenSource PhaseTwelvePrefix
open PhaseEightSixteenPrefix PhaseNineTwoCellSource PhaseSevenTwelveOneSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ThirteenTwelveFourthHeads

abbrev SevenFourthSet (f : Nat) : Prop :=
  f=11 ∨ f=12 ∨ f=13 ∨ f=14 ∨ f=16

abbrev SevenLinkedFronts (f c e k d : Nat) : Prop :=
  (f=11 ∧ c=1 ∧ e=4 ∧ d=10) ∨
  (f=12 ∧ c=0 ∧ e=5 ∧ d=11) ∨
  (f=12 ∧ c=1 ∧ e=6 ∧ d=12) ∨
  (f=13 ∧ c=0 ∧ e=7 ∧ d=13) ∨
  (f=14 ∧ c=0 ∧ e=9 ∧ k=0 ∧ d=15) ∨
  (f=16 ∧ c=0 ∧ e=13 ∧ d=10) ∨
  (f=16 ∧ c=1 ∧ e=14 ∧ d=11)

private theorem scalar_outlet_one_lower
    (f c : Nat) (hc : c≤1) (hFr : (f+c)/10=1) : 9≤f := by
  omega

private theorem scalar_bad_fourth_complement
    (f : Nat) (hlo : 9≤f) (hf : f≤16) (hgood : ¬ SevenFourthSet f) :
    f=9 ∨ f=10 ∨ f=15 := by
  simp only [SevenFourthSet] at hgood
  omega

private theorem scalar_bounded_carry_bit
    (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by
  omega

private theorem scalar_fourth_filter
    (f c e k d : Nat) (hf : f≤16) (hc : c≤1) (hk : k≤1)
    (hFr : (f+c)/10=1)
    (he : e=(f+1)%10+(f+c)%10)
    (hd : d=e%10+(6+(e+k)/10)%10)
    (hset : PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet d) :
    SevenFourthSet f ∧ SevenLinkedFronts f c e k d := by
  have hc01 : c=0 ∨ c=1 := scalar_bounded_carry_bit c hc
  have hk01 : k=0 ∨ k=1 := scalar_bounded_carry_bit k hk
  have hHead : SevenFourthSet f := by
    by_cases hgood : SevenFourthSet f
    · exact hgood
    · have hlo : 9≤f := scalar_outlet_one_lower f c hc hFr
      have hbad : f=9 ∨ f=10 ∨ f=15 :=
        scalar_bad_fourth_complement f hlo hf hgood
      simp only [PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet] at hset
      rcases hbad with rfl|rfl|rfl <;>
        rcases hc01 with rfl|rfl <;>
        rcases hk01 with rfl|rfl <;>
        simp only [Nat.reduceAdd,Nat.reduceMod] at he <;>
        subst e <;>
        simp_all only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] <;> omega
  have hlinked : SevenLinkedFronts f c e k d := by
    have hheads := hHead
    simp only [SevenFourthSet] at hheads
    simp only [PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet] at hset
    rcases hheads with rfl|rfl|rfl|rfl|rfl <;>
      rcases hc01 with rfl|rfl <;>
      rcases hk01 with rfl|rfl <;>
      simp only [Nat.reduceAdd,Nat.reduceMod] at he <;>
      subst e <;>
      simp_all only [SevenLinkedFronts,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] <;> first | decide | omega
  exact ⟨hHead,hlinked⟩

/-- The carries are the reverse exits of the actual F and E tails.
The complete aligned E word and phase8 terminal16 equation are inputs. -/
theorem aligned_one_zero_phase8_head_filter
    (F E D : List Nat) (hF : bounded F) (hFne : F≠[])
    (hupper : F.headD 0≤16) (hE : bounded E) (hDne : D≠[])
    (hFr : exitCarry F.reverse 0=1)
    (hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])
    (hfull : phase8Residual E 0 6=D++[16])
    (hset : PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet (D.headD 0)) :
    SevenFourthSet (F.headD 0) ∧
      SevenLinkedFronts (F.headD 0) (exitCarry F.tail.reverse 0)
        (E.headD 0) (exitCarry E.tail.reverse 0) (D.headD 0) := by
  cases F with
  | nil => exact False.elim (hFne rfl)
  | cons f J =>
    have hJ : bounded J := by
      intro x hx
      exact hF x (List.mem_cons_of_mem f hx)
    let c := exitCarry J.reverse 0
    have hc : c≤1 := exit_bound J.reverse 0 (by decide)
      (fun x hx => hJ x (List.mem_reverse.mp hx))
    have hFr' : (f+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hFr
    let e := (f+1)%10+(f+c)%10
    let K := N152CarrySeparation.NeutralRunInverse.aligned J ((f+1)/10) 0++[8]
    have hEword : E=e::K := by
      simpa only [aligned_cons,List.cons_append,c,e,K] using hEfull
    have hK : bounded K := by
      intro x hx
      apply hE x
      rw [hEword]
      exact List.mem_cons_of_mem e hx
    let k := exitCarry K.reverse 0
    have hk : k≤1 := exit_bound K.reverse 0 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    have hEr : exitCarry (e::K).reverse 0=(e+k)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry,k]
    cases D with
    | nil => exact False.elim (hDne rfl)
    | cons d L =>
      have hd : d=e%10+(6+(e+k)/10)%10 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hfull
        rw [hEword] at hh
        change e%10+(6+exitCarry (e::K).reverse 0)%10=d at hh
        simpa only [hEr] using hh.symm
      have hresult := scalar_fourth_filter f c e k d
        hupper hc hk hFr' rfl hd hset
      simpa only [List.headD_cons,List.tail_cons,hEword,c,k] using hresult

end ThirteenTwelveFourthHeads

/-- The F here is identified through the entire same Q7 word before
the opening upper bound and later phase9 restriction are combined. -/
theorem returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hs : (Q 7).tail.headD 0=13)
    (hv : (Q 7).tail.tail.headD 0=12) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      bounded (Q 8) ∧ bounded (Q 9) ∧
      phase8Prefix (Q 8) 8=Q 9++[16] ∧
      Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
      exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 ∧
      ∃ r s A T D, bounded A ∧ A≠[] ∧ R=r::s::A ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧ T=residualImage A s z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) ∧
        bounded D ∧ D≠[] ∧ D=(Q 9).tail.tail ∧
        PhaseNineThreeSourceFronts (Q 9) (A++[z,14]) D r s ∧
        ∃ p b a x E k U u v F l,
          Q 9=p::b::D ∧ bounded E ∧ E≠[] ∧ Q 8=a::x::E ∧
          k=(x+(a+1)/10)/10 ∧
          PhaseEightTwelveOneFront p b a x k (exitCarry (x::E).reverse 0) ∧
          phase8Residual E k x=D++[16] ∧
          (x=9 → exitCarry E.reverse 0=1) ∧
          bounded U ∧ U≠[] ∧ Q 7=8::U ∧
          exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
          Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
          exitCarry (Q 8) 1=0 ∧
          bounded F ∧ F≠[] ∧ U=u::v::F ∧ l=(v+1)/10 ∧
          FirstAlignedCell a u (exitCarry (v::F).reverse 0) ∧
          SecondAlignedCell x (exitCarry (v::F).reverse 0) v
            (exitCarry F.reverse 0) l ∧
          exitCarry F l=0 ∧
          E=N152CarrySeparation.NeutralRunInverse.aligned F l 0++[8] ∧
          l=1 ∧
          PhaseSevenTwelveOneJoint.SixFronts p b a x k
            (exitCarry (x::E).reverse 0) u v
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l ∧
          PhaseSevenNextFronts.FourB12Fronts p b a x k
            (exitCarry (x::E).reverse 0) u v
            (exitCarry (v::F).reverse 0) (exitCarry F.reverse 0) l ∧
          PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet (D.headD 0) ∧
          ThirteenTwelveFourthHeads.SevenFourthSet (F.headD 0) ∧
          ThirteenTwelveFourthHeads.SevenLinkedFronts (F.headD 0)
            (exitCarry F.tail.reverse 0) (E.headD 0)
            (exitCarry E.tail.reverse 0) (D.headD 0) := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset⟩ :=
    returning_phase10_twelve_one_thirteen_twelve_phase9_heads
      Q h R z hz hrow10 V B htrace hs hv
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hports : x=6 ∧ k=0 ∧ l=1 ∧ exitCarry F.reverse 0=1 := by
    rcases hfour with hfirstRow|hsecondRow|hthirdRow
    · rcases hfirstRow.2.2 with hleft|hright
      · obtain ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩ := hleft
        have hbad : (9:Nat)=12 := hv.symm.trans hv12
        exact False.elim ((by decide : (9:Nat)≠12) hbad)
      · obtain ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩ := hright
        have hbad : (9:Nat)=12 := hv.symm.trans hv12
        exact False.elim ((by decide : (9:Nat)≠12) hbad)
    · obtain ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩ := hsecondRow
      have hbad : (11:Nat)=13 := hu.symm.trans hu13
      exact False.elim ((by decide : (11:Nat)≠13) hbad)
    · obtain ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩ := hthirdRow
      exact ⟨hx,hk,hl,hd⟩
  obtain ⟨hx6,hk0,hlone,hFr0⟩ := hports
  have hrow7' : Q 7=8::13::12::F := by
    simpa only [hUword,hu13,hv12] using h7word
  have hupper : F.headD 0≤16 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hbound, _⟩ :=
      returning_phase0_seven_thirteen_twelve_complete_front Q h F hrow7'
    exact hbound
  have hEfull1 : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8] := by
    simpa only [hlone] using hEfull
  have hfull6 : phase8Residual E 0 6=D++[16] := by
    simpa only [hx6,hk0] using hfull
  have hFourth := ThirteenTwelveFourthHeads.aligned_one_zero_phase8_head_filter
    F E D hF hFne hupper hE hDne hFr0 hEfull1 hfull6 hset
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFourth.1,hFourth.2⟩

#print axioms ThirteenTwelveFourthHeads.aligned_one_zero_phase8_head_filter
#print axioms returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads
end UniformCapLeftTailDynamics
