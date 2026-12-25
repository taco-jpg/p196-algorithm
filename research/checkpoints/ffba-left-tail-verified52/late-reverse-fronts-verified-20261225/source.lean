import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveFourthHeads
import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwelveOneUniqueFront

/-! Preserve the actual reverse carry after the surviving phase9 head.
The phase13 restriction fixes three of these same-tail carry values. -/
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

namespace ThirteenTwelveLateReverseFronts

abbrev LateReverseFronts (d c : Nat) : Prop :=
  (d=10 → c=1) ∧ (d=11 → c=0) ∧ (d=12 → c=1)

private theorem scalar_bounded_carry_bit
    (x : Nat) (hx : x≤1) : x=0 ∨ x=1 := by
  omega

private theorem scalar_reverse_fronts
    (d c a e t n w k q : Nat)
    (hc : c≤1) (he : e≤1) (hn : n≤1) (hk : k≤1)
    (ha : a=(d+1)%10+(d+c)%10)
    (ht : t=a%10+(8+(a+e)/10)%10)
    (hw : w=(t+1)%10+(t+n)%10)
    (hq : q=w%10+4+(w+k)/10)
    (hstate : q=5 ∨ q=7 ∨ q=8) : LateReverseFronts d c := by
  have hc01 : c=0 ∨ c=1 := scalar_bounded_carry_bit c hc
  have he01 : e=0 ∨ e=1 := scalar_bounded_carry_bit e he
  have hn01 : n=0 ∨ n=1 := scalar_bounded_carry_bit n hn
  have hk01 : k=0 ∨ k=1 := scalar_bounded_carry_bit k hk
  constructor
  · intro hd
    subst d
    rcases hc01 with rfl|rfl
    · rcases he01 with rfl|rfl <;>
        rcases hn01 with rfl|rfl <;>
        rcases hk01 with rfl|rfl <;>
        subst a <;> subst t <;> subst w <;> subst q <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hstate <;>
        omega
    · rfl
  · constructor
    · intro hd
      subst d
      rcases hc01 with rfl|rfl
      · rfl
      · rcases he01 with rfl|rfl <;>
          rcases hn01 with rfl|rfl <;>
          rcases hk01 with rfl|rfl <;>
          subst a <;> subst t <;> subst w <;> subst q <;>
          simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hstate <;>
          omega
    · intro hd
      subst d
      rcases hc01 with rfl|rfl
      · rcases he01 with rfl|rfl <;>
          rcases hn01 with rfl|rfl <;>
          rcases hk01 with rfl|rfl <;>
          subst a <;> subst t <;> subst w <;> subst q <;>
          simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hstate <;>
          omega
      · rfl

/-- The retained phase13 state determines the actual reverse exit after D.head. -/
theorem aligned_one_residual_eight_reverse_fronts
    (D A T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hD : bounded D) (hDne : D≠[]) (hupper : D.headD 0≤16)
    (hA : bounded A) (hAne : A≠[]) (hT : bounded T) (hTne : T≠[])
    (hW : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hDr : exitCarry D.reverse 1=1)
    (hTr : exitCarry T.reverse 1=1)
    (hAword : A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1)
    (hTword : T=residualImage A 8 z)
    (hstate :
      (phase12Prefix
        (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=5 ∨
      (phase12Prefix
        (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=7 ∨
      (phase12Prefix
        (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=8) :
    LateReverseFronts (D.headD 0) (exitCarry D.tail.reverse 1) := by
  have hzbit : (z+1)/10≤1 := by
    rcases hz with rfl|rfl <;> decide
  cases D with
  | nil => exact False.elim (hDne rfl)
  | cons d C =>
    have hC : bounded C := by
      intro x hx
      exact hD x (List.mem_cons_of_mem d hx)
    let c := exitCarry C.reverse 1
    have hc : c≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hDr' : (d+c)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hDr
    cases A with
    | nil => exact False.elim (hAne rfl)
    | cons a H =>
      have hH : bounded H := by
        intro x hx
        exact hA x (List.mem_cons_of_mem a hx)
      let e := exitCarry H.reverse ((z+1)/10)
      have he : e≤1 := exit_bound H.reverse ((z+1)/10) hzbit
        (fun x hx => hH x (List.mem_reverse.mp hx))
      have ha : a=(d+1)%10+(d+c)%10 := by
        have hh := congrArg (fun L : List Nat => L.headD 0) hAword
        simpa only [aligned_cons,List.cons_append,List.headD_cons,c] using hh
      have hAr : exitCarry (a::H).reverse ((z+1)/10)=(a+e)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,e]
      cases T with
      | nil => exact False.elim (hTne rfl)
      | cons t N =>
        have hN : bounded N := by
          intro x hx
          exact hT x (List.mem_cons_of_mem t hx)
        let n := exitCarry N.reverse 1
        have hn : n≤1 := exit_bound N.reverse 1 (by decide)
          (fun x hx => hN x (List.mem_reverse.mp hx))
        have ht : t=a%10+(8+(a+e)/10)%10 := by
          have hh := congrArg (fun L : List Nat => L.headD 0) hTword
          change t=a%10+(8+exitCarry (a::H).reverse ((z+1)/10))%10 at hh
          simpa only [hAr] using hh
        have hTr' : (t+n)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,n] using hTr
        let w := (t+1)%10+(t+n)%10
        let K := N152CarrySeparation.NeutralRunInverse.aligned N ((t+1)/10) 1
        have hWword :
            N152CarrySeparation.NeutralRunInverse.aligned (t::N) 1 1=w::K := by
          simp only [aligned_cons,w,K,n]
        have hK : bounded K := by
          intro x hx
          apply hW x
          rw [hWword]
          exact List.mem_cons_of_mem w hx
        let k := exitCarry K.reverse 0
        have hk : k≤1 := exit_bound K.reverse 0 (by decide)
          (fun x hx => hK x (List.mem_reverse.mp hx))
        have hw : w≤18 := by
          have h1 := Nat.mod_lt (t+1) (by decide : 0<10)
          have h2 := Nat.mod_lt (t+n) (by decide : 0<10)
          dsimp only [w]
          omega
        have hWr : exitCarry (w::K).reverse 0=(w+k)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry,k]
        have hwrbit : (w+k)/10≤1 := by omega
        have hpad : (4+(w+k)/10)%10=4+(w+k)/10 :=
          Nat.mod_eq_of_lt (by omega)
        have hthird :
            (phase12Prefix (0::4::w::K)).tail.tail.headD 0=
              w%10+4+(w+k)/10 := by
          have hh := ffba_thirteen_twelve_third12 0 4 w K
          simpa only [Nat.reduceDiv,Nat.add_zero,Nat.zero_add,hWr,hpad,
            Nat.add_assoc] using hh
        have hstatescalar :
            w%10+4+(w+k)/10=5 ∨
            w%10+4+(w+k)/10=7 ∨
            w%10+4+(w+k)/10=8 := by
          simpa only [hWword,hthird] using hstate
        have hresult := scalar_reverse_fronts
          d c a e t n w k (w%10+4+(w+k)/10)
          hc he hn hk ha ht rfl rfl hstatescalar
        simpa only [List.headD_cons,List.tail_cons,c] using hresult

end ThirteenTwelveLateReverseFronts

/-- Every B12 trace now uses its unique thirteen/twelve front. All previous
complete late words and linked fourth-cell rows remain before the new carry facts. -/
theorem returning_phase10_twelve_one_late_reverse_fronts
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B) :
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
            (exitCarry E.tail.reverse 0) (D.headD 0) ∧
          ThirteenTwelveLateReverseFronts.LateReverseFronts
            (D.headD 0) (exitCarry D.tail.reverse 1) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked⟩ :=
    returning_phase10_twelve_one_thirteen_twelve_phase7_fourth_heads
      Q h R z hz hrow10 V B htrace hs hv
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hfixed : p=15 ∧ b=13 ∧ a=7 ∧ x=6 ∧ k=0 := by
    have hrows := hfour
    simp only [PhaseSevenNextFronts.FourB12Fronts] at hrows
    omega
  obtain ⟨hp15,hb13,ha7,hx6,hk0⟩ := hfixed
  have hports : r=12 ∧ s=8 ∧ exitCarry D 1=1 ∧
      exitCarry D.reverse 1=1 ∧
      A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
    rcases hfront9 with hh|hh|hh
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hp11 : p=11 := by
        simpa only [List.headD_cons] using he
      omega
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hp11 : p=11 := by
        simpa only [List.headD_cons] using he
      omega
    · exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  obtain ⟨hr12,hs8,hDf,hDr,hDimage⟩ := hports
  have hfull6 : PhaseSevenTwelveOneSource.phase8Residual E 0 6=D++[16] := by
    simpa only [hx6,hk0] using hfull
  have hupper := PhaseTenTwelveOneThirteenTwelveHeads.phase8_six_residual_head_upper
    E D hE hEne hDne hfull6
  have hTi8 : T=residualImage A 8 z := by
    simpa only [hs8] using hTi
  let W := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  have hrow12' : Q 12=(0::4::W)++[2] := h12
  obtain ⟨hU12,h13,h13bound,h13f,h13r,h14⟩ :=
    returning_phase12_two_fourteen_prefix Q h (0::4::W) hrow12'
  have hW : bounded W := by
    intro y hy
    exact hU12 y (List.mem_cons_of_mem 0 (List.mem_cons_of_mem 4 hy))
  have hthird : (Q 13).tail.tail.headD 0=5 ∨
      (Q 13).tail.tail.headD 0=7 ∨ (Q 13).tail.tail.headD 0=8 := by
    rcases hstates with h0|h1|h2|h3 <;> omega
  have hstate :
      (phase12Prefix (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=5 ∨
      (phase12Prefix (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=7 ∨
      (phase12Prefix (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=8 := by
    simpa only [h13,W] using hthird
  have hlate := ThirteenTwelveLateReverseFronts.aligned_one_residual_eight_reverse_fronts
    D A T z hz hD hDne hupper hA hAne hT hTne hW hDr hTr hDimage hTi8 hstate
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate⟩

#print axioms ThirteenTwelveLateReverseFronts.aligned_one_residual_eight_reverse_fronts
#print axioms returning_phase10_twelve_one_late_reverse_fronts
end UniformCapLeftTailDynamics
