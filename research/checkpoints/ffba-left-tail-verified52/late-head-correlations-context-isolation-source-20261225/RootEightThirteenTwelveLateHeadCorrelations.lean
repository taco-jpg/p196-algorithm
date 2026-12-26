import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveLateReverseFronts

/-! Preserve the joint phase9/10/11/12/13 heads and the actual intervening carries. -/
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

namespace ThirteenTwelveLateHeadCorrelations

abbrev NineLateRows (d c a t n w q : Nat) : Prop :=
  (d=10 ∧ c=1 ∧ a=2 ∧ t=10 ∧ n=0 ∧ w=1 ∧ q=5) ∨
  (d=11 ∧ c=0 ∧ a=3 ∧ t=11 ∧ n=0 ∧ w=3 ∧ q=7) ∨
  (d=11 ∧ c=0 ∧ a=3 ∧ t=11 ∧ n=1 ∧ w=4 ∧ q=8) ∨
  (d=12 ∧ c=1 ∧ a=6 ∧ t=14 ∧ n=1 ∧ w=10 ∧ q=5) ∨
  (d=13 ∧ c=0 ∧ a=7 ∧ t=15 ∧ n=1 ∧ w=12 ∧ q=7) ∨
  (d=13 ∧ c=1 ∧ a=8 ∧ t=16 ∧ n=0 ∧ w=13 ∧ q=8) ∨
  (d=15 ∧ c=0 ∧ a=11 ∧ t=10 ∧ n=0 ∧ w=1 ∧ q=5) ∨
  (d=15 ∧ c=1 ∧ a=12 ∧ t=11 ∧ n=0 ∧ w=3 ∧ q=7) ∨
  (d=15 ∧ c=1 ∧ a=12 ∧ t=11 ∧ n=1 ∧ w=4 ∧ q=8)

private theorem scalar_carry_cases (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  omega

private theorem scalar_mod_pair_le_eighteen (a b : Nat) :
    a%10+b%10≤18 := by
  have ha := Nat.mod_lt a (by decide : 0<10)
  have hb := Nat.mod_lt b (by decide : 0<10)
  omega

private theorem scalar_four_pad (w k : Nat) (hw : w≤18) (hk : k≤1) :
    (w+k)/10≤1 ∧ (4+(w+k)/10)%10=4+(w+k)/10 := by
  have hq : (w+k)/10≤1 := by omega
  have hp : 4+(w+k)/10<10 := by omega
  exact ⟨hq,Nat.mod_eq_of_lt hp⟩

private theorem scalar_late_rows
    (d c a e t n w k q : Nat)
    (hset : PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet d)
    (hc : c≤1) (he : e≤1) (hn : n≤1) (hk : k≤1)
    (ha : a=(d+1)%10+(d+c)%10)
    (ht : t=a%10+(8+(a+e)/10)%10)
    (hw : w=(t+1)%10+(t+n)%10)
    (hq : q=w%10+4+(w+k)/10)
    (hstate : q=5 ∨ q=7 ∨ q=8) : NineLateRows d c a t n w q := by
  have hc01 : c=0 ∨ c=1 := scalar_carry_cases c hc
  have he01 : e=0 ∨ e=1 := scalar_carry_cases e he
  have hn01 : n=0 ∨ n=1 := scalar_carry_cases n hn
  have hk01 : k=0 ∨ k=1 := scalar_carry_cases k hk
  simp only [PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet] at hset
  rcases hset with rfl|rfl|rfl|rfl|rfl <;>
    rcases hc01 with rfl|rfl <;>
    rcases he01 with rfl|rfl <;>
    rcases hn01 with rfl|rfl <;>
    rcases hk01 with rfl|rfl <;>
    subst a <;> subst t <;> subst w <;> subst q <;>
    simp_all [NineLateRows]

/-- The exact late scalar chain has nine correlated rows; all carries come from the displayed suffixes. -/
theorem aligned_one_residual_eight_late_rows
    (D A T : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hD : bounded D) (hDne : D≠[]) (hset : PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet (D.headD 0))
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
    NineLateRows (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
      (T.headD 0) (exitCarry T.tail.reverse 1)
      ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
      ((phase12Prefix (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0) := by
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
        have hw : w≤18 := scalar_mod_pair_le_eighteen (t+1) (t+n)
        have hWr : exitCarry (w::K).reverse 0=(w+k)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry,k]
        obtain ⟨hwrbit,hpad⟩ := scalar_four_pad w k hw hk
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
        have hsetd : PhaseTenTwelveOneThirteenTwelveHeads.NineHeadSet d := by
          simpa only [List.headD_cons] using hset
        have hresult := scalar_late_rows
          d c a e t n w k (w%10+4+(w+k)/10)
          hsetd hc he hn hk ha ht rfl rfl hstatescalar
        simpa only [List.headD_cons,List.tail_cons,c,n,hWword,hthird] using hresult

abbrev LateBSecond (d b : Nat) : Prop :=
  ((d=10 ∨ d=12) → (b=9 ∨ b=10)) ∧
  ((d=11 ∨ d=13) → (b=14 ∨ b=15))

/-- The late rows couple the same phase9 source head to the original B second cell. -/
theorem nine_rows_original_B_second
    (d c a t n w q c13 r c14 b : Nat)
    (hrows : NineLateRows d c a t n w q)
    (hstate : HeadTwoFourThirdState q c13 r c14 b) : LateBSecond d b := by
  simp only [NineLateRows,HeadTwoFourThirdState,LateBSecond] at *
  omega

end ThirteenTwelveLateHeadCorrelations

/-- Every B12 trace now uses its unique thirteen/twelve front. All previous
complete late words and linked fourth-cell rows remain before the new carry facts. -/
theorem returning_phase10_twelve_one_late_head_correlations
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
            (D.headD 0) (exitCarry D.tail.reverse 1) ∧
          ThirteenTwelveLateHeadCorrelations.NineLateRows
            (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
            (T.headD 0) (exitCarry T.tail.reverse 1)
            ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
            ((Q 13).tail.tail.headD 0) ∧
          ThirteenTwelveLateHeadCorrelations.LateBSecond (D.headD 0) (B.tail.headD 0) := by
  obtain ⟨hs,hv⟩ := returning_phase10_twelve_one_phase7_thirteen_twelve
    Q h R z hz hrow10 V B htrace
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate⟩ :=
    returning_phase10_twelve_one_late_reverse_fronts
      Q h R z hz hrow10 V B htrace
  have hu13 : u=13 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hv12 : v=12 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hv
  have hfixed : p=15 ∧ b=13 ∧ a=7 ∧ x=6 ∧ k=0 := by
    rcases hfour with hfirst|hsecond|hthird
    · rcases hfirst.2.2 with hleft|hright
      · obtain ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩ := hleft
        have hbad : (9:Nat)=12 := hv.symm.trans hv12
        exact False.elim ((by decide : (9:Nat)≠12) hbad)
      · obtain ⟨ha,hx,hk,he,hu,hv,hc,hd,hl⟩ := hright
        have hbad : (9:Nat)=12 := hv.symm.trans hv12
        exact False.elim ((by decide : (9:Nat)≠12) hbad)
    · obtain ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩ := hsecond
      have hbad : (11:Nat)=13 := hu.symm.trans hu13
      exact False.elim ((by decide : (11:Nat)≠13) hbad)
    · obtain ⟨hp,hb,ha,hu,hc,hl,hx,hk,he,hv,hd⟩ := hthird
      exact ⟨hp,hb,ha,hx,hk⟩
  obtain ⟨hp15,hb13,ha7,hx6,hk0⟩ := hfixed
  have hports : r=12 ∧ s=8 ∧ exitCarry D 1=1 ∧
      exitCarry D.reverse 1=1 ∧
      A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 := by
    rcases hfront9 with hh|hh|hh
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hp11 : p=11 := by
        simpa only [List.headD_cons] using he
      have hbad : (15:Nat)=11 := hp15.symm.trans hp11
      exact False.elim ((by decide : (15:Nat)≠11) hbad)
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hp11 : p=11 := by
        simpa only [List.headD_cons] using he
      have hbad : (15:Nat)=11 := hp15.symm.trans hp11
      exact False.elim ((by decide : (15:Nat)≠11) hbad)
    · exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
  obtain ⟨hr12,hs8,hDf,hDr,hDimage⟩ := hports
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
    rcases hstates with h0|h1|h2|h3
    · exact Or.inl h0.1
    · exact Or.inl h1.1
    · exact Or.inr (Or.inl h2.1)
    · exact Or.inr (Or.inr h3.1)
  have hstate :
      (phase12Prefix (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=5 ∨
      (phase12Prefix (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=7 ∨
      (phase12Prefix (0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)).tail.tail.headD 0=8 := by
    simpa only [h13,W] using hthird
  have hlateRows := ThirteenTwelveLateHeadCorrelations.aligned_one_residual_eight_late_rows
    D A T z hz hD hDne hset hA hAne hT hTne hW hDr hTr hDimage hTi8 hstate
  have hcorrelation : ThirteenTwelveLateHeadCorrelations.NineLateRows
      (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
      (T.headD 0) (exitCarry T.tail.reverse 1)
      ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
      ((Q 13).tail.tail.headD 0) := by
    simpa only [h13,W] using hlateRows
  have hBsecond := ThirteenTwelveLateHeadCorrelations.nine_rows_original_B_second
    (D.headD 0) (exitCarry D.tail.reverse 1) (A.headD 0)
    (T.headD 0) (exitCarry T.tail.reverse 1)
    ((N152CarrySeparation.NeutralRunInverse.aligned T 1 1).headD 0)
    ((Q 13).tail.tail.headD 0) (exitCarry (Q 13).tail.tail.tail.reverse 0)
    ((Q 14).tail.tail.headD 0) (exitCarry (Q 14).tail.tail.reverse 0)
    (B.tail.headD 0) hcorrelation hstates
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
    p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
    hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
    hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint,hfour,hset,hFset,hlinked,hlate,hcorrelation,hBsecond⟩

#print axioms ThirteenTwelveLateHeadCorrelations.aligned_one_residual_eight_late_rows
#print axioms ThirteenTwelveLateHeadCorrelations.nine_rows_original_B_second
#print axioms returning_phase10_twelve_one_late_head_correlations
end UniformCapLeftTailDynamics
