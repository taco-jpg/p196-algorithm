import P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenHighPhaseFour
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenFourteenReverse
import P196.UniformCapLeftTailDynamics.ShiftedNinePrefix

/-! A shifted-nine carry transport removes one actual high-opening row.
All phase4/2 residuals keep their complete terminal10/16 words. The
neutral source9 is scanned at its genuine forward inlet1. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixThirteenTwelveSixteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningSixteenHighPhaseFourRows
open PhaseFourFiveComplete PhaseTwoThreeComplete

macro "ffba_high_phase2_reverse_zip_add" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseSevenFourteenReverse
    `UniformCapLeftTailDynamics.PhaseSevenFourteenReverse.reverse_zip_add))

abbrev SevenHighRows (n c d r : Nat) : Prop :=
  (n=5 ∧ c=13 ∧ d=6 ∧ r=1) ∨
  (n=6 ∧ c=5 ∧ d=2 ∧ r=1) ∨
  (n=6 ∧ c=14 ∧ d=7 ∧ r=0) ∨
  (n=7 ∧ c=6 ∧ d=3 ∧ r=0) ∨
  (n=7 ∧ c=15 ∧ d=7 ∧ r=1) ∨
  (n=8 ∧ c=7 ∧ d=3 ∧ r=1) ∨
  (n=8 ∧ c=16 ∧ d=8 ∧ r=0)

abbrev NineHeadTailPeelRows (C2 D2 E2 N : List Nat) (k : Nat) : Prop :=
  ∃ C3 D3 e E3, bounded C3 ∧ C3≠[] ∧ bounded D3 ∧ D3≠[] ∧
    bounded E3 ∧ E3≠[] ∧ C2=10::C3 ∧ D2=5::D3 ∧ E2=e::E3 ∧
    (e=3 ∨ e=12) ∧ phase4Residual C3 10=N++[10] ∧
    C3=N152CarrySeparation.NeutralRunInverse.aligned D3 0 1 ∧
    phase2Residual E3 e=D3++[16] ∧
    exitCarry D3.reverse 1=0 ∧ exitCarry D3 0=1 ∧
    exitCarry C2 1=exitCarry C3 1 ∧ exitCarry C2.reverse 1=1 ∧
    (e+k/10)/10=e/10 ∧
    exitCarry E2 (k/10)=exitCarry E3 (e/10) ∧
    exitCarry E2.reverse 0=(e+exitCarry E3.reverse 0)/10 ∧
    SevenHighRows (N.headD 0) (C3.headD 0) (D3.headD 0)
      (exitCarry D3.tail.reverse 1)

abbrev HighPhaseFourSevenRows
    (C1 D1 E1 J N : List Nat) (w s : Nat) : Prop :=
  J=9::N ∧ w=5 ∧ (s=6 ∨ s=15) ∧
    ∃ C2 D2 k E2, bounded C2 ∧ C2≠[] ∧ bounded D2 ∧ D2≠[] ∧
      bounded E2 ∧ E2≠[] ∧ C1=17::C2 ∧ D1=8::D2 ∧ E1=k::E2 ∧
      (k=2 ∨ k=11) ∧ phase4Residual C2 17=(9::N)++[10] ∧
      C2=N152CarrySeparation.NeutralRunInverse.aligned D2 0 1 ∧
      phase2Residual E2 k=D2++[16] ∧
      exitCarry D2.reverse 1=0 ∧ exitCarry D2 0=1 ∧
      NineHeadTailPeelRows C2 D2 E2 N k

/-- A complete phase2 residual with pad3 or12 and first output2 forces
reverse outlet1 on the same target tail. The proof reuses the accepted
shifted-nine theorem after reversing the full terminal16 equation. -/
theorem phase2_three_twelve_head_two_reverse_one
    (E D : List Nat) (e : Nat) (hE : bounded E) (hD : bounded D)
    (he : e=3 ∨ e=12)
    (hmap : phase2Residual E e=(2::D)++[16]) :
    exitCarry D.reverse 1=1 := by
  cases E with
  | nil =>
    have hh := congrArg (fun W : List Nat => W.getLastD 0) hmap
    rcases he with rfl|rfl <;>
      simp [phase2Residual,digits,exitCarry,List.getLastD_concat] at hh
  | cons a T =>
    have ha : a≤18 := hE a List.mem_cons_self
    have hT : bounded T := by
      intro x hx
      exact hE x (List.mem_cons_of_mem a hx)
    let r := exitCarry T.reverse 0
    have hr : r≤1 := exit_bound T.reverse 0 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hq : (a+r)/10≤1 := by omega
    have hcell : (a+e/10)%10+(e+(a+r)/10)%10=2 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [phase2Residual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,r] using hh
    rcases he with rfl|rfl
    · have hpad : (3+(a+r)/10)%10=3+(a+r)/10 :=
        Nat.mod_eq_of_lt (by omega)
      simp only [Nat.reduceDiv,Nat.add_zero,hpad] at hcell
      omega
    · have hpad : (12+(a+r)/10)%10=2+(a+r)/10 := by omega
      simp only [Nat.reduceDiv,hpad] at hcell
      have hmod : (a+1)%10=0 := by omega
      have hqzero : (a+r)/10=0 := by omega
      have hdiv : (a+1)/10≤1 := by omega
      have hdecomp := Nat.mod_add_div (a+1) 10
      have ha9 : a=9 := by omega
      subst a
      have hrzero : r=0 := by omega
      have hTr : exitCarry T.reverse 0=0 := hrzero
      let p := 8+exitCarry T 1
      let W := List.zipWith (·+·) (digits T 1++[p])
        (9::(digits T.reverse 0).reverse)
      have hrev : exitCarry (9::T).reverse 0=0 := by
        simp only [List.reverse_cons,exit_append,exitCarry,hTr,
          Nat.reduceAdd,Nat.reduceDiv]
      have hhigh : (digits (9::T).reverse 0).reverse=
          9::(digits T.reverse 0).reverse := by
        simp only [List.reverse_cons,digits_append,digits,hTr,
          Nat.reduceAdd,Nat.reduceMod,List.reverse_append,
          List.reverse_nil,List.nil_append,List.singleton_append]
      have hraw : phase2Residual (9::T) 12=2::W := by
        simp only [phase2Residual,Nat.reduceDiv,hrev,hhigh,digits,exitCarry,
          List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,
          Nat.reduceMod,W,p]
      have htail : W=D++[16] := by
        have hh := congrArg List.tail hmap
        simpa only [hraw,List.cons_append,List.tail_cons] using hh
      have hW : bounded W := by
        intro x hx
        rw [htail] at hx
        rcases List.mem_append.mp hx with hleft|hright
        · exact hD x hleft
        · have hx16 : x=16 := by simpa only [List.mem_singleton] using hright
          omega
      have hlen : (digits T 1++[p]).length=
          (9::(digits T.reverse 0).reverse).length := by
        simp [digits_length]
      have hreverse := ffba_high_phase2_reverse_zip_add
        (digits T 1++[p]) (9::(digits T.reverse 0).reverse) hlen
      have hid : W.reverse=ShiftedNinePrefix.word T.reverse p := by
        change (List.zipWith (·+·) (digits T 1++[p])
          (9::(digits T.reverse 0).reverse)).reverse=_
        rw [hreverse]
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
          List.nil_append,List.singleton_append,List.reverse_reverse]
        simpa only [ShiftedNinePrefix.word,List.reverse_reverse] using
          (List.zipWith_comm_of_comm Nat.add_comm
            (l := p::(digits T 1).reverse) (l' := digits T.reverse 0++[9]))
      have hTrev : bounded T.reverse := by
        intro x hx
        exact hT x (List.mem_reverse.mp hx)
      have hword : bounded (ShiftedNinePrefix.word T.reverse p) := by
        intro x hx
        rw [←hid] at hx
        exact hW x (List.mem_reverse.mp hx)
      have hout := ShiftedNinePrefix.source_zero_target_one
        T.reverse p hTrev hTr hword
      rw [←hid,htail,List.reverse_append,exit_append] at hout
      change exitCarry D.reverse 1=1 at hout
      exact hout

private theorem scalar_seven_rows
    (n c d r s : Nat) (hc : c≤18) (hr : r≤1) (hs : s≤1)
    (hzero : (d+r)/10=0) (himage : c=d%10+(d+r)%10)
    (hcell : (c+1)%10+(10+(c+s)/10)%10=n)
    (hn : n=5 ∨ n=6 ∨ n=7 ∨ n=8)
    (htwo : d=2 → r=1) :
    SevenHighRows n c d r := by
  have hdrlt : d+r<10 := by omega
  have hdlt : d<10 := by omega
  have hlinear : c=d+d+r := by
    simpa only [Nat.mod_eq_of_lt hdlt,Nat.mod_eq_of_lt hdrlt,Nat.add_assoc]
      using himage
  have hq : (c+s)/10≤1 := by omega
  have hpad : (10+(c+s)/10)%10=(c+s)/10 := by omega
  rw [hpad] at hcell
  rcases hn with rfl|rfl|rfl|rfl
  · have hp := ffba_opening_phase4_preimage c s 4 hc hs (by decide)
      (Or.inr (by omega))
    rcases hp with hc4|hc13
    · have hd2 : d=2 := by omega
      have hr0 : r=0 := by omega
      have hr1 := htwo hd2
      omega
    · exact Or.inl ⟨rfl,hc13,by omega,by omega⟩
  · have hp := ffba_opening_phase4_preimage c s 5 hc hs (by decide)
      (Or.inr (by omega))
    rcases hp with hc5|hc14
    · exact Or.inr (Or.inl ⟨rfl,hc5,by omega,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,hc14,by omega,by omega⟩))
  · have hp := ffba_opening_phase4_preimage c s 6 hc hs (by decide)
      (Or.inr (by omega))
    rcases hp with hc6|hc15
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,hc6,by omega,by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl,hc15,by omega,by omega⟩))))
  · have hp := ffba_opening_phase4_preimage c s 7 hc hs (by decide)
      (Or.inr (by omega))
    rcases hp with hc7|hc16
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨rfl,hc7,by omega,by omega⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨rfl,hc16,by omega,by omega⟩)))))

private theorem complete_word_seven_rows
    (C D E N : List Nat) (e : Nat)
    (hC : bounded C) (hCne : C≠[]) (hD : bounded D) (hDne : D≠[])
    (hE : bounded E) (he : e=3 ∨ e=12)
    (h4 : phase4Residual C 10=N++[10])
    (h3 : C=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
    (h2 : phase2Residual E e=D++[16]) (hDr : exitCarry D.reverse 1=0)
    (hn : N.headD 0=5 ∨ N.headD 0=6 ∨ N.headD 0=7 ∨ N.headD 0=8) :
    SevenHighRows (N.headD 0) (C.headD 0) (D.headD 0)
      (exitCarry D.tail.reverse 1) := by
  cases N with
  | nil => simp at hn
  | cons n M =>
    cases C with
    | nil => exact False.elim (hCne rfl)
    | cons c C4 =>
      cases D with
      | nil => exact False.elim (hDne rfl)
      | cons d D4 =>
        have hc : c≤18 := hC c List.mem_cons_self
        have hC4 : bounded C4 := by
          intro x hx
          exact hC x (List.mem_cons_of_mem c hx)
        have hD4 : bounded D4 := by
          intro x hx
          exact hD x (List.mem_cons_of_mem d hx)
        let r := exitCarry D4.reverse 1
        let s := exitCarry C4.reverse 1
        have hr : r≤1 := exit_bound D4.reverse 1 (by decide)
          (fun x hx => hD4 x (List.mem_reverse.mp hx))
        have hs : s≤1 := exit_bound C4.reverse 1 (by decide)
          (fun x hx => hC4 x (List.mem_reverse.mp hx))
        have hzero : (d+r)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,r] using hDr
        have himage : c=d%10+(d+r)%10 := by
          have hh := congrArg (fun W : List Nat => W.headD 0) h3
          simpa only [aligned_cons,List.headD_cons,Nat.add_zero,r] using hh
        have hcell : (c+1)%10+(10+(c+s)/10)%10=n := by
          have hh := congrArg (fun W : List Nat => W.headD 0) h4
          simpa only [phase4Residual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
            exit_append,exitCarry,Nat.reduceDiv,s] using hh
        have htwo : d=2 → r=1 := by
          intro hd
          subst d
          exact phase2_three_twelve_head_two_reverse_one E D4 e hE hD4 he h2
        have hn' : n=5 ∨ n=6 ∨ n=7 ∨ n=8 := by
          simpa only [List.headD_cons] using hn
        have hout := scalar_seven_rows n c d r s hc hr hs
          hzero himage hcell hn' htwo
        simpa only [List.headD_cons,List.tail_cons,r] using hout

/-- The same C3/D3/E3 witnesses retain every original residual and port.
The inadmissible (5,4,2,0) row is removed by the complete phase2 word. -/
theorem high_phase4_seven_rows
    (C1 D1 E1 J N : List Nat) (w s : Nat)
    (hn : N.headD 0=5 ∨ N.headD 0=6 ∨ N.headD 0=7 ∨ N.headD 0=8)
    (hpeel : OpeningSixteenHighPhaseFour.HighPhaseFourPeel C1 D1 E1 J N w s) :
    HighPhaseFourSevenRows C1 D1 E1 J N w s := by
  obtain ⟨hJ,hw,hs,C2,D2,k,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
    hCword,hDword,hEword,hk,h4,h3,h2,hDr,hDf,htail⟩ := hpeel
  obtain ⟨C3,D3,e,E3,hC3,hC3ne,hD3,hD3ne,hE3,hE3ne,
    hC2word,hD2word,hE2word,he,h4tail,h3tail,h2tail,hD3r,hD3f,
    hCf,hCr,helow,hEf,hEr⟩ := htail
  have hrows := complete_word_seven_rows C3 D3 E3 N e
    hC3 hC3ne hD3 hD3ne hE3 he h4tail h3tail h2tail hD3r hn
  exact ⟨hJ,hw,hs,C2,D2,k,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
    hCword,hDword,hEword,hk,h4,h3,h2,hDr,hDf,
    C3,D3,e,E3,hC3,hC3ne,hD3,hD3ne,hE3,hE3ne,
    hC2word,hD2word,hE2word,he,h4tail,h3tail,h2tail,hD3r,hD3f,
    hCf,hCr,helow,hEf,hEr,hrows⟩

end OpeningSixteenHighPhaseFourRows

/-- Retain the full original high-opening result and refine its same complete words. -/
theorem returning_phase10_twelve_one_sixteen_high_phase4_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B12 : List Nat) (htrace : PhaseTenTwelveOneTwoFourTrace Q V B12) :
    ∃ U a A b B v C u D x E q G y F, bounded U ∧ U≠[] ∧ Q 7=8::U ∧
      exitCarry U.reverse 0=1 ∧ exitCarry U 0=0 ∧
      Q 8=N152CarrySeparation.NeutralRunInverse.aligned U 0 0++[8] ∧
      exitCarry (Q 8) 1=0 ∧
      bounded A ∧ A≠[] ∧ Q 6=a::A ∧ (a=7 ∨ a=16) ∧
      PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
      PhaseSixSevenComplete.phase6Residual A a=U++[4] ∧
      exitCarry (Q 6) 0=exitCarry A (a/10) ∧
      exitCarry (Q 6).reverse 0=(a+exitCarry A.reverse 0)/10 ∧
      Q 6=N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1 ∧
      exitCarry (Q 5) 1=1 ∧ exitCarry (Q 5).reverse 1=0 ∧
      bounded B ∧ B≠[] ∧ Q 5=b::B ∧
      ((a=7 ∧ b=3 ∧ exitCarry B.reverse 1=0) ∨
       (a=16 ∧ b=7 ∧ exitCarry B.reverse 1=1)) ∧
      exitCarry B 0=1 ∧
      A=N152CarrySeparation.NeutralRunInverse.aligned B 0 1 ∧
      bounded C ∧ C≠[] ∧ Q 4=v::C ∧
      ((b=3 ∧ (v=2 ∨ v=11)) ∨ (b=7 ∧ (v=6 ∨ v=15))) ∧
      PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
      PhaseFourFiveComplete.phase4Residual C v=B++[10] ∧
      exitCarry (Q 4) 0=exitCarry C (v/10) ∧
      exitCarry (Q 4).reverse 1=(v+exitCarry C.reverse 1)/10 ∧
      Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
      exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
      bounded D ∧ D≠[] ∧ Q 3=u::D ∧
      ((v=2 ∧ u=10 ∧ exitCarry D.reverse 1=1) ∨
       (v=11 ∧ u=15 ∧ exitCarry D.reverse 1=0) ∨
       (v=6 ∧ u=12 ∧ exitCarry D.reverse 1=1) ∨
       (v=15 ∧ u=17 ∧ exitCarry D.reverse 1=0)) ∧
      exitCarry D 1=1 ∧
      C=N152CarrySeparation.NeutralRunInverse.aligned D 1 1 ∧
      bounded E ∧ E≠[] ∧ Q 2=x::E ∧
      ((u=10 ∧ v=2 ∧ b=3 ∧ a=7 ∧ (x=6 ∨ x=15)) ∨
       (u=12 ∧ v=6 ∧ b=7 ∧ a=16 ∧ (x=8 ∨ x=17))) ∧
      exitCarry D.reverse 1=1 ∧
      PhaseTwoThreeComplete.phase2Prefix (Q 2)=Q 3++[16] ∧
      PhaseTwoThreeComplete.phase2Residual E x=D++[16] ∧
      exitCarry (Q 2) 0=exitCarry E (x/10) ∧
      exitCarry (Q 2).reverse 0=(x+exitCarry E.reverse 0)/10 ∧
      bounded G ∧ G≠[] ∧ Q 0=q::G ∧ (q=8 ∨ q=17 ∨ q=18) ∧
      bounded F ∧ F≠[] ∧ Q 1=y::F ∧
      (((q=8 ∨ q=17) ∧ y=12 ∧ x=6 ∧ u=10 ∧ v=2 ∧ b=3 ∧ a=7) ∨
       (q=18 ∧ y=13 ∧ x=8 ∧ u=12 ∧ v=6 ∧ b=7 ∧ a=16)) ∧
      PhaseZeroOneTwoComplete.phase0Prefix (Q 0)=Q 1++[4] ∧
      PhaseZeroOneTwoComplete.phase0Residual G q=F++[4] ∧
      Q 2=N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0 ∧
      exitCarry (Q 1) 1=0 ∧ exitCarry (Q 1).reverse 0=1 ∧
      exitCarry F.reverse 0=1 ∧ exitCarry F 1=0 ∧
      E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0 ∧
      exitCarry (Q 0) 1=exitCarry G ((q+1)/10) ∧
      exitCarry (Q 0).reverse 0=(q+exitCarry G.reverse 0)/10 ∧
      exitCarry (Q 2).reverse 0=0 ∧ exitCarry (Q 2) 0=exitCarry E 0 ∧
      U=13::12::F7 ∧ bounded F7 ∧
      ∃ m G0 t H n K p J,
        bounded G0 ∧ bounded H ∧ bounded K ∧ bounded J ∧
        K≠[] ∧ J≠[] ∧ F7≠[] ∧
        A=m::G0 ∧ B=t::H ∧ G0=n::K ∧ H=p::J ∧
        (m=6 ∨ m=15) ∧ (n=6 ∨ n=15) ∧
        PhaseFiveSevenNonneutralFront.EightFronts
          a b 6 m t (exitCarry H.reverse 1) ∧
        OpeningThirteenTwelve.SixFronts a b m n t p (exitCarry J.reverse 1) ∧
        exitCarry H (t/10)=1 ∧ exitCarry J ((p+t/10)/10)=1 ∧
        G0=N152CarrySeparation.NeutralRunInverse.aligned H (t/10) 1 ∧
        K=N152CarrySeparation.NeutralRunInverse.aligned J ((p+t/10)/10) 1 ∧
        PhaseSixSevenComplete.phase6Residual G0 m=(12::F7)++[4] ∧
        PhaseSixSevenComplete.phase6Residual K n=F7++[4] ∧
        (n+m/10)/10=n/10 ∧
        exitCarry G0.reverse 0=(n+exitCarry K.reverse 0)/10 ∧
        Q 6=a::m::n::K ∧ Q 5=b::t::p::J ∧
        exitCarry F7 1=0 ∧ F7.headD 0≤16 ∧ (n=15 → F7.headD 0≤15) ∧
        OpeningThirteenTwelvePhaseFour.FourOpeningRows
          a b m n t p (exitCarry J.reverse 1) ∧
        ∃ w C1 r D1 s E1,
          bounded C1 ∧ C1≠[] ∧ bounded D1 ∧ D1≠[] ∧
          bounded E1 ∧ E1≠[] ∧
          C=w::C1 ∧ D=r::D1 ∧ E=s::E1 ∧
          OpeningThirteenTwelvePhaseFour.PhaseFourCellRows v t w ∧
          OpeningThirteenTwelvePhaseFour.PhaseThreeCellRows
            v t w r (exitCarry D1.reverse 1) ∧
          OpeningThirteenTwelvePhaseFour.PhaseTwoCellRows
            x r s (exitCarry E1.reverse 0) ∧
          PhaseFourFiveComplete.phase4Residual C1 w=(p::J)++[10] ∧
          C1=N152CarrySeparation.NeutralRunInverse.aligned D1 1 1 ∧
          PhaseTwoThreeComplete.phase2Residual E1 s=D1++[16] ∧
          exitCarry D1 1=1 ∧
          exitCarry C 0=exitCarry C1 (w/10) ∧
          exitCarry C.reverse 1=(w+exitCarry C1.reverse 1)/10 ∧
          exitCarry E 0=exitCarry E1 (s/10) ∧
          exitCarry E.reverse 0=(s+exitCarry E1.reverse 0)/10 ∧
          Q 4=v::w::C1 ∧ Q 3=u::r::D1 ∧ Q 2=x::s::E1 ∧
          (F7.headD 0=16 →
            n=6 ∧ ∃ L j N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
              K=9::L ∧ J=j::N ∧ exitCarry L.reverse 0=1 ∧
              PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
              exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
              L=N152CarrySeparation.NeutralRunInverse.aligned
                N ((j+(p+t/10)/10)/10) 1 ∧
              exitCarry N ((j+(p+t/10)/10)/10)=1 ∧
              exitCarry J.reverse 1=0 ∧
              ThreeOpeningSources a b m t p j (exitCarry N.reverse 1)) ∧
          (t=7 → OpeningThirteenTwelvePhaseFourPeel.SevenThirteenPeel C1 D1 E1 J w s) ∧
          (F7.headD 0=16 →
            n=6 ∧ ∃ L j N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
              K=9::L ∧ J=j::N ∧ exitCarry L.reverse 0=1 ∧
              PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
              exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
              L=N152CarrySeparation.NeutralRunInverse.aligned
                N ((j+(p+t/10)/10)/10) 1 ∧
              exitCarry N ((j+(p+t/10)/10)/10)=1 ∧
              exitCarry J.reverse 1=0 ∧
              PhaseSixThirteenTwelveSixteenPeel.TwoOpeningSources a b m t p j (exitCarry N.reverse 1)) ∧
          (F7.headD 0=16 →
            n=6 ∧ ∃ L j N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
              K=9::L ∧ J=j::N ∧ exitCarry L.reverse 0=1 ∧
              PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
              exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
              L=N152CarrySeparation.NeutralRunInverse.aligned
                N ((j+(p+t/10)/10)/10) 1 ∧
              exitCarry N ((j+(p+t/10)/10)/10)=1 ∧
              exitCarry J.reverse 1=0 ∧
              PhaseSixThirteenTwelveSixteenPeel.TwoOpeningSources a b m t p j (exitCarry N.reverse 1) ∧
              ThirteenTwelveSixteenEarlyNext.NineSourceRows
                ((j+(p+t/10)/10)/10) (exitCarry N.reverse 1)
                (N.headD 0) (exitCarry N.tail.reverse 1)
                (L.headD 0) (F7.tail.headD 0)) ∧
          (F7.headD 0=16 → t=7 ∧ m=15 ∧ p=13) ∧
          (F7.headD 0=16 → ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
            K=9::L ∧ J=9::N ∧ exitCarry L.reverse 0=1 ∧
            PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
            exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
            L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 ∧
            exitCarry N 1=1 ∧ exitCarry N.reverse 1=0 ∧
            ThirteenTwelveSixteenEarlyNext.NineSourceRows
              1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
              (L.headD 0) (F7.tail.headD 0) ∧
            OpeningSixteenHighPhaseFour.HighPhaseFourPeel C1 D1 E1 J N w s) ∧
          (F7.headD 0=16 → ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
            K=9::L ∧ J=9::N ∧ exitCarry L.reverse 0=1 ∧
            PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
            exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
            L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 ∧
            exitCarry N 1=1 ∧ exitCarry N.reverse 1=0 ∧
            ThirteenTwelveSixteenEarlyNext.NineSourceRows
              1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
              (L.headD 0) (F7.tail.headD 0) ∧
            OpeningSixteenHighPhaseFourRows.HighPhaseFourSevenRows C1 D1 E1 J N w s) := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,q,
    G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,
    h6word,hfront,hmap6,hfull6,h6f,h6r,hmap5,h5f,h5r,hB,hBne,h5word,
    hfront5,hBf,hrest,hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,hmap3,
    h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,hE,hEne,h2word,hjoined,
    hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,hFne,h1word,
    hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,
    h2f0,hUword,hF7,m,G0,t,H,n,K,p,J,hG0,
    hH,hK,hJ,hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,
    hfronts,hsix,hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,
    hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,hC1,hC1ne,
    hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,hthree,htwo,h4rest,hC1map,
    h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen,hseven,hsixteen_two,
    hsixteen_next,hhigh,hhigh_peel⟩ :=
    returning_phase10_twelve_one_sixteen_high_phase4
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  have hhigh_rows : (F7.headD 0=16 → ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
            K=9::L ∧ J=9::N ∧ exitCarry L.reverse 0=1 ∧
            PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
            exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
            L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 ∧
            exitCarry N 1=1 ∧ exitCarry N.reverse 1=0 ∧
            ThirteenTwelveSixteenEarlyNext.NineSourceRows
              1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
              (L.headD 0) (F7.tail.headD 0) ∧
            OpeningSixteenHighPhaseFourRows.HighPhaseFourSevenRows C1 D1 E1 J N w s) := by
    intro h16
    obtain ⟨L,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,hFtailr,hFtailne,
      hLimage,hNf,hNr,hrows,hpeel⟩ := hhigh_peel h16
    have hn : N.headD 0=5 ∨ N.headD 0=6 ∨ N.headD 0=7 ∨ N.headD 0=8 := by
      rcases hrows with hh|hh|hh|hh|hh|hh|hh|hh|hh
      all_goals rcases hh with ⟨hi,hr,hn,hc,hb,hv⟩
      all_goals omega
    have hnew := OpeningSixteenHighPhaseFourRows.high_phase4_seven_rows
      C1 D1 E1 J N w s hn hpeel
    exact ⟨L,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,hFtailr,hFtailne,
      hLimage,hNf,hNr,hrows,hnew⟩
  exact ⟨U,a,A,b,B,v,C,u,D,x,E,q,
    G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,
    h6word,hfront,hmap6,hfull6,h6f,h6r,hmap5,h5f,h5r,hB,hBne,h5word,
    hfront5,hBf,hrest,hC,hCne,h4word,hfront4,hmap4,hfull4,h4f,h4r,hmap3,
    h3f,h3r,hD,hDne,h3word,hfront3,hDf,hrest3,hE,hEne,h2word,hjoined,
    hDr,hmap2,hfull2,h2f,h2r,hG,hGne,h0word,hq,hF,hFne,h1word,
    hjoined0,hmap0,hfull0,hmap1,h1f,h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,
    h2f0,hUword,hF7,m,G0,t,H,n,K,p,J,hG0,
    hH,hK,hJ,hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,
    hfronts,hsix,hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,
    hF7f,hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,hC1,hC1ne,
    hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,hthree,htwo,h4rest,hC1map,
    h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hsixteen,hseven,hsixteen_two,
    hsixteen_next,hhigh,hhigh_peel,hhigh_rows⟩

#print axioms OpeningSixteenHighPhaseFourRows.phase2_three_twelve_head_two_reverse_one
#print axioms OpeningSixteenHighPhaseFourRows.high_phase4_seven_rows
#print axioms returning_phase10_twelve_one_sixteen_high_phase4_rows
end UniformCapLeftTailDynamics
