import P196.UniformCapLeftTailDynamics.RootEightThirteenTwelveSixteenHighOpening

/-! Complete phase4/3/2 peeling in the remaining high sixteen opening.
The actual low and reverse ports and both terminal10/16 words are retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseSixThirteenTwelveSixteenSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningSixteenHighPhaseFour
open PhaseFourFiveComplete PhaseTwoThreeComplete

macro "ffba_sixteen_high_phase4_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel
    `UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase4_cons_stable))

macro "ffba_sixteen_high_phase2_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel
    `UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase2_cons_stable))

macro "ffba_sixteen_high_aligned_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelveFront
    `UniformCapLeftTailDynamics.OpeningThirteenTwelve.aligned_head_with_ports))

abbrev NineHeadTailPeel (C2 D2 E2 N : List Nat) (k : Nat) : Prop :=
  ∃ C3 D3 e E3, bounded C3 ∧ C3≠[] ∧ bounded D3 ∧ D3≠[] ∧
    bounded E3 ∧ E3≠[] ∧ C2=10::C3 ∧ D2=5::D3 ∧ E2=e::E3 ∧
    (e=3 ∨ e=12) ∧ phase4Residual C3 10=N++[10] ∧
    C3=N152CarrySeparation.NeutralRunInverse.aligned D3 0 1 ∧
    phase2Residual E3 e=D3++[16] ∧
    exitCarry D3.reverse 1=0 ∧ exitCarry D3 0=1 ∧
    exitCarry C2 1=exitCarry C3 1 ∧ exitCarry C2.reverse 1=1 ∧
    (e+k/10)/10=e/10 ∧
    exitCarry E2 (k/10)=exitCarry E3 (e/10) ∧
    exitCarry E2.reverse 0=(e+exitCarry E3.reverse 0)/10

abbrev HighPhaseFourPeel
    (C1 D1 E1 J N : List Nat) (w s : Nat) : Prop :=
  J=9::N ∧ w=5 ∧ (s=6 ∨ s=15) ∧
    ∃ C2 D2 k E2, bounded C2 ∧ C2≠[] ∧ bounded D2 ∧ D2≠[] ∧
      bounded E2 ∧ E2≠[] ∧ C1=17::C2 ∧ D1=8::D2 ∧ E1=k::E2 ∧
      (k=2 ∨ k=11) ∧ phase4Residual C2 17=(9::N)++[10] ∧
      C2=N152CarrySeparation.NeutralRunInverse.aligned D2 0 1 ∧
      phase2Residual E2 k=D2++[16] ∧
      exitCarry D2.reverse 1=0 ∧ exitCarry D2 0=1 ∧
      NineHeadTailPeel C2 D2 E2 N k

private theorem phase4_nine_one_ten
    (c r : Nat) (hc : c≤18) (hr : r≤1)
    (hcell : (c+17/10)%10+(17+(c+r)/10)%10=9) :
    c=1 ∨ c=10 := by
  have hq : (c+r)/10≤1 := by omega
  have hpad : (17+(c+r)/10)%10=7+(c+r)/10 := by omega
  simp only [Nat.reduceDiv,hpad] at hcell
  exact ffba_opening_phase4_preimage c r 1 hc hr (by decide)
    (Or.inr (by omega))

private theorem phase2_two_eleven_head_positive
    (E : List Nat) (k : Nat) (hE : bounded E) (hk : k=2 ∨ k=11) :
    1≤(phase2Residual E k).headD 0 := by
  cases E with
  | nil =>
    rcases hk with rfl|rfl <;> simp [phase2Residual,digits,exitCarry]
  | cons e T =>
    have hc : exitCarry (e::T).reverse 0≤1 :=
      exit_bound (e::T).reverse 0 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
    have hpad : 1≤(k+exitCarry (e::T).reverse 0)%10 := by
      rcases hk with rfl|rfl <;> omega
    change 1≤(e+k/10)%10+(k+exitCarry (e::T).reverse 0)%10
    omega

private theorem phase2_five_three_twelve
    (e r k : Nat) (he : e≤18) (hr : r≤1) (hk : k=2 ∨ k=11)
    (hcell : (e+k/10)%10+(k+(e+r)/10)%10=5) :
    e=3 ∨ e=12 := by
  have hq : (e+r)/10≤1 := by omega
  rcases hk with rfl|rfl
  · have hpad : (2+(e+r)/10)%10=2+(e+r)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hpad] at hcell
    exact ffba_opening_phase4_preimage e r 3 he hr (by decide)
      (Or.inl (by omega))
  · have hpad : (11+(e+r)/10)%10=1+(e+r)/10 := by omega
    simp only [Nat.reduceDiv,hpad] at hcell
    exact ffba_opening_phase4_preimage e r 3 he hr (by decide)
      (Or.inr (by omega))

/-- The high t7 target head9 forces the actual Q4/Q3 cells10/5.
The next phase2 source cell is3 or12, with both entire residuals retained. -/
theorem phase4_nine_complete_peel
    (C2 D2 E2 N : List Nat) (k : Nat)
    (hC2 : bounded C2) (hD2 : bounded D2) (hE2 : bounded E2)
    (hk : k=2 ∨ k=11)
    (hDf : exitCarry D2 0=1) (hDr : exitCarry D2.reverse 1=0)
    (h4 : phase4Residual C2 17=(9::N)++[10])
    (h3 : C2=N152CarrySeparation.NeutralRunInverse.aligned D2 0 1)
    (h2 : phase2Residual E2 k=D2++[16]) :
    NineHeadTailPeel C2 D2 E2 N k := by
  cases C2 with
  | nil =>
    simp [phase4Residual,digits,exitCarry] at h4
  | cons c C3 =>
    have hc18 : c≤18 := hC2 c List.mem_cons_self
    have hC3 : bounded C3 := by
      intro x hx
      exact hC2 x (List.mem_cons_of_mem c hx)
    have hr : exitCarry C3.reverse 1≤1 :=
      exit_bound C3.reverse 1 (by decide)
        (fun x hx => hC3 x (List.mem_reverse.mp hx))
    have hcell :
        (c+17/10)%10+(17+(c+exitCarry C3.reverse 1)/10)%10=9 := by
      have he := congrArg (fun W : List Nat => W.headD 0) h4
      simpa only [phase4Residual,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,List.reverse_cons,exit_append,exitCarry] using he
    have hc : c=1 ∨ c=10 := phase4_nine_one_ten c
      (exitCarry C3.reverse 1) hc18 hr hcell
    have hlow : (c+17/10)/10=c/10 := by
      rcases hc with rfl|rfl <;> decide
    have hraw := ffba_sixteen_high_phase4_cons C3 c 17 hlow
    have hrest : phase4Residual C3 c=N++[10] := by
      have he := congrArg List.tail h4
      simpa only [hraw,List.cons_append,List.tail_cons] using he
    have hmap : N152CarrySeparation.NeutralRunInverse.aligned D2 0 1=c::C3 :=
      h3.symm
    rcases hc with rfl|rfl
    · obtain ⟨D3,hD3,hDword,hD3r,hD3f,hC3map⟩ :=
        ffba_sixteen_high_aligned_head D2 C3 0 0 1 0 1 hD2 (by decide)
          hDf hDr (by decide) (by decide) (by decide) (by decide)
          (by decide) hmap
      have hb := phase2_two_eleven_head_positive E2 k hE2 hk
      have hbad : 1≤(0 : Nat) := by
        simpa only [h2,hDword,List.cons_append,List.headD_cons] using hb
      omega
    · obtain ⟨D3,hD3,hDword,hD3r,hD3f,hC3map⟩ :=
        ffba_sixteen_high_aligned_head D2 C3 0 0 10 5 0 hD2 (by decide)
          hDf hDr (by decide) (by decide) (by decide) (by decide)
          (by decide) hmap
      have hD3f0 : exitCarry D3 0=1 := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using hD3f
      have hC301 : C3=N152CarrySeparation.NeutralRunInverse.aligned D3 0 1 := by
        simpa only [Nat.reduceAdd,Nat.reduceDiv] using hC3map
      have hD3ne : D3≠[] := by
        intro he
        simp [he,exitCarry] at hD3f0
      have hC3ne : C3≠[] := by
        intro he
        have hh := congrArg (fun W : List Nat => W.getLastD 0) hrest
        rw [he] at hh
        simp [phase4Residual,digits,exitCarry,List.getLastD_concat] at hh
      have hCf : exitCarry (10::C3) 1=exitCarry C3 1 := by
        simp only [exitCarry,Nat.reduceAdd,Nat.reduceDiv]
      have hCr : exitCarry (10::C3).reverse 1=1 := by
        simp only [List.reverse_cons,exit_append,exitCarry]
        omega
      cases E2 with
      | nil =>
        have he := congrArg (fun W : List Nat => W.getLastD 0) h2
        rcases hk with rfl|rfl <;>
          simp [phase2Residual,digits,exitCarry,List.getLastD_concat] at he
      | cons e E3 =>
        have he18 : e≤18 := hE2 e List.mem_cons_self
        have hE3 : bounded E3 := by
          intro x hx
          exact hE2 x (List.mem_cons_of_mem e hx)
        have hecarry : exitCarry E3.reverse 0≤1 :=
          exit_bound E3.reverse 0 (by decide)
            (fun x hx => hE3 x (List.mem_reverse.mp hx))
        have hecell :
            (e+k/10)%10+(k+(e+exitCarry E3.reverse 0)/10)%10=5 := by
          have hh := congrArg (fun W : List Nat => W.headD 0) h2
          simpa only [hDword,phase2Residual,digits,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
            exit_append,exitCarry] using hh
        have he : e=3 ∨ e=12 := phase2_five_three_twelve e
          (exitCarry E3.reverse 0) k he18 hecarry hk hecell
        have helow : (e+k/10)/10=e/10 := by
          rcases hk with rfl|rfl <;> rcases he with rfl|rfl <;> decide
        have hraw2 := ffba_sixteen_high_phase2_cons E3 e k helow
        have h2rest : phase2Residual E3 e=D3++[16] := by
          have hh := congrArg List.tail h2
          simpa only [hraw2,hDword,List.cons_append,List.tail_cons] using hh
        have hE3ne : E3≠[] := by
          intro hn
          have hh := congrArg (fun W : List Nat => W.getLastD 0) h2rest
          rw [hn] at hh
          rcases he with rfl|rfl <;>
            simp [phase2Residual,digits,exitCarry,List.getLastD_concat] at hh
        have hEf : exitCarry (e::E3) (k/10)=exitCarry E3 (e/10) := by
          simp only [exitCarry,helow]
        have hEr : exitCarry (e::E3).reverse 0=
            (e+exitCarry E3.reverse 0)/10 := by
          simp only [List.reverse_cons,exit_append,exitCarry]
        exact ⟨C3,D3,e,E3,hC3,hC3ne,hD3,hD3ne,hE3,hE3ne,
          rfl,hDword,rfl,he,hrest,hC301,h2rest,hD3r,hD3f0,hCf,hCr,
          helow,hEf,hEr⟩

end OpeningSixteenHighPhaseFour

/-- Retain every same-Q opening field and the exact high-arm phase4/3/2 tails. -/
theorem returning_phase10_twelve_one_sixteen_high_phase4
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
            OpeningSixteenHighPhaseFour.HighPhaseFourPeel C1 D1 E1 J N w s) := by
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
    hsixteen_next,hhigh⟩ :=
    returning_phase10_twelve_one_sixteen_high_opening
      Q h F7 hrow7 R z hz hrow10 V B12 htrace
  have hhigh_peel :
      (F7.headD 0=16 → ∃ L N, bounded L ∧ L≠[] ∧ bounded N ∧ N≠[] ∧
        K=9::L ∧ J=9::N ∧ exitCarry L.reverse 0=1 ∧
        PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4] ∧
        exitCarry F7.tail.reverse 0=0 ∧ F7.tail≠[] ∧
        L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 ∧
        exitCarry N 1=1 ∧ exitCarry N.reverse 1=0 ∧
        ThirteenTwelveSixteenEarlyNext.NineSourceRows
          1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
          (L.headD 0) (F7.tail.headD 0) ∧
        OpeningSixteenHighPhaseFour.HighPhaseFourPeel C1 D1 E1 J N w s) := by
    intro h16
    obtain ⟨hn6,L,j,N,hL,hLne,hN,hNne,hKword,hJword,hLr,hLmap,
      hFtailr,hFtailne,hLimage,hNf,hJr,htwoRows,hrows⟩ := hsixteen_next h16
    have hstate : t=7 ∧ m=15 ∧ p=13 := hhigh h16
    have hj : j=9 ∧ exitCarry N.reverse 1=0 := by
      rcases htwoRows with
        ⟨ha7,hb3,hm6,ht3,hp3,hj4,hc1⟩|⟨ha7,hb3,hm15,ht7,hp13,hj9,hc0⟩
      · omega
      · exact ⟨hj9,hc0⟩
    have hJ9 : J=9::N := by
      simpa only [hj.1] using hJword
    have hL11 : L=N152CarrySeparation.NeutralRunInverse.aligned N 1 1 := by
      simpa only [hj.1,hstate.1,hstate.2.2,Nat.reduceDiv,Nat.reduceAdd] using hLimage
    have hN1 : exitCarry N 1=1 := by
      simpa only [hj.1,hstate.1,hstate.2.2,Nat.reduceDiv,Nat.reduceAdd] using hNf
    have hrows1 : ThirteenTwelveSixteenEarlyNext.NineSourceRows
        1 0 (N.headD 0) (exitCarry N.tail.reverse 1)
        (L.headD 0) (F7.tail.headD 0) := by
      simpa only [hj.1,hj.2,hstate.1,hstate.2.2,Nat.reduceDiv,Nat.reduceAdd] using hrows
    obtain ⟨hw,hs,C2,D2,k,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
      hC1word,hD1word,hE1word,hk,h4C2,hC2map,h2E2,hD2r,hD2f,hJ7,hJ9upper⟩ :=
      hseven hstate.1
    have h4N : PhaseFourFiveComplete.phase4Residual C2 17=(9::N)++[10] := by
      simpa only [hJ9] using h4C2
    have htail := OpeningSixteenHighPhaseFour.phase4_nine_complete_peel
      C2 D2 E2 N k hC2 hD2 hE2 hk hD2f hD2r h4N hC2map h2E2
    have hwhole : OpeningSixteenHighPhaseFour.HighPhaseFourPeel C1 D1 E1 J N w s :=
      ⟨hJ9,hw,hs,C2,D2,k,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
        hC1word,hD1word,hE1word,hk,h4N,hC2map,h2E2,hD2r,hD2f,htail⟩
    exact ⟨L,N,hL,hLne,hN,hNne,hKword,hJ9,hLr,hLmap,hFtailr,hFtailne,
      hL11,hN1,hj.2,hrows1,hwhole⟩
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
    hsixteen_next,hhigh,hhigh_peel⟩

#print axioms OpeningSixteenHighPhaseFour.phase4_nine_complete_peel
#print axioms returning_phase10_twelve_one_sixteen_high_phase4
end UniformCapLeftTailDynamics
