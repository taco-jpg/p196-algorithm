import P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel

/-! A conditional complete-word refinement of the t7,p13,F7-head14 row.
The three residual terminals4,10,16 and the actual neutral9 low inlet1
remain explicit. This source asserts a necessary prefix, not exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace OpeningThirteenTwelveFourteenPeel
open PhaseSixSevenComplete PhaseFourFiveComplete PhaseTwoThreeComplete
open OpeningThirteenTwelvePhaseFourPeel

macro "ffba_fourteen_phase4_tail_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel
    `UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase4_tail_cons))

macro "ffba_fourteen_phase2_cons_stable" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel
    `UniformCapLeftTailDynamics.OpeningThirteenTwelvePhaseFourPeel.phase2_cons_stable))

private theorem phase6_fourteen_source_head
    (K F : List Nat) (n : Nat) (hK : bounded K) (hn : n=6 ∨ n=15)
    (hmap : phase6Residual K n=F++[4]) (hhead : F.headD 0=14) :
    ∃ k L, bounded L ∧ K=k::L ∧ (k=8 ∨ k=17) := by
  cases F with
  | nil => simp at hhead
  | cons f H =>
    have hf : f=14 := by simpa only [List.headD_cons] using hhead
    subst f
    cases K with
    | nil =>
      have hh := congrArg (fun W : List Nat => W.headD 0) hmap
      rcases hn with rfl|rfl <;>
        simp [phase6Residual,digits,exitCarry] at hh
    | cons k L =>
      have hk : k≤18 := hK k List.mem_cons_self
      have hL : bounded L := by
        intro x hx
        exact hK x (List.mem_cons_of_mem k hx)
      let c := exitCarry L.reverse 0
      have hc : c≤1 := exit_bound L.reverse 0 (by decide)
        (fun x hx => hL x (List.mem_reverse.mp hx))
      have hq : (k+c)/10≤1 := by omega
      have hrev : exitCarry (k::L).reverse 0=(k+c)/10 := by
        simp only [List.reverse_cons,exit_append,exitCarry,c]
      have hcell : (k+n/10)%10+(n+(k+c)/10)%10=14 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hmap
        simpa only [phase6Residual,digits,List.cons_append,List.zipWith_cons_cons,
          List.headD_cons,hrev] using hh
      have hkpair : k=8 ∨ k=17 := by
        apply ffba_opening_phase4_preimage k c 8 hk hc (by decide)
        rcases hn with rfl|rfl
        · have hp : (6+(k+c)/10)%10=6+(k+c)/10 :=
            Nat.mod_eq_of_lt (by omega)
          simp only [Nat.reduceDiv,Nat.add_zero,hp] at hcell
          exact Or.inl (by omega)
        · have hp : (15+(k+c)/10)%10=5+(k+c)/10 := by omega
          simp only [Nat.reduceDiv,hp] at hcell
          exact Or.inr (by omega)
      exact ⟨k,L,hL,rfl,hkpair⟩

private theorem phase2_two_eleven_positive
    (E : List Nat) (k : Nat) (hE : bounded E) (hk : k=2 ∨ k=11) :
    1≤(phase2Residual E k).headD 0 := by
  cases E with
  | nil =>
    rcases hk with rfl|rfl <;> simp [phase2Residual,digits,exitCarry]
  | cons e L =>
    have hc : exitCarry (e::L).reverse 0≤1 :=
      exit_bound (e::L).reverse 0 (by decide)
        (fun x hx => hE x (List.mem_reverse.mp hx))
    have hp : 1≤(k+exitCarry (e::L).reverse 0)%10 := by
      rcases hk with rfl|rfl <;> omega
    change 1≤(e+k/10)%10+(k+exitCarry (e::L).reverse 0)%10
    omega

private theorem phase2_four_next_two_eleven
    (E : List Nat) (e k : Nat) (hE : bounded E) (he : e≤18)
    (hk : k=2 ∨ k=11)
    (hcell : (e+k/10)%10+(k+(e+exitCarry E.reverse 0)/10)%10=4) :
    e=2 ∨ e=11 := by
  let c := exitCarry E.reverse 0
  have hc : c≤1 := exit_bound E.reverse 0 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hq : (e+c)/10≤1 := by omega
  change (e+k/10)%10+(k+(e+c)/10)%10=4 at hcell
  apply ffba_opening_phase4_preimage e c 2 he hc (by decide)
  rcases hk with rfl|rfl
  · have hp : (2+(e+c)/10)%10=2+(e+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp only [Nat.reduceDiv,Nat.add_zero,hp] at hcell
    exact Or.inl (by omega)
  · have hp : (11+(e+c)/10)%10=1+(e+c)/10 := by omega
    simp only [Nat.reduceDiv,hp] at hcell
    exact Or.inr (by omega)

abbrev FourteenPhaseFourTail (C D E J K F : List Nat) (k : Nat) : Prop :=
  ∃ J1 L C3 D3 e E3,
    bounded J1 ∧ J1≠[] ∧ bounded L ∧ L≠[] ∧
    bounded C3 ∧ C3≠[] ∧ bounded D3 ∧ D3≠[] ∧
    bounded E3 ∧ E3≠[] ∧
    J=8::J1 ∧ K=17::L ∧ C=9::C3 ∧ D=4::D3 ∧ E=e::E3 ∧
    (k=2 ∨ k=11) ∧ (e=2 ∨ e=11) ∧
    exitCarry J1.reverse 1=0 ∧ exitCarry J1 0=1 ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned J1 0 1 ∧
    C3=N152CarrySeparation.NeutralRunInverse.aligned D3 0 1 ∧
    exitCarry C3.reverse 1=1 ∧
    exitCarry D3.reverse 1=1 ∧ exitCarry D3 0=1 ∧
    phase4Tail C3 9 1=J1++[10] ∧
    phase2Residual E3 e=D3++[16] ∧
    phase6Residual L 17=F.tail++[4] ∧ F.tail≠[]

private theorem fourteen_aligned_tail
    (J K F : List Nat) (n : Nat) (hJ : bounded J) (hK : bounded K)
    (hJf : exitCarry J 1=1) (hJr : exitCarry J.reverse 1=0)
    (hJlow : 7≤J.headD 0) (hn : n=6 ∨ n=15)
    (hKmap : K=N152CarrySeparation.NeutralRunInverse.aligned J 1 1)
    (h6 : phase6Residual K n=F++[4]) (hF : F.headD 0=14) :
    ∃ J1 L, bounded J1 ∧ J1≠[] ∧ bounded L ∧ L≠[] ∧
      J=8::J1 ∧ K=17::L ∧ exitCarry J1.reverse 1=0 ∧
      exitCarry J1 0=1 ∧
      L=N152CarrySeparation.NeutralRunInverse.aligned J1 0 1 ∧
      phase6Residual L 17=F.tail++[4] ∧ F.tail≠[] := by
  obtain ⟨k,L,hL,hKword,hk⟩ :=
    phase6_fourteen_source_head K F n hK hn h6 hF
  have hmap : N152CarrySeparation.NeutralRunInverse.aligned J 1 1=k::L :=
    hKmap.symm.trans hKword
  rcases hk with rfl|rfl
  · obtain ⟨J1,hJ1,hJword,hJ1r,hJ1f,hrest⟩ :=
      ffba_opening_phase3_aligned_head J L 1 0 8 3 1 hJ (by decide)
        hJf hJr (by decide) (by decide) (by decide) (by decide)
        (by decide) hmap
    have hbad : 7≤3 := by
      simpa only [hJword,List.headD_cons] using hJlow
    omega
  · obtain ⟨J1,hJ1,hJword,hJ1r,hJ1f,hrest⟩ :=
      ffba_opening_phase3_aligned_head J L 1 0 17 8 0 hJ (by decide)
        hJf hJr (by decide) (by decide) (by decide) (by decide)
        (by decide) hmap
    have hJ1f0 : exitCarry J1 0=1 := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hJ1f
    have hLmap : L=N152CarrySeparation.NeutralRunInverse.aligned J1 0 1 := by
      simpa only [Nat.reduceAdd,Nat.reduceDiv] using hrest
    have hJ1ne : J1≠[] := by
      intro hnil
      simp only [hnil,exitCarry] at hJ1f0
      omega
    have hLne : L≠[] := by
      intro hnil
      cases J1 with
      | nil => exact hJ1ne rfl
      | cons j T =>
        have hlen := congrArg List.length hLmap
        simp only [hnil,aligned_cons,List.length_nil,List.length_cons] at hlen
        omega
    have hlow : (17+n/10)/10=17/10 := by
      rcases hn with rfl|rfl <;> decide
    have hraw := ffba_next_head_residual_cons L 17 n hlow
    have htailTarget : (F++[4]).tail=F.tail++[4] := by
      cases F with
      | nil => simp at hF
      | cons f H => rfl
    have h6rest : phase6Residual L 17=F.tail++[4] := by
      have ht := congrArg List.tail h6
      simpa only [hKword,hraw,List.tail_cons,htailTarget] using ht
    have hFtail : F.tail≠[] := by
      intro hnil
      have hsize : (phase6Residual L 17).length=L.length+1 := by
        simp [phase6Residual,List.length_zipWith,digits_length,Nat.add_comm]
      have hlen := congrArg List.length h6rest
      rw [hsize,hnil] at hlen
      cases L with
      | nil => exact hLne rfl
      | cons l T =>
        simp only [List.nil_append,List.length_cons,List.length_nil] at hlen
        omega
    exact ⟨J1,L,hJ1,hJ1ne,hL,hLne,hJword,hKword,hJ1r,hJ1f0,
      hLmap,h6rest,hFtail⟩

/-- The same phase4/3/2 words acquire the next cells9/4/(2 or11).
The neutral9 phase4 source is scanned with actual low inlet1, while
the phase3 aligned tail keeps low inlet0 and reverse inlet1. -/
theorem phase4_fourteen_seven_thirteen_tail
    (C D E J K F : List Nat) (k n : Nat)
    (hC : bounded C) (hCne : C≠[]) (hD : bounded D) (hDne : D≠[])
    (hE : bounded E) (hEne : E≠[]) (hJ : bounded J) (hK : bounded K)
    (hk : k=2 ∨ k=11) (hn : n=6 ∨ n=15)
    (hJf : exitCarry J 1=1) (hJr : exitCarry J.reverse 1=0)
    (hJlow : 7≤J.headD 0) (hDr : exitCarry D.reverse 1=0)
    (hDf : exitCarry D 0=1)
    (hKmap : K=N152CarrySeparation.NeutralRunInverse.aligned J 1 1)
    (h4 : phase4Residual C 17=J++[10])
    (h3 : C=N152CarrySeparation.NeutralRunInverse.aligned D 0 1)
    (h2 : phase2Residual E k=D++[16])
    (h6 : phase6Residual K n=F++[4]) (hF : F.headD 0=14) :
    FourteenPhaseFourTail C D E J K F k := by
  obtain ⟨J1,L,hJ1,hJ1ne,hL,hLne,hJword,hKword,hJ1r,hJ1f,hLmap,
    h6rest,hFtail⟩ :=
      fourteen_aligned_tail J K F n hJ hK hJf hJr hJlow hn hKmap h6 hF
  cases C with
  | nil => exact False.elim (hCne rfl)
  | cons c C3 =>
    have hc18 : c≤18 := hC c List.mem_cons_self
    have hC3 : bounded C3 := by
      intro x hx
      exact hC x (List.mem_cons_of_mem c hx)
    let q := exitCarry C3.reverse 1
    have hq : q≤1 := exit_bound C3.reverse 1 (by decide)
      (fun x hx => hC3 x (List.mem_reverse.mp hx))
    have hquot : (c+q)/10≤1 := by omega
    have hcell : (c+1)%10+(17+(c+q)/10)%10=8 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) h4
      simpa only [phase4Residual,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,hJword,List.reverse_cons,exit_append,exitCarry,
        Nat.reduceDiv,q] using hh
    have hpad : (17+(c+q)/10)%10=7+(c+q)/10 := by omega
    have hpre : (c+q)/10+(c+1)%10=1 := by
      rw [hpad] at hcell
      omega
    have hc : c=0 ∨ c=9 :=
      ffba_opening_phase4_preimage c q 0 hc18 hq (by decide) (Or.inr hpre)
    rcases hc with rfl|rfl
    · obtain ⟨D3,hD3,hDword,hD3r,hD3f,hrest⟩ :=
        ffba_opening_phase3_aligned_head D C3 0 0 0 0 0 hD (by decide)
          hDf hDr (by decide) (by decide) (by decide) (by decide)
          (by decide) h3.symm
      have hb := phase2_two_eleven_positive E k hE hk
      have hbad : 1≤0 := by
        simpa only [h2,hDword,List.cons_append,List.headD_cons] using hb
      omega
    · have hC3r : exitCarry C3.reverse 1=1 := by
        change q=1
        simp only [Nat.reduceAdd,Nat.reduceMod] at hpre
        omega
      cases D with
      | nil => exact False.elim (hDne rfl)
      | cons d D3 =>
        have hD3 : bounded D3 := by
          intro x hx
          exact hD x (List.mem_cons_of_mem d hx)
        let r := exitCarry D3.reverse 1
        have hr : r≤1 := exit_bound D3.reverse 1 (by decide)
          (fun x hx => hD3 x (List.mem_reverse.mp hx))
        have hout : (d+r)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry,r] using hDr
        have hsmall : d+r<10 := by omega
        have hdsmall : d<10 := by omega
        have hcell3 : d%10+(d+r)%10=9 := by
          have hh := congrArg (fun W : List Nat => W.headD 0) h3
          simpa only [aligned_cons,List.headD_cons,Nat.add_zero,r] using hh.symm
        rw [Nat.mod_eq_of_lt hdsmall,Nat.mod_eq_of_lt hsmall] at hcell3
        have hd4 : d=4 := by omega
        have hr1 : r=1 := by omega
        subst d
        have hD3r : exitCarry D3.reverse 1=1 := hr1
        have hD3f : exitCarry D3 0=1 := by
          simpa only [exitCarry,Nat.add_zero,Nat.reduceDiv] using hDf
        have hD3ne : D3≠[] := by
          intro hnil
          simp only [hnil,exitCarry] at hD3f
          omega
        have hC3map : C3=N152CarrySeparation.NeutralRunInverse.aligned D3 0 1 := by
          have ht := congrArg List.tail h3
          simpa only [aligned_cons,List.tail_cons,Nat.add_zero,Nat.reduceDiv]
            using ht
        have hC3ne : C3≠[] := by
          intro hnil
          cases D3 with
          | nil => exact hD3ne rfl
          | cons d T =>
            have hlen := congrArg List.length hC3map
            simp only [hnil,aligned_cons,List.length_nil,List.length_cons] at hlen
            omega
        have h4full : phase4Tail (9::C3) 17 1=(8::J1)++[10] := by
          simpa only [phase4Residual,phase4Tail,hJword,Nat.reduceDiv] using h4
        have hraw4 := ffba_fourteen_phase4_tail_cons C3 9 17 1
        have h4rest : phase4Tail C3 9 1=J1++[10] := by
          have ht := congrArg List.tail h4full
          simpa only [hraw4,List.cons_append,List.tail_cons,Nat.reduceAdd,
            Nat.reduceDiv] using ht
        cases E with
        | nil => exact False.elim (hEne rfl)
        | cons e E3 =>
          have he18 : e≤18 := hE e List.mem_cons_self
          have hE3 : bounded E3 := by
            intro x hx
            exact hE x (List.mem_cons_of_mem e hx)
          have hcell2 : (e+k/10)%10+
              (k+(e+exitCarry E3.reverse 0)/10)%10=4 := by
            have hh := congrArg (fun W : List Nat => W.headD 0) h2
            simpa only [phase2Residual,digits,List.cons_append,List.zipWith_cons_cons,
              List.headD_cons,List.reverse_cons,exit_append,exitCarry] using hh
          have he := phase2_four_next_two_eleven E3 e k hE3 he18 hk hcell2
          have hlow : (e+k/10)/10=e/10 := by
            rcases hk with rfl|rfl <;> rcases he with rfl|rfl <;> decide
          have hraw2 := ffba_fourteen_phase2_cons_stable E3 e k hlow
          have h2rest : phase2Residual E3 e=D3++[16] := by
            have ht := congrArg List.tail h2
            simpa only [hraw2,List.cons_append,List.tail_cons] using ht
          have hE3ne : E3≠[] := by
            intro hnil
            have hlen := congrArg List.length h2rest
            rw [hnil] at hlen
            cases D3 with
            | nil => exact hD3ne rfl
            | cons d T =>
              simp only [phase2Residual,digits,exitCarry,List.reverse_nil,
                List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
                List.length_cons,List.length_nil,List.length_append] at hlen
              omega
          exact ⟨J1,L,C3,D3,e,E3,hJ1,hJ1ne,hL,hLne,hC3,hC3ne,
            hD3,hD3ne,hE3,hE3ne,hJword,hKword,rfl,rfl,rfl,hk,he,
            hJ1r,hJ1f,hLmap,hC3map,hC3r,hD3r,hD3f,h4rest,h2rest,h6rest,hFtail⟩

end OpeningThirteenTwelveFourteenPeel

/-- The original opening witness is obtained once and retained literally.
Only its t7,p13,F7-head14 arm receives the conditional complete-word peel. -/
theorem returning_phase0_seven_thirteen_twelve_fourteen_phase4_peel
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (F7 : List Nat)
    (hrow7 : Q 7=8::13::12::F7) :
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
          (t=7 → OpeningThirteenTwelvePhaseFourPeel.SevenThirteenPeel
            C1 D1 E1 J w s) ∧
          (t=13 → OpeningThirteenTwelvePhaseFourPeel.ThirteenSevenPeel
            C1 D1 J w) ∧
          (t=7 → F7.headD 0=14 →
            ∃ C2 D2 k E2, C1=17::C2 ∧ D1=8::D2 ∧ E1=k::E2 ∧
              OpeningThirteenTwelveFourteenPeel.FourteenPhaseFourTail
                C2 D2 E2 J K F7 k) := by
  obtain ⟨U,a,A,b,B,v,C,u,D,x,E,
q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,hmap5,h5f,h5r,
hB,hBne,h5word,hfront5,hBf,hrest,hC,hCne,h4word,hfront4,hmap4,
hfull4,h4f,h4r,hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,
hrest3,hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,hG,
hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,hmap1,h1f,
h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0,hUword,hF7,m,
G0,t,H,n,K,p,J,hG0,hH,hK,hJ,
hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,
hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,
hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,hC1,hC1ne,
hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,hthree,htwo,h4rest,
hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hseven,
hthirteen⟩ :=
    returning_phase0_seven_thirteen_twelve_phase4_peel Q h F7 hrow7
  have hfourteen : t=7 → F7.headD 0=14 →
      ∃ C2 D2 k E2, C1=17::C2 ∧ D1=8::D2 ∧ E1=k::E2 ∧
        OpeningThirteenTwelveFourteenPeel.FourteenPhaseFourTail
          C2 D2 E2 J K F7 k := by
    intro ht hf14
    have hp : p=13 ∧ exitCarry J.reverse 1=0 := by
      rcases hfourOpen with h|h|h|h <;> omega
    have hJf1 : exitCarry J 1=1 := by
      simpa only [ht,hp.1,Nat.reduceDiv,Nat.reduceAdd] using hJf
    have hKmap1 :
        K=N152CarrySeparation.NeutralRunInverse.aligned J 1 1 := by
      simpa only [ht,hp.1,Nat.reduceDiv,Nat.reduceAdd] using hKimage
    obtain ⟨hw5,hs,C2,D2,k,E2,hC2,hC2ne,hD2,hD2ne,hE2,hE2ne,
      hC1word,hD1word,hE1word,hk,h4next,h3next,h2next,hD2r,hD2f,
      hJlow,hJup⟩ := hseven ht
    have hresult :=
      OpeningThirteenTwelveFourteenPeel.phase4_fourteen_seven_thirteen_tail
        C2 D2 E2 J K F7 k n hC2 hC2ne hD2 hD2ne hE2 hE2ne hJ hK
        hk hn hJf1 hp.2 hJlow hD2r hD2f hKmap1 h4next h3next h2next
        hnext hf14
    exact ⟨C2,D2,k,E2,hC1word,hD1word,hE1word,hresult⟩
  exact ⟨U,a,A,b,B,v,C,u,D,x,E,
q,G,y,F,hU,hUne,h7,hUr,hUf,h8,h8f,
hA,hAne,h6word,hfront,hmap6,hfull6,h6f,h6r,hmap5,h5f,h5r,
hB,hBne,h5word,hfront5,hBf,hrest,hC,hCne,h4word,hfront4,hmap4,
hfull4,h4f,h4r,hmap3,h3f,h3r,hD,hDne,h3word,hfront3,hDf,
hrest3,hE,hEne,h2word,hjoined,hDr,hmap2,hfull2,h2f,h2r,hG,
hGne,h0word,hq,hF,hFne,h1word,hjoined0,hmap0,hfull0,hmap1,h1f,
h1r,hFr,hFf,hFalign,h0f',h0r',h2r0,h2f0,hUword,hF7,m,
G0,t,H,n,K,p,J,hG0,hH,hK,hJ,
hKne,hJne,hF7ne,hAword,hBword,hGword,hHword,hm6,hn,hfronts,hsix,
hHf,hJf,hGimage,hKimage,hpeel12,hnext,hkin,hGrev,hQ6,hQ5,hF7f,
hFbound,hFbound15,hfourOpen,w,C1,r,D1,s,E1,hC1,hC1ne,
hD1,hD1ne,hE1,hE1ne,hCword,hDword,hEword,hfour,hthree,htwo,h4rest,
hC1map,h2rest,hD1f,hCf,hCr,hEf,hEr,hQ4,hQ3,hQ2,hseven,
hthirteen,hfourteen⟩

#print axioms OpeningThirteenTwelveFourteenPeel.phase4_fourteen_seven_thirteen_tail
#print axioms returning_phase0_seven_thirteen_twelve_fourteen_phase4_peel
end UniformCapLeftTailDynamics


