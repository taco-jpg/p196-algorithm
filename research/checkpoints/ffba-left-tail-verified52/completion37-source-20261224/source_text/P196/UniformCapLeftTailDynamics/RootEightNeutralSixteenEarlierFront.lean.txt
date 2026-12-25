import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenTwelveOneJoint
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFourComplete
import Lean.PrivateName

/-! The surviving neutral phase8 cell retains the same early words.
The full phase4 prefix and actual phase9 reverse outlet force a further
phase5/7/9 prefix, without replacing any residual terminal. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseFourFiveComplete PhaseSixSevenComplete PhaseSevenTwelveOneSource
open PhaseEightSixteenPrefix PhaseTenNineElevenSource PhaseNineTwoCellSource
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace NeutralSixteenEarlierFront

macro "ffba_neutral16_phase4_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFourSevenSixteenFront
    `UniformCapLeftTailDynamics.PhaseFourSevenSixteenFront.phase4_residual_cons))

macro "ffba_neutral16_phase6_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFourSevenSixteenFront
    `UniformCapLeftTailDynamics.PhaseFourSevenSixteenFront.phase6_residual_cons))

macro "ffba_neutral16_two_preimage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseNineTwoCellSource
    `UniformCapLeftTailDynamics.PhaseNineTwoCellSource.two_non_nine_preimage))

private theorem reverse_cons_exit (x : Nat) (L : List Nat) (k : Nat) :
    exitCarry (x::L).reverse k=(x+exitCarry L.reverse k)/10 := by
  simp only [List.reverse_cons,exit_append,exitCarry]

private theorem phase8_residual_cons (L : List Nat) (m k x : Nat) :
    phase8Residual (m::L) k x=
      ((m+k)%10+(x+exitCarry (m::L).reverse 0)%10)::
        phase8Residual L ((m+k)/10) m := by
  have hhi : (digits (m::L).reverse 0).reverse=
      (m+exitCarry L.reverse 0)%10::(digits L.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_nil,List.nil_append,List.singleton_append]
  simp only [phase8Residual,digits,exitCarry,List.cons_append,hhi,
    List.zipWith_cons_cons]

private theorem phase4_four_ten_prefix
    (C R : List Nat) (v : Nat) (hC : bounded C) (hRne : R≠[])
    (hv : v=2 ∨ v=11)
    (hmap : phase4Residual C v=(4::10::R)++[10]) :
    ∃ m n L, bounded L ∧ C=m::n::L ∧
      (m=2 ∨ m=11) ∧ (n=8 ∨ n=17) ∧
      phase4Residual L n=R++[10] ∧ 7≤R.headD 0 := by
  cases C with
  | nil =>
    have he := congrArg List.length hmap
    simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.length_cons,List.length_nil,List.length_append] at he
    omega
  | cons m F =>
    have hm : m≤18 := hC m List.mem_cons_self
    have hF : bounded F := by
      intro x hx
      exact hC x (List.mem_cons_of_mem m hx)
    let e := exitCarry F.reverse 1
    have he : e≤1 := exit_bound F.reverse 1 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
    have hq : (m+e)/10≤1 := by omega
    have hhead : (m+v/10)%10+(v+(m+e)/10)%10=4 := by
      have hh := congrArg (fun W : List Nat => W.headD 0) hmap
      simpa only [phase4Residual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,reverse_cons_exit,e] using hh
    have hm2 : m=2 ∨ m=11 := by
      rcases hv with hv2|hv11
      · rw [hv2] at hhead
        have hp : (2+(m+e)/10)%10=2+(m+e)/10 := by
          apply Nat.mod_eq_of_lt
          omega
        simp only [Nat.reduceDiv,Nat.add_zero,hp] at hhead
        exact ffba_phase4_digit_preimage m e 2 hm he (by decide)
          (Or.inl (by omega))
      · rw [hv11] at hhead
        have hp : (11+(m+e)/10)%10=1+(m+e)/10 := by omega
        simp only [Nat.reduceDiv,hp] at hhead
        exact ffba_phase4_digit_preimage m e 2 hm he (by decide)
          (Or.inr (by omega))
    have hk : (m+v/10)/10=m/10 := by
      rcases hm2 with hm2|hm11 <;> rcases hv with hv2|hv11 <;>
        subst m <;> subst v <;> decide
    have htail : phase4Residual F m=(10::R)++[10] := by
      have hh := congrArg (fun W : List Nat => W.tail) hmap
      simpa only [ffba_neutral16_phase4_cons F m v hk,
        List.cons_append,List.tail_cons] using hh
    cases F with
    | nil =>
      have he := congrArg List.length htail
      simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.length_cons,List.length_nil,List.length_append] at he
      omega
    | cons n L =>
      have hn : n≤18 := hF n List.mem_cons_self
      have hL : bounded L := by
        intro x hx
        exact hF x (List.mem_cons_of_mem n hx)
      let f := exitCarry L.reverse 1
      have hf : f≤1 := exit_bound L.reverse 1 (by decide)
        (fun x hx => hL x (List.mem_reverse.mp hx))
      have hq2 : (n+f)/10≤1 := by omega
      have hsecond : (n+m/10)%10+(m+(n+f)/10)%10=10 := by
        have hh := congrArg (fun W : List Nat => W.headD 0) htail
        simpa only [phase4Residual,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,reverse_cons_exit,f] using hh
      have hn8 : n=8 ∨ n=17 := by
        rcases hm2 with hm2|hm11
        · rw [hm2] at hsecond
          have hp : (2+(n+f)/10)%10=2+(n+f)/10 := by
            apply Nat.mod_eq_of_lt
            omega
          simp only [Nat.reduceDiv,Nat.add_zero,hp] at hsecond
          exact ffba_phase4_digit_preimage n f 8 hn hf (by decide)
            (Or.inl (by omega))
        · rw [hm11] at hsecond
          have hp : (11+(n+f)/10)%10=1+(n+f)/10 := by omega
          simp only [Nat.reduceDiv,hp] at hsecond
          exact ffba_phase4_digit_preimage n f 8 hn hf (by decide)
            (Or.inr (by omega))
      have hk2 : (n+m/10)/10=n/10 := by
        rcases hm2 with hm2|hm11 <;> rcases hn8 with hn8|hn17 <;>
          subst m <;> subst n <;> decide
      have hrest : phase4Residual L n=R++[10] := by
        have hh := congrArg (fun W : List Nat => W.tail) htail
        simpa only [ffba_neutral16_phase4_cons L n m hk2,
          List.cons_append,List.tail_cons] using hh
      have hlow : 7≤R.headD 0 := by
        cases R with
        | nil => exact False.elim (hRne rfl)
        | cons r S =>
          cases L with
          | nil =>
            have hh := congrArg List.length hrest
            simp only [phase4Residual,digits,exitCarry,List.reverse_nil,
              List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
              List.length_cons,List.length_nil,List.length_append] at hh
            omega
          | cons t K =>
            have hb : exitCarry (t::K).reverse 1≤1 :=
              exit_bound (t::K).reverse 1 (by decide)
                (fun x hx => hL x (List.mem_reverse.mp hx))
            have hp : 7≤(n+exitCarry (t::K).reverse 1)%10 := by
              rcases hn8 with rfl|rfl <;> omega
            have hh := congrArg (fun W : List Nat => W.headD 0) hrest
            have hs :
                (t+n/10)%10+(n+exitCarry (t::K).reverse 1)%10=r := by
              simpa only [phase4Residual,digits,List.cons_append,
                List.zipWith_cons_cons,List.headD_cons] using hh
            change 7≤r
            omega
      exact ⟨m,n,L,hL,rfl,hm2,hn8,hrest,hlow⟩

/-- The neutral later front forces three further complete-word heads.
Every quotient is the carry of the same R, X, E and D; all shifted
terminal coefficients remain in the two residual equalities. -/
theorem neutral_phase4_six_eight_front
    (C R X E D : List Nat) (v : Nat)
    (hC : bounded C) (hR : bounded R) (hX : bounded X)
    (hE : bounded E) (hD : bounded D)
    (hZ : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 1 1))
    (hv : v=2 ∨ v=11)
    (hmap4 : phase4Residual C v=(4::10::R)++[10])
    (hRr : exitCarry R.reverse 1=0) (hRf : exitCarry R 1=1)
    (hXr : exitCarry X.reverse 0=0) (hXf : exitCarry X 1=0)
    (hmap6 : phase6Residual
      (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) 0=X++[4])
    (hEword : E=N152CarrySeparation.NeutralRunInverse.aligned X 1 0++[8])
    (hEr : exitCarry E.reverse 0=1)
    (hmap8 : phase8Residual E 1 9=D++[16])
    (hDr : exitCarry D.reverse 1=1) (hDf : exitCarry D 0=1) :
    ∃ m n L S Y G, bounded L ∧ bounded S ∧ bounded Y ∧ bounded G ∧
      C=m::n::L ∧ (m=2 ∨ m=11) ∧ (n=8 ∨ n=17) ∧
      R=8::S ∧ X=8::Y ∧
      E=18::(N152CarrySeparation.NeutralRunInverse.aligned Y 0 0++[8]) ∧
      D=9::G ∧
      phase4Residual L n=(8::S)++[10] ∧
      phase6Residual
        (N152CarrySeparation.NeutralRunInverse.aligned S 0 1) 17=Y++[4] ∧
      phase8Residual
        (N152CarrySeparation.NeutralRunInverse.aligned Y 0 0++[8]) 1 18=G++[16] ∧
      exitCarry S.reverse 1=0 ∧ exitCarry S 0=1 ∧
      exitCarry Y.reverse 0=1 ∧ exitCarry Y 0=0 ∧
      exitCarry G.reverse 1=1 ∧ exitCarry G 0=1 ∧
      S≠[] ∧ Y≠[] ∧ G≠[] := by
  have hRne : R≠[] := by
    intro hn
    rw [hn] at hRr
    change (1 : Nat)=0 at hRr
    omega
  obtain ⟨m,n,L,hL,hCword,hm,hn,hrest4,hlower⟩ :=
    phase4_four_ten_prefix C R v hC hRne hv hmap4
  cases X with
  | nil =>
    have hE8 : E=[8] := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left,List.nil_append] using hEword
    rw [hE8] at hEr
    change (0 : Nat)=1 at hEr
    omega
  | cons x Y =>
    have hx : x≤18 := hX x List.mem_cons_self
    have hY : bounded Y := by
      intro a ha
      exact hX a (List.mem_cons_of_mem x ha)
    let j := exitCarry Y.reverse 0
    have hj : j≤1 := exit_bound Y.reverse 0 (by decide)
      (fun a ha => hY a (List.mem_reverse.mp ha))
    let e := (x+1)%10+(x+j)%10
    let H := N152CarrySeparation.NeutralRunInverse.aligned Y ((x+1)/10) 0++[8]
    have hEfront : E=e::H := by
      simpa only [aligned_cons,List.cons_append,j,e,H] using hEword
    have he : e≤18 := by
      apply hE e
      rw [hEfront]
      exact List.mem_cons_self
    have hH : bounded H := by
      intro a ha
      apply hE a
      rw [hEfront]
      exact List.mem_cons_of_mem e ha
    let c := exitCarry H.reverse 0
    have hc : c≤1 := exit_bound H.reverse 0 (by decide)
      (fun a ha => hH a (List.mem_reverse.mp ha))
    have hEq : (e+c)/10=1 := by
      simpa only [hEfront,reverse_cons_exit,c] using hEr
    have hXq : (x+j)/10=0 := by
      simpa only [reverse_cons_exit,j] using hXr
    cases D with
    | nil =>
      change (0 : Nat)=1 at hDf
      omega
    | cons d G =>
      have hG : bounded G := by
        intro a ha
        exact hD a (List.mem_cons_of_mem d ha)
      let g := exitCarry G.reverse 1
      have hg : g≤1 := exit_bound G.reverse 1 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hDq : (d+g)/10=1 := by
        simpa only [reverse_cons_exit,g] using hDr
      have hDhead : (e+1)%10=d := by
        have hh := congrArg (fun W : List Nat => W.headD 0) hmap8
        have hhead : (phase8Residual E 1 9).headD 0=(e+1)%10 := by
          unfold phase8Residual
          rw [hEr,hEfront]
          simp only [digits,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero,
            List.cons_append,List.zipWith_cons_cons,List.headD_cons]
        simpa only [hhead,List.cons_append,List.headD_cons] using hh
      have hd : d≤9 := by
        have hb := Nat.mod_lt (e+1) (by decide : 0<10)
        omega
      have hd9 : d=9 := by omega
      have hg1 : g=1 := by omega
      have he18 : e=18 := by omega
      have hxcell :
          (x+1)%10+(x+j)%10=(8+1)%10+(8+1)%10 := by
        change e=18
        exact he18
      obtain ⟨hx8,hj1⟩ := nonnine_cell_unique x 8 1 j 1 hx
        (by decide) (by decide) hj (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hXq)
        hxcell (by omega)
      subst x
      subst d
      have hYr : exitCarry Y.reverse 0=1 := by simpa only [j] using hj1
      have hYf : exitCarry Y 0=0 := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hXf
      have hGr : exitCarry G.reverse 1=1 := by simpa only [g] using hg1
      have hGf : exitCarry G 0=1 := by
        simpa only [exitCarry,Nat.add_zero,Nat.reduceDiv] using hDf
      have hE18 :
          E=18::(N152CarrySeparation.NeutralRunInverse.aligned Y 0 0++[8]) := by
        simpa only [aligned_cons,hYr,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod,List.cons_append] using hEword
      have hrest8 : phase8Residual
          (N152CarrySeparation.NeutralRunInverse.aligned Y 0 0++[8]) 1 18=
            G++[16] := by
        have hh := congrArg (fun W : List Nat => W.tail) hmap8
        simpa only [hE18,phase8_residual_cons,Nat.reduceAdd,Nat.reduceDiv,
          List.cons_append,List.tail_cons] using hh
      cases R with
      | nil => exact False.elim (hRne rfl)
      | cons r S =>
        have hr : r≤18 := hR r List.mem_cons_self
        have hS : bounded S := by
          intro a ha
          exact hR a (List.mem_cons_of_mem r ha)
        let q := exitCarry S.reverse 1
        have hq : q≤1 := exit_bound S.reverse 1 (by decide)
          (fun a ha => hS a (List.mem_reverse.mp ha))
        have hRq : (r+q)/10=0 := by
          simpa only [reverse_cons_exit,q] using hRr
        let z := (r+1)%10+(r+q)%10
        let P := N152CarrySeparation.NeutralRunInverse.aligned S ((r+1)/10) 1
        have hZword :
            N152CarrySeparation.NeutralRunInverse.aligned (r::S) 1 1=z::P := by
          simp only [aligned_cons,z,P,q]
        have hz : z≤18 := by
          apply hZ z
          rw [hZword]
          exact List.mem_cons_self
        have hP : bounded P := by
          intro a ha
          apply hZ a
          rw [hZword]
          exact List.mem_cons_of_mem z ha
        let t := exitCarry P.reverse 0
        have ht : t≤1 := exit_bound P.reverse 0 (by decide)
          (fun a ha => hP a (List.mem_reverse.mp ha))
        have hqt : (z+t)/10≤1 := by omega
        have hqtmod : ((z+t)/10)%10=(z+t)/10 :=
          Nat.mod_eq_of_lt (by omega)
        have hcellZ : (z+t)/10+z%10=8 := by
          have hh := congrArg (fun W : List Nat => W.headD 0) hmap6
          have hs : z%10+(z+t)/10=8 := by
            simpa only [phase6Residual,hZword,digits,reverse_cons_exit,t,
              Nat.reduceDiv,Nat.add_zero,Nat.zero_add,hqtmod,
              List.cons_append,List.zipWith_cons_cons,List.headD_cons] using hh
          omega
        have hzpair : z=8 ∨ z=17 :=
          ffba_phase4_digit_preimage z t 8 hz ht (by decide) (Or.inl hcellZ)
        have hz17 : z=17 := by
          rcases hzpair with hz8|hz17
          · have hcellR :
                (r+1)%10+(r+q)%10=(3+1)%10+(3+1)%10 := by
              change z=8
              exact hz8
            obtain ⟨hr3,_⟩ := nonnine_cell_unique r 3 1 q 1 hr
              (by decide) (by decide) hq (by decide)
              (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using hRq)
              hcellR (by omega)
            change 7≤r at hlower
            omega
          · exact hz17
        have hcellR :
            (r+1)%10+(r+q)%10=(8+1)%10+(8+0)%10 := by
          change z=17
          exact hz17
        obtain ⟨hr8,hq0⟩ := nonnine_cell_unique r 8 1 q 0 hr
          (by decide) (by decide) hq (by decide)
          (by simpa only [Nat.add_zero,Nat.reduceDiv] using hRq)
          hcellR (by omega)
        subst r
        have hSr : exitCarry S.reverse 1=0 := by simpa only [q] using hq0
        have hSf : exitCarry S 0=1 := by
          simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hRf
        have hZ17 :
            N152CarrySeparation.NeutralRunInverse.aligned (8::S) 1 1=
              17::N152CarrySeparation.NeutralRunInverse.aligned S 0 1 := by
          simp only [aligned_cons,hSr,Nat.reduceAdd,Nat.reduceDiv,
            Nat.reduceMod,Nat.add_zero]
        have hrest6 : phase6Residual
            (N152CarrySeparation.NeutralRunInverse.aligned S 0 1) 17=Y++[4] := by
          have hh := congrArg (fun W : List Nat => W.tail) hmap6
          simpa only [hZ17,ffba_neutral16_phase6_cons
              (N152CarrySeparation.NeutralRunInverse.aligned S 0 1)
                17 0 (by decide),List.cons_append,List.tail_cons] using hh
        have hSne : S≠[] := by
          intro hnil
          rw [hnil] at hSf
          change (0 : Nat)=1 at hSf
          omega
        have hYne : Y≠[] := by
          intro hnil
          rw [hnil] at hYr
          change (0 : Nat)=1 at hYr
          omega
        have hGne : G≠[] := by
          intro hnil
          rw [hnil] at hGf
          change (0 : Nat)=1 at hGf
          omega
        exact ⟨m,n,L,S,Y,G,hL,hS,hY,hG,hCword,hm,hn,rfl,rfl,hE18,
          rfl,hrest4,hrest6,hrest8,hSr,hSf,hYr,hYf,hGr,hGf,hSne,hYne,hGne⟩

abbrev EarlierHeads (v m u w c : Nat) : Prop :=
  (v=2 ∧ m=2 ∧ u=10 ∧ w=10 ∧ c=1) ∨
  (v=2 ∧ m=11 ∧ u=10 ∧ w=15 ∧ c=0) ∨
  (v=11 ∧ m=2 ∧ u=15 ∧ w=0 ∧ c=1) ∨
  (v=11 ∧ m=11 ∧ u=15 ∧ w=5 ∧ c=0)

private theorem phase3_two_heads
    (W K : List Nat) (v m : Nat) (hW : bounded W) (hKne : K≠[])
    (hf : exitCarry W 1=1) (hr : exitCarry W.reverse 1=1)
    (hv : v=2 ∨ v=11) (hm : m=2 ∨ m=11)
    (hmap : N152CarrySeparation.NeutralRunInverse.aligned W 1 1=v::m::K) :
    ∃ u w H, bounded H ∧ H≠[] ∧ W=u::w::H ∧
      EarlierHeads v m u w (exitCarry H.reverse 1) ∧
      exitCarry H ((w+1)/10)=1 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned H ((w+1)/10) 1 := by
  have hex : ∃ u w H, bounded H ∧ W=u::w::H ∧
      EarlierHeads v m u w (exitCarry H.reverse 1) ∧
      exitCarry H ((w+1)/10)=1 ∧
      K=N152CarrySeparation.NeutralRunInverse.aligned H ((w+1)/10) 1 := by
    rcases hv with hv2|hv11 <;> rcases hm with hm2|hm11
    · subst v
      subst m
      obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
        ffba_neutral16_two_preimage W K 10 10 1 1 hW hf hr
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hmap)
      exact ⟨10,10,H,hH,hword,Or.inl ⟨rfl,rfl,rfl,rfl,hHr⟩,hHf,hrest⟩
    · subst v
      subst m
      obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
        ffba_neutral16_two_preimage W K 10 15 1 0 hW hf hr
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hmap)
      exact ⟨10,15,H,hH,hword,
        Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hHr⟩),hHf,hrest⟩
    · subst v
      subst m
      obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
        ffba_neutral16_two_preimage W K 15 0 0 1 hW hf hr
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hmap)
      exact ⟨15,0,H,hH,hword,
        Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,hHr⟩)),hHf,hrest⟩
    · subst v
      subst m
      obtain ⟨H,hH,hword,hHr,hHf,hrest⟩ :=
        ffba_neutral16_two_preimage W K 15 5 0 0 hW hf hr
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by simpa only [Nat.reduceAdd,Nat.reduceMod] using hmap)
      exact ⟨15,5,H,hH,hword,
        Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,hHr⟩)),hHf,hrest⟩
  obtain ⟨u,w,H,hH,hword,hfront,hHf,hrest⟩ := hex
  have hHne : H≠[] := by
    intro hnil
    have hKnil : K=[] := by
      simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hrest
    exact hKne hKnil
  exact ⟨u,w,H,hH,hHne,hword,hfront,hHf,hrest⟩

/-- All complete words refer to the original Q. The later D is retained
explicitly, with G its actual tail. No existence or sufficiency is asserted. -/
abbrev NeutralEarlierTrace (Q : Nat → List Nat) (D : List Nat) : Prop :=
  ∃ v m n L S Y G u w H, bounded L ∧ bounded S ∧ bounded Y ∧
    bounded G ∧ bounded H ∧
    Q 3=u::w::H ∧ EarlierHeads v m u w (exitCarry H.reverse 1) ∧
    Q 4=v::m::n::L ∧ (n=8 ∨ n=17) ∧
    Q 4=N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1 ∧
    exitCarry (Q 3) 1=1 ∧ exitCarry (Q 3).reverse 1=1 ∧
    n::L=N152CarrySeparation.NeutralRunInverse.aligned H ((w+1)/10) 1 ∧
    exitCarry H ((w+1)/10)=1 ∧
    Q 5=3::4::10::8::S ∧
    Q 6=7::9::0::17::N152CarrySeparation.NeutralRunInverse.aligned S 0 1 ∧
    Q 7=8::16::9::8::Y ∧
    Q 8=12::9::18::(N152CarrySeparation.NeutralRunInverse.aligned Y 0 0++[8]) ∧
    Q 9=11::3::9::G ∧ D=9::G ∧
    PhaseFourFiveComplete.phase4Prefix (Q 4)=Q 5++[10] ∧
    PhaseFourFiveComplete.phase4Residual L n=(8::S)++[10] ∧
    PhaseSixSevenComplete.phase6Prefix (Q 6)=Q 7++[4] ∧
    PhaseSixSevenComplete.phase6Residual
      (N152CarrySeparation.NeutralRunInverse.aligned S 0 1) 17=Y++[4] ∧
    PhaseEightSixteenPrefix.phase8Prefix (Q 8) 8=Q 9++[16] ∧
    PhaseSevenTwelveOneSource.phase8Residual
      (N152CarrySeparation.NeutralRunInverse.aligned Y 0 0++[8]) 1 18=G++[16] ∧
    exitCarry S.reverse 1=0 ∧ exitCarry S 0=1 ∧
    exitCarry Y.reverse 0=1 ∧ exitCarry Y 0=0 ∧
    exitCarry G.reverse 1=1 ∧ exitCarry G 0=1 ∧
    S≠[] ∧ Y≠[] ∧ G≠[] ∧ H≠[]

end NeutralSixteenEarlierFront

/-- The phase9 carry premise belongs to its actual D in Q9=11::3::D.
The B12 caller below supplies it from the same original aligned row. -/
theorem returning_phase7_sixteen_phase9_three_earlier_front
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) (D : List Nat)
    (h9word : Q 9=11::3::D) (hDr : exitCarry D.reverse 1=1)
    (hs : (Q 7).tail.headD 0=16)
    (hr : exitCarry (Q 7).tail.tail.reverse 0=0) :
    NeutralSixteenEarlierFront.NeutralEarlierTrace Q D := by
  obtain ⟨R,X,v,C,hR,hX,hC,hCne,h4,hv,hmap4,hres4,h5,h6,
      hmap5,hmap6,h7,h8fromU,h5f,h5r,h8f,hRr,hRf,hXr,hXf,hres6⟩ :=
    returning_phase4_seven_sixteen_front Q h hs hr
  obtain ⟨hQ8,hQ9,hmap8,hmap9,hQ9f,hQ9r⟩ :=
    returning_phase8_nine_complete_prefix Q h
  have hD : bounded D := by
    intro x hx
    apply hQ9 x
    rw [h9word]
    exact List.mem_cons_of_mem 11 (List.mem_cons_of_mem 3 hx)
  have hDf : exitCarry D 0=1 := by
    simpa only [h9word,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hQ9f
  have hDne : D≠[] := by
    intro hnil
    rw [hnil] at hDf
    change (0 : Nat)=1 at hDf
    omega
  let E := N152CarrySeparation.NeutralRunInverse.aligned X 1 0++[8]
  have htailr : exitCarry (9::X).reverse 0=0 := by
    simp only [NeutralSixteenEarlierFront.reverse_cons_exit,hXr,
      Nat.add_zero,Nat.reduceDiv]
  have h8word : Q 8=12::9::E := by
    simpa only [aligned_cons,htailr,hXr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero,List.cons_append,E] using h8fromU
  have hE : bounded E := by
    intro x hx
    apply hQ8 x
    rw [h8word]
    exact List.mem_cons_of_mem 12 (List.mem_cons_of_mem 9 hx)
  have hmap8' : PhaseEightSixteenPrefix.phase8Prefix (Q 8) 8=
      (11::3::D)++[16] := by
    simpa only [h9word] using hmap8
  obtain ⟨a,x,E',k,hE',hE'ne,h8word',hk,hfront8,hfull8,hneutral⟩ :=
    PhaseSevenTwelveOneSource.phase8_three_fronts_complete_source
      (Q 8) D 11 3 hQ8 hDne (Or.inl ⟨rfl,rfl⟩) hmap8'
  have hwords : 12::9::E=a::x::E' := h8word.symm.trans h8word'
  have ha : a=12 := ((List.cons.inj hwords).1).symm
  have hx : x=9 := ((List.cons.inj (List.cons.inj hwords).2).1).symm
  have hEt : E'=E := ((List.cons.inj (List.cons.inj hwords).2).2).symm
  subst a
  subst x
  subst E'
  have hk1 : k=1 := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hk
  subst k
  have hEr : exitCarry E.reverse 0=1 := hneutral rfl
  have h6edge := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at h6edge
  have hQ6 : bounded (Q 6) := by
    intro x hx
    exact h6edge.1 x (List.mem_append_left _ hx)
  have hZ : bounded (N152CarrySeparation.NeutralRunInverse.aligned R 1 1) := by
    intro x hx
    apply hQ6 x
    rw [h6]
    exact List.mem_cons_of_mem 7
      (List.mem_cons_of_mem 9 (List.mem_cons_of_mem 0 hx))
  obtain ⟨m,n,L,S,Y,G,hL,hS,hY,hG,hCword,hm,hn,hRword,hXword,
      hEword,hDword,hres4',hres6',hres8',hSr,hSf,hYr,hYf,hGr,hGf,
      hSne,hYne,hGne⟩ :=
    NeutralSixteenEarlierFront.neutral_phase4_six_eight_front
      C R X E D v hC hR hX hE hD hZ hv hres4 hRr hRf hXr hXf
        hres6 rfl hEr hfull8 hDr hDf
  have h3edge := h 3 (by decide)
  change Accept (leftFrame (tableFrame 3) 1 7 14)
    (Q 3++[16,16]) (Q 4++[14,14]) at h3edge
  have hQ3 : bounded (Q 3) := by
    intro x hx
    exact h3edge.1 x (List.mem_append_left _ hx)
  obtain ⟨hmap3,h3f,h3r⟩ :=
    PhaseThreeFourComplete.phase3_complete_alignment (Q 3) (Q 4) h3edge
  have hmap3' :
      N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1=v::m::n::L := by
    simpa only [hCword] using hmap3.symm.trans h4
  obtain ⟨u,w,H,hH,hHne,h3word,hfront3,hHf,hrest3⟩ :=
    NeutralSixteenEarlierFront.phase3_two_heads (Q 3) (n::L) v m
      hQ3 (by simp) h3f h3r hv hm hmap3'
  have hZ17 :
      N152CarrySeparation.NeutralRunInverse.aligned R 1 1=
        17::N152CarrySeparation.NeutralRunInverse.aligned S 0 1 := by
    simp only [hRword,aligned_cons,hSr,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero]
  refine ⟨v,m,n,L,S,Y,G,u,w,H,hL,hS,hY,hG,hH,h3word,hfront3,?_,hn,
    hmap3,h3f,h3r,hrest3,hHf,?_,?_,?_,?_,?_,hDword,hmap4,hres4',
    hmap6,hres6',hmap8,hres8',hSr,hSf,hYr,hYf,hGr,hGf,hSne,hYne,hGne,hHne⟩
  · simpa only [hCword] using h4
  · simpa only [hRword] using h5
  · simpa only [hZ17] using h6
  · simpa only [hXword] using h7
  · simpa only [hEword] using h8word
  · simpa only [hDword] using h9word

/-- The surviving B12 neutral row supplies every guard of the earlier
front theorem from the original trace. The late A/T/B witnesses and
their complete phase9--12 images remain attached to the same Q. -/
theorem returning_phase10_twelve_one_neutral_earlier_front
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14])
    (V B : List Nat)
    (htrace : PhaseTenTwelveOneTwoFourTrace Q V B)
    (hs : (Q 7).tail.headD 0=16) :
    PhaseTenTwelveOneTwoFourTrace Q V B ∧
      bounded (Q 8) ∧ bounded (Q 9) ∧
      PhaseEightSixteenPrefix.phase8Prefix (Q 8) 8=Q 9++[16] ∧
      Q 10=N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1 ∧
      exitCarry (Q 9) 1=1 ∧ exitCarry (Q 9).reverse 1=1 ∧
      ∃ A T D, bounded A ∧ A≠[] ∧ R=3::8::A ∧
        bounded T ∧ T≠[] ∧ exitCarry T 1=1 ∧
        exitCarry T.reverse 1=1 ∧
        T=PhaseTenNineElevenSource.residualImage A 8 z ∧
        Q 11=(9::11::T)++[10] ∧
        Q 12=(0::4::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)++[2] ∧
        HeadTwoFourThirdState ((Q 13).tail.tail.headD 0)
          (exitCarry (Q 13).tail.tail.tail.reverse 0)
          ((Q 14).tail.tail.headD 0)
          (exitCarry (Q 14).tail.tail.reverse 0) (B.tail.headD 0) ∧
        bounded D ∧ D≠[] ∧ D=(Q 9).tail.tail ∧
        exitCarry D 0=1 ∧ exitCarry D.reverse 1=1 ∧
        A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 ∧
        NeutralSixteenEarlierFront.NeutralEarlierTrace Q D := by
  obtain ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,r,s,A,T,D,
      hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,hD,hDne,hDid,hfront9,
      p,b,a,x,E,k,U,u,v,F,l,h9word,hE,hEne,h8word,hk,hfront8,hfull,hneutral,
      hU,hUne,h7word,hUr,hUf,h8fromU,h8f,
      hF,hFne,hUword,hl,hfirst,hsecond,hFf,hEfull,hl1,hjoint⟩ :=
    returning_phase10_twelve_one_phase7_six_fronts Q h R z hz hrow10 V B htrace
  have hu16 : u=16 := by
    simpa only [h7word,hUword,List.tail_cons,List.headD_cons] using hs
  have hc0 : exitCarry (v::F).reverse 0=0 := by
    rcases hfirst with h3|h12|h7|h18 <;> omega
  have hpb : p=11 ∧ b=3 := by
    rcases hjoint with hh|hh|hh
    · exact ⟨hh.1,hh.2.1⟩
    · omega
    · omega
  rcases hpb with ⟨rfl,rfl⟩
  have hr0 : exitCarry (Q 7).tail.tail.reverse 0=0 := by
    simpa only [h7word,hUword,List.tail_cons] using hc0
  have hports : r=3 ∧ s=8 ∧ exitCarry D 0=1 ∧
      exitCarry D.reverse 1=1 ∧
      A++[z,14]=N152CarrySeparation.NeutralRunInverse.aligned D 0 1 := by
    rcases hfront9 with hh|hh|hh
    · exact ⟨hh.1,hh.2.1,hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.2.2.2⟩
    · have he := congrArg (fun W : List Nat => W.tail.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hbad : (3 : Nat)=8 := by
        simpa only [List.tail_cons,List.headD_cons] using he
      omega
    · have he := congrArg (fun W : List Nat => W.headD 0)
        (h9word.symm.trans hh.2.2.1)
      have hbad : (11 : Nat)=15 := by
        simpa only [List.headD_cons] using he
      omega
  rcases hports with ⟨rfl,rfl,hDf,hDr,hDimage⟩
  have hnew := returning_phase7_sixteen_phase9_three_earlier_front
    Q h D h9word hDr hs hr0
  exact ⟨hold,h8,h9,hmap8,hmap9,h9f,h9r,A,T,D,
    hA,hAne,hR,hT,hTne,hTf,hTr,hTi,h11,h12,hstates,
    hD,hDne,hDid,hDf,hDr,hDimage,hnew⟩

#print axioms NeutralSixteenEarlierFront.neutral_phase4_six_eight_front
#print axioms returning_phase7_sixteen_phase9_three_earlier_front
#print axioms returning_phase10_twelve_one_neutral_earlier_front
end UniformCapLeftTailDynamics
