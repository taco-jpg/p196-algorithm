import P196.UniformCapLeftTailDynamics.RootEightPhaseTenTwoSevenPhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
import Lean.PrivateName

/-! Later restrictions on the same accepted two-seven source.
The complete phase14 terminal and actual B-tail reverse outlet remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open PhaseTenFourteenPrefix PhaseTwelvePrefix PhaseFourteenPrefix
open PhaseTenTwoSevenSource PhaseFifteenNineteenHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTenTwoSevenLateHead

macro "ffba_b10_late_first12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.first12))
macro "ffba_b10_late_second12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.second12))
macro "ffba_b10_late_third12" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.third12))
macro "ffba_b10_late_third14" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.third14))
macro "ffba_b10_late_reverse_zero_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseTwelveSixThirteenExclusion
    `UniformCapLeftTailDynamics.PhaseTwelveSixThirteenExclusion.reverse_zero_head_upper))

/-- Residual head2 would force a phase14 second cell at least10, whereas
the same actual B-tail reverse inlet1 outlet0 bounds it by9. -/
theorem phase12_two_seven_residual_head_ne_two
    (T P V W B : List Nat)
    (hT : bounded T) (hP : bounded P) (hV : bounded V) (hW : bounded W)
    (hPword : P=0::7::N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
    (hVform : V=phase12Prefix P)
    (hWform : W=N152CarrySeparation.NeutralRunInverse.aligned V 0 0)
    (hBtail : exitCarry B.tail.reverse 1=0)
    (hmap : phase14Prefix W=(11::B)++[16]) :
    T.headD 0≠2 := by
  intro ht
  cases T with
  | nil => simp at ht
  | cons t K =>
    have ht2 : t=2 := by simpa only [List.headD_cons] using ht
    subst t
    have hK : bounded K := by
      intro x hx
      exact hT x (List.mem_cons_of_mem 2 hx)
    let c := exitCarry K.reverse 1
    have hc : c≤1 := exit_bound K.reverse 1 (by decide)
      (fun x hx => hK x (List.mem_reverse.mp hx))
    let R := N152CarrySeparation.NeutralRunInverse.aligned K 0 1
    have himage : N152CarrySeparation.NeutralRunInverse.aligned (2::K) 1 1=
        (5+c)::R := by
      have hm : (2+c)%10=2+c := Nat.mod_eq_of_lt (by omega)
      have hf : (2+1)%10+(2+exitCarry K.reverse 1)%10=5+c := by
        change 3+(2+c)%10=5+c
        rw [hm]
        omega
      simp only [aligned_cons,hf,R,Nat.reduceAdd,Nat.reduceDiv]
    have hPfull : P=0::7::(5+c)::R := by simpa only [himage] using hPword
    have hR : bounded R := by
      intro x hx
      apply hP x
      rw [hPfull]
      exact List.mem_cons_of_mem 0
        (List.mem_cons_of_mem 7 (List.mem_cons_of_mem (5+c) hx))
    let e0 := exitCarry R.reverse 0
    have he0 : e0≤1 := exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
    have hRc : exitCarry ((5+c)::R).reverse 0=0 := by
      rw [List.reverse_cons,exit_append]
      change (5+c+e0)/10=0
      exact Nat.div_eq_of_lt (by omega)
    have h7r : exitCarry (7::(5+c)::R).reverse 0=0 := by
      rw [List.reverse_cons,exit_append]
      simp only [hRc,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
    have hv2 : V.headD 0=2 := by
      have hh := ffba_b10_late_first12 0 (7::(5+c)::R)
      simp only [h7r,Nat.zero_mod,Nat.zero_add,Nat.zero_div,Nat.add_zero] at hh
      simpa only [hVform,hPfull] using hh
    have hv7 : V.tail.headD 0=7 := by
      have hh := ffba_b10_late_second12 0 7 ((5+c)::R)
      simp only [h7r,Nat.reduceDiv,Nat.add_zero,Nat.zero_add,Nat.reduceMod] at hh
      simpa only [hVform,hPfull] using hh
    have hvthird : V.tail.tail.headD 0=12+c := by
      have hh := ffba_b10_late_third12 0 7 (5+c) R
      have hh' : V.tail.tail.headD 0=(5+c)%10+7 := by
        simpa only [hVform,hPfull,hRc,Nat.reduceDiv,Nat.add_zero,
          Nat.reduceMod] using hh
      have hm : (5+c)%10=5+c := Nat.mod_eq_of_lt (by omega)
      rw [hm] at hh'
      omega
    cases V with
    | nil => simp at hv2
    | cons v L =>
      have hv : v=2 := by simpa only [List.headD_cons] using hv2
      subst v
      cases L with
      | nil => simp at hv7
      | cons a Z =>
        have ha : a=7 := by
          simpa only [List.tail_cons,List.headD_cons] using hv7
        subst a
        cases Z with
        | nil =>
          simp only [List.tail_cons,List.headD_nil] at hvthird
          omega
        | cons w E =>
          have hw : w=12+c := by
            simpa only [List.tail_cons,List.headD_cons] using hvthird
          have hwlo : 12≤w := by omega
          have hwhi : w≤13 := by omega
          have hE : bounded E := by
            intro x hx
            exact hV x (List.mem_cons_of_mem 2
              (List.mem_cons_of_mem 7 (List.mem_cons_of_mem w hx)))
          let d := exitCarry E.reverse 0
          have hd : d≤1 := exit_bound E.reverse 0 (by decide)
            (fun x hx => hE x (List.mem_reverse.mp hx))
          have hwr : exitCarry (w::E).reverse 0=1 := by
            rw [List.reverse_cons,exit_append]
            change (w+d)/10=1
            omega
          have h7wr : exitCarry (7::w::E).reverse 0=0 := by
            rw [List.reverse_cons,exit_append]
            simp only [hwr,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
          let r := w%10+(w+d)%10
          let F := N152CarrySeparation.NeutralRunInverse.aligned E (w/10) 0
          have hrlo : 4≤r := by dsimp only [r]; omega
          have hrhi : r≤7 := by dsimp only [r]; omega
          have hWword : W=4::15::r::F := by
            simp only [hWform,aligned_cons,h7wr,hwr,Nat.add_zero,
              Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,r,d,F]
          have hF : bounded F := by
            intro x hx
            apply hW x
            rw [hWword]
            exact List.mem_cons_of_mem 4
              (List.mem_cons_of_mem 15 (List.mem_cons_of_mem r hx))
          let e := exitCarry F.reverse 0
          have he : e≤1 := exit_bound F.reverse 0 (by decide)
            (fun x hx => hF x (List.mem_reverse.mp hx))
          have hq0 : exitCarry (r::F).reverse 0=0 := by
            rw [List.reverse_cons,exit_append]
            change (r+e)/10=0
            exact Nat.div_eq_of_lt (by omega)
          have hBne : B.tail≠[] := by
            intro hz
            rw [hz] at hBtail
            change (1:Nat)=0 at hBtail
            omega
          have hBbound : B.tail.headD 0≤9 :=
            ffba_b10_late_reverse_zero_head B.tail 1 hBtail
          have hcat : (((11::B)++[16]).tail.tail).headD 0=B.tail.headD 0 := by
            cases B with
            | nil => simp at hBne
            | cons b C =>
              cases C with
              | nil => simp at hBne
              | cons b' C => rfl
          have hh := congrArg (fun L : List Nat => L.tail.tail.headD 0) hmap
          dsimp only at hh
          rw [hcat,hWword,ffba_b10_late_third14] at hh
          have hthird : (r+1)%10+5=B.tail.headD 0 := by
            simpa only [Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero,hq0,
              Nat.reduceMod] using hh
          have hrm : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
          rw [hrm] at hthird
          omega

private theorem zeroShift_head (A : List Nat) (z : Nat) (hAne : A≠[]) :
    (zeroShift A z).headD 0=A.headD 0%10 := by
  cases A with
  | nil => exact False.elim (hAne rfl)
  | cons a L =>
    simp only [zeroShift,digits,Nat.add_zero,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons]

end PhaseTenTwoSevenLateHead

/-- Select B once and preserve its full early/later trace. In its head10
arm the original A/T source is retained with the two necessary exclusions. -/
theorem returning_phase10_two_seven_late_source_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (R : List Nat) (z : Nat) (hz : z=5 ∨ z=14)
    (hrow10 : Q 10=R++[z,14]) :
    let V := phase12Prefix
      (N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1)
    ∃ B, PhaseTenEarlyTwoBranchTrace Q V B ∧
      (B.headD 0=10 → ∃ A T, PhaseTenTwoSevenCompleteSourceTrace Q R z A T ∧
        T.headD 0≠2 ∧ A.headD 0≠12) := by
  let P := N152CarrySeparation.NeutralRunInverse.aligned (phase10Prefix R z) 1 1
  let V := phase12Prefix P
  obtain ⟨B,htrace,hsource⟩ :=
    returning_phase10_two_early_branch_complete_sources Q h R z hz hrow10
  refine ⟨B,htrace,?_⟩
  intro hB10
  obtain ⟨A,T,hsrc⟩ := hsource hB10
  have hsrcCopy := hsrc
  rcases hsrcCopy with
    ⟨hA,hAne,hRword,hAr,hT,hTne,hThead,hTf,hTr,hTform,hrow11,hrow12full⟩
  obtain ⟨_,_,_,_,_,h12,hP,_,_⟩ :=
    returning_phase10_two_sided_prefix Q h R z hz hrow10
  have hrow12 : Q 12=P++[2] := h12
  have hPword : P=0::7::N152CarrySeparation.NeutralRunInverse.aligned T 1 1 :=
    List.append_cancel_right (hrow12.symm.trans hrow12full)
  obtain ⟨_,hrow13,_,_,_,hrow14⟩ :=
    returning_phase12_two_fourteen_prefix Q h P hrow12
  have hbase := htrace.1
  rcases hbase with ⟨hends,h16,_,_,_⟩
  rcases hends with ⟨_,_,_,hmap14,_,_⟩
  rcases h16 with ⟨_,_,hrow15,_⟩
  have hBtail : exitCarry B.tail.reverse 1=0 := by
    rcases htrace.2.1 with hr|hr
    · simp only [Prod.mk.injEq] at hr
      exact hr.2.2.2.2
    · simp only [Prod.mk.injEq] at hr
      have hB12 : B.headD 0=12 := hr.2.2.2.1
      omega
  have h13 := h 13 (by decide)
  change Accept (leftFrame (tableFrame 13) 0 4 8)
    (Q 13++[4,4]) (Q 14++[8,8]) at h13
  have hV : bounded V := by
    intro x hx
    apply h13.1 x
    rw [hrow13]
    exact List.mem_append_left _ hx
  have h14 := h 14 (by decide)
  change Accept (leftFrame (tableFrame 14) 0 8 16)
    (Q 14++[8,8]) (Q 15++[16,16]) at h14
  have hW : bounded (Q 14) := by
    intro x hx
    exact h14.1 x (List.mem_append_left _ hx)
  have hmap : phase14Prefix (Q 14)=(11::B)++[16] := by
    simpa only [hrow14,hrow15] using hmap14
  have hT2 : T.headD 0≠2 :=
    PhaseTenTwoSevenLateHead.phase12_two_seven_residual_head_ne_two
      T P V (Q 14) B hT hP hV hW hPword rfl hrow14 hBtail hmap
  have hA12 : A.headD 0≠12 := by
    intro ha
    apply hT2
    calc
      T.headD 0=A.headD 0%10 := by
        rw [hTform]
        exact PhaseTenTwoSevenLateHead.zeroShift_head A z hAne
      _=2 := by rw [ha]
  exact ⟨A,T,hsrc,hT2,hA12⟩

#print axioms PhaseTenTwoSevenLateHead.phase12_two_seven_residual_head_ne_two
#print axioms returning_phase10_two_seven_late_source_heads
end UniformCapLeftTailDynamics
