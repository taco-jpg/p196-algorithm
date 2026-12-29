import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentySevenTenSevenFourteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! A complete next-cell continuation after the same phase22 output6,7,7.
The two zero-image inverses reuse accepted nonnine_cell_unique; the
nine-image inverse reuses accepted neutral_cell. The true reflected
carry after a zero source cell is RETAINED, not set to zero.
SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentySevenTenSevenFourteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseTwentyTwoSixTenSevenFollowingSources

private theorem following_low_cell
    (a r : Nat) (ha : a≤18) (hr : r≤1)
    (h : a%10+(7+(a+r)/10)=7) : a=0 := by
  have hq : (a+r)/10=0 := by omega
  have hsmall : a+r<10 := by omega
  have hm : a%10=a := Nat.mod_eq_of_lt (by omega)
  omega

private theorem following_high_cell
    (a r : Nat) (ha : a≤18) (hr : r≤1)
    (h : (a+1)%10+(6+(a+r)/10)=7) :
    a=0 ∨ (a=9 ∧ r=1) := by
  have hq : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  rcases hq with hq0|hq1
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega,by omega⟩

private theorem aligned_zero_nine_high_choices
    (t q : Nat) (ht : t≤18) (hq : q≤1)
    (hquot : (t+q)/10=1) (hout : t%10+(t+q)%10=9) :
    (t=9 ∨ t=14) ∧ q=1 := by
  have hn := (neutral_cell t 0 q ht (by decide) hq).mp hout
  have htile : tile (state 0 ((t+q)/10))=14 := by
    simpa only [hquot] using (show tile (state 0 1)=14 from rfl)
  have htchoice : t=9 ∨ t=14 :=
    hn.elim (fun h => Or.inl h.1) (fun h => Or.inr (h.1.trans htile))
  refine ⟨htchoice,?_⟩
  rcases htchoice with ht9|ht14
  · subst t
    omega
  · subst t
    omega

theorem phase20_phase22_six_ten_seven_following_sources
    (W T D J : List Nat) (v : Nat)
    (hW : bounded W) (hT : bounded T) (hD : bounded D)
    (hrows : (v=3 ∧ exitCarry T.reverse 1=0) ∨
      (v=7 ∧ exitCarry T.reverse 1=1))
    (h20 : phase20Prefix W=(7::10::v::T)++[16])
    (hDword : D=aligned (7::10::v::T) 0 1)
    (h22 : phase22Prefix D=10::6::7::7::J) :
    phase20Prefix W=(7::10::v::T)++[16] ∧
    D=aligned (7::10::v::T) 0 1 ∧ phase22Prefix D=10::6::7::7::J ∧
      ∃ t U A, T=t::U ∧ bounded U ∧ bounded A ∧
        ((v=3 ∧ t=0 ∧ exitCarry U.reverse 1=0 ∧
          A=aligned U 0 1 ∧
          J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
         (v=7 ∧ t=10 ∧ exitCarry U.reverse 1=0 ∧
          A=aligned U 1 1 ∧
          J=paddedScan A 0 1 (exitCarry A.reverse 1) 4) ∨
         (v=7 ∧ t=9 ∧ exitCarry U.reverse 1=1 ∧
          A=aligned U 0 1 ∧ exitCarry A.reverse 1=1 ∧
          J=paddedScan A 1 1 0 4)) := by
  have hVr : exitCarry (v::T).reverse 1=0 := by
    rcases hrows with h3|h7
    · simp only [h3.1,List.reverse_cons,exit_append,exitCarry,h3.2,
        Nat.reduceAdd,Nat.reduceDiv]
    · simp only [h7.1,List.reverse_cons,exit_append,exitCarry,h7.2,
        Nat.reduceAdd,Nat.reduceDiv]
  have h10r : exitCarry (10::v::T).reverse 1=1 := by
    rw [List.reverse_cons,exit_append]
    change (10+exitCarry (v::T).reverse 1)/10=1
    rw [hVr]
    all_goals decide
  let S := aligned (v::T) 1 1
  have hDshape : D=15::0::S := by
    simpa only [aligned_cons,h10r,hVr,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,S] using hDword
  have hS : bounded S := by
    intro x hx
    apply hD x
    rw [hDshape]
    exact List.mem_cons_of_mem 15 (List.mem_cons_of_mem 0 hx)
  have hSr : exitCarry S.reverse 1≤1 := exit_bound S.reverse 1 (by decide)
    (fun x hx => hS x (List.mem_reverse.mp hx))
  have h0r : exitCarry (0::S).reverse 1=0 := by
    rw [List.reverse_cons,exit_append]
    change (0+exitCarry S.reverse 1)/10=0
    omega
  have hDr : exitCarry D.reverse 1=1 := by
    rw [hDshape,List.reverse_cons,exit_append]
    change (15+exitCarry (0::S).reverse 1)/10=1
    rw [h0r]
    all_goals decide
  have h22scan : paddedScan (15::0::S) 0 1 5 4=10::6::7::7::J := by
    change paddedScan D 0 1 (4+exitCarry D.reverse 1) 4=10::6::7::7::J at h22
    rw [hDr,hDshape] at h22
    exact h22
  have hSrmod : exitCarry S.reverse 1%10=exitCarry S.reverse 1 :=
    Nat.mod_eq_of_lt (by omega)
  have h22tail : paddedScan S 0 1 (exitCarry S.reverse 1) 4=7::7::J := by
    have hh := congrArg (fun L : List Nat => L.tail.tail) h22scan
    simpa only [padded_scan_cons,h0r,Nat.reduceAdd,Nat.reduceMod,
      Nat.reduceDiv,List.tail_cons,Nat.zero_add,hSrmod] using hh
  let s := (v+1)%10+(v+exitCarry T.reverse 1)%10
  let Y := aligned T 0 1
  have hvinlet : (v+1)/10=0 := by
    rcases hrows with h3|h7
    · rw [h3.1]
      all_goals decide
    · rw [h7.1]
      all_goals decide
  have hSshape : S=s::Y := by
    simpa only [hvinlet] using aligned_cons v T 1 1
  have hsrows : (v=3 ∧ s=7 ∧ exitCarry T.reverse 1=0) ∨
      (v=7 ∧ s=16 ∧ exitCarry T.reverse 1=1) := by
    rcases hrows with h3|h7
    · exact Or.inl ⟨h3.1,by
        simp only [s,h3.1,h3.2,Nat.reduceAdd,Nat.reduceMod],h3.2⟩
    · exact Or.inr ⟨h7.1,by
        simp only [s,h7.1,h7.2,Nat.reduceAdd,Nat.reduceMod],h7.2⟩
  have hY : bounded Y := by
    intro x hx
    apply hS x
    rw [hSshape]
    exact List.mem_cons_of_mem s hx
  let f := exitCarry Y.reverse 1
  have hf : f≤1 := exit_bound Y.reverse 1 (by decide)
    (fun x hx => hY x (List.mem_reverse.mp hx))
  have hSrquot : exitCarry S.reverse 1=(s+f)/10 := by
    simp only [hSshape,List.reverse_cons,exit_append,exitCarry,f]
  have h22cells :
      (s%10+(s+f)/10)::paddedScan Y (s/10) 1 ((s+f)%10) 4=7::7::J := by
    have hh := h22tail
    rw [hSrquot,hSshape,padded_scan_cons] at hh
    simpa only [Nat.add_zero,f] using hh
  have hYmap : paddedScan Y (s/10) 1 ((s+f)%10) 4=7::J :=
    (List.cons.inj h22cells).2
  have hTne : T≠[] := by
    intro hz
    rcases hsrows with h3|h7
    · have hbad : (1:Nat)=0 := by
        simpa only [hz,List.reverse_nil,exitCarry] using h3.2.2
      exact (by decide : (1:Nat)≠0) hbad
    · have hh := congrArg (fun L : List Nat => L.headD 0) hYmap
      have hbad : (12:Nat)=7 := by
        simpa only [h7.2.1,f,Y,hz,N152CarrySeparation.NeutralRunInverse.aligned,paddedScan,digits,exitCarry,
          List.reverse_nil,List.nil_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,
          Nat.reduceMod] using hh
      exact (by decide : (12:Nat)≠7) hbad
  obtain ⟨t,U,hTshape⟩ : ∃ t U, T=t::U := by
    cases T with
    | nil => exact False.elim (hTne rfl)
    | cons t U => exact ⟨t,U,rfl⟩
  subst T
  have ht : t≤18 := hT t List.mem_cons_self
  have hU : bounded U := fun x hx => hT x (List.mem_cons_of_mem t hx)
  let q := exitCarry U.reverse 1
  have hq : q≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  let a := t%10+(t+q)%10
  let A := aligned U (t/10) 1
  have hYshape : Y=a::A := by
    simpa only [Y,a,A,q,Nat.add_zero] using aligned_cons t U 0 1
  have ha : a≤18 := by
    apply hY a
    rw [hYshape]
    exact List.mem_cons_self
  have hA : bounded A := by
    intro x hx
    apply hY x
    rw [hYshape]
    exact List.mem_cons_of_mem a hx
  let r := exitCarry A.reverse 1
  have hr : r≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hfr : f=(a+r)/10 := by
    simp only [f,hYshape,List.reverse_cons,exit_append,exitCarry,r]
  have hYcells :
      ((a+s/10)%10+(s+f)%10)::
        paddedScan A ((a+s/10)/10) 1 ((a+r)%10) 4=7::J := by
    have hh := hYmap
    rw [hYshape,padded_scan_cons] at hh
    exact hh
  have hhead : (a+s/10)%10+(s+f)%10=7 := (List.cons.inj hYcells).1
  have hcut : paddedScan A ((a+s/10)/10) 1 ((a+r)%10) 4=J :=
    (List.cons.inj hYcells).2
  have hrmod : r%10=r := Nat.mod_eq_of_lt (by omega)
  refine ⟨h20,hDword,h22,t,U,A,rfl,hU,hA,?_⟩
  rcases hsrows with h3|h7
  · have hm : (7+f)%10=7+f := Nat.mod_eq_of_lt (by omega)
    have he : a%10+(7+(a+r)/10)=7 := by
      have hh := hhead
      rw [h3.2.1,hm,hfr] at hh
      simpa only [Nat.reduceDiv,Nat.add_zero] using hh
    have ha0 : a=0 := following_low_cell a r ha hr he
    have htquot : (t+q)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using h3.2.2
    have hn : a≠9 := by rw [ha0]; decide
    have hu := nonnine_cell_unique t 0 0 q 0 ht (by decide) (by decide) hq
      (by decide)
      (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using htquot)
      (by simpa only [Nat.add_zero,Nat.reduceMod] using ha0) hn
    have hAword : A=aligned U 0 1 := by
      simp only [A,hu.1,Nat.reduceDiv]
    have hJword : J=paddedScan A 0 1 r 4 := by
      simpa only [ha0,h3.2.1,Nat.reduceDiv,Nat.reduceAdd,Nat.zero_add,hrmod]
        using hcut.symm
    exact Or.inl ⟨h3.1,hu.1,hu.2,hAword,hJword⟩
  · have hm : (16+f)%10=6+f := by omega
    have he : (a+1)%10+(6+(a+r)/10)=7 := by
      have hh := hhead
      rw [h7.2.1,hm,hfr] at hh
      simpa only [Nat.reduceDiv] using hh
    have hc := following_high_cell a r ha hr he
    have htquot : (t+q)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,q] using h7.2.2
    rcases hc with ha0|⟨ha9,hr1⟩
    · have hn : a≠9 := by rw [ha0]; decide
      have hu := nonnine_cell_unique t 10 0 q 0 ht (by decide) (by decide) hq
        (by decide)
        (by simpa only [Nat.reduceAdd,Nat.reduceDiv] using htquot)
        (by simpa only [Nat.add_zero,Nat.reduceMod] using ha0) hn
      have hAword : A=aligned U 1 1 := by
        simp only [A,hu.1,Nat.reduceDiv]
      have hJword : J=paddedScan A 0 1 r 4 := by
        simpa only [ha0,h7.2.1,Nat.reduceDiv,Nat.reduceAdd,Nat.zero_add,hrmod]
          using hcut.symm
      exact Or.inr (Or.inl ⟨h7.1,hu.1,hu.2,hAword,hJword⟩)
    · have hu := aligned_zero_nine_high_choices t q ht hq htquot ha9
      rcases hu.1 with ht9|ht14
      · have hAword : A=aligned U 0 1 := by
          simp only [A,ht9,Nat.reduceDiv]
        have hJword : J=paddedScan A 1 1 0 4 := by
          simpa only [ha9,h7.2.1,hr1,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod]
            using hcut.symm
        exact Or.inr (Or.inr ⟨h7.1,ht9,hu.2,hAword,hr1,hJword⟩)
      · have hbadmap : phase20Prefix W=(7::10::7::14::U)++[16] := by
          simpa only [h7.1,ht14] using h20
        exact False.elim
          (phase20_seven_ten_seven_fourteen_reverse_impossible W U hW hU hu.2 hbadmap)

#print axioms following_low_cell
#print axioms following_high_cell
#print axioms aligned_zero_nine_high_choices
#print axioms phase20_phase22_six_ten_seven_following_sources
end PhaseTwentyTwoSixTenSevenFollowingSources
end UniformCapLeftTailDynamics
