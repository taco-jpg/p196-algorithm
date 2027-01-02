import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseThirtyOneHeadPhysical
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveNineNineLater

/-! The surviving phase33 head10 retains its actual phase34/35 suffix.
The terminal10 and reverse1 output select three same-source rows. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseThirtyTwoPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyThreeTenSources

def phase34AfterSecond (L : List Nat) (u : Nat) : List Nat :=
  List.zipWith (·+·) (digits L (u/10)++[4+exitCarry L (u/10)])
    (((u+exitCarry L.reverse 1)%10)::(digits L.reverse 1).reverse)

abbrev SourceRows (b c u : Nat) : Prop :=
  (b=4 ∧ c=0 ∧ u=9) ∨ (b=8 ∧ c=1 ∧ u=18) ∨
    (b=9 ∧ c=0 ∧ u=9)

abbrev OutputRows (u q v g : Nat) : Prop :=
  (u=9 ∧ q=0 ∧ v=9 ∧ g=1) ∨
    (u=9 ∧ q=1 ∧ v=10) ∨ (u=18 ∧ v=9 ∧ g=1)

private theorem scalar_output_rows
    (u q v g : Nat) (hu : u≤18) (hq : q≤1) (hg : g≤1)
    (hv : v=u%10+(u+q)/10) (hout : (v+g)/10=1) :
    (u=9 ∨ u=18) ∧ OutputRows u q v g := by
  have hv9 : 9≤v := by omega
  have hcases : u=9 ∨ u=18 := by
    by_cases hsmall : u<10
    · left
      have hm : u%10=u := Nat.mod_eq_of_lt hsmall
      rw [hm] at hv
      omega
    · right
      have hm : u%10=u-10 := by omega
      have hd : (u+q)/10=1 := by omega
      rw [hm,hd] at hv
      omega
  refine ⟨hcases,?_⟩
  rcases hcases with hu9|hu18
  · rcases (show q=0 ∨ q=1 by omega) with hq0|hq1
    · have hv' : v=9 := by
        simpa only [hu9,hq0,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hv
      exact Or.inl ⟨hu9,hq0,hv',by omega⟩
    · have hv' : v=10 := by
        simpa only [hu9,hq1,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hv
      exact Or.inr (Or.inl ⟨hu9,hq1,hv'⟩)
  · have hd : (18+q)/10=1 := by omega
    have hv' : v=9 := by
      simpa only [hu18,hd,Nat.reduceMod,Nat.reduceAdd] using hv
    exact Or.inr (Or.inr ⟨hu18,hv',by omega⟩)

private theorem scalar_source_rows
    (b c u : Nat) (hb : b≤18) (hc : c≤1)
    (hout : (b+c)/10=0)
    (hu : u=(b+1)%10+(b+c)%10) (hus : u=9 ∨ u=18) :
    SourceRows b c u := by
  have hbc : b+c<10 := by omega
  have hb9 : b≤9 := by omega
  by_cases h9 : b=9
  · have hc0 : c=0 := by omega
    have hu9 : u=9 := by
      simpa only [h9,hc0,Nat.reduceAdd,Nat.reduceMod] using hu
    exact Or.inr (Or.inr ⟨h9,hc0,hu9⟩)
  · have hb1 : b+1<10 := by omega
    have hlinear : u=2*b+1+c := by
      rw [Nat.mod_eq_of_lt hb1,Nat.mod_eq_of_lt hbc] at hu
      omega
    rcases hus with hu9|hu18
    · exact Or.inl ⟨by omega,by omega,hu9⟩
    · exact Or.inr (Or.inl ⟨by omega,by omega,hu18⟩)

abbrev TenSuffixSources (T D E : List Nat) : Prop :=
  ∃ b S u L v W,
    T=b::S ∧ bounded S ∧ S≠[] ∧
    L=N152CarrySeparation.NeutralRunInverse.aligned S ((b+1)/10) 1 ∧
    bounded L ∧ D=0::u::L ∧ E=2::v::W ∧ bounded W ∧ W≠[] ∧
    phase34AfterSecond L u=W++[10] ∧ W.length=S.length ∧
    SourceRows b (exitCarry S.reverse 1) u ∧
    OutputRows u (exitCarry L.reverse 1) v (exitCarry W.reverse 1)

/-- The second input cell is read from the same T. Complete terminal10
excludes the short b8 source, so both following suffixes are nonempty. -/
theorem phase34_ten_reverse_tail_sources
    (T D E : List Nat) (hT : bounded T) (hD : bounded D) (hE : bounded E)
    (hTr : exitCarry T.reverse 1=0)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned (10::T) 0 1)
    (hmap : phase34Prefix D=E++[10])
    (hEr : exitCarry E.tail.reverse 1=1) : TenSuffixSources T D E := by
  cases T with
  | nil =>
    simp only [List.reverse_nil,exitCarry] at hTr
    exact False.elim ((by decide : (1:Nat)≠0) hTr)
  | cons b S =>
    have hb : b≤18 := hT b List.mem_cons_self
    have hS : bounded S := by
      intro x hx
      exact hT x (List.mem_cons_of_mem b hx)
    let c := exitCarry S.reverse 1
    have hc : c≤1 := exit_bound S.reverse 1 (by decide)
      (fun x hx => hS x (List.mem_reverse.mp hx))
    have hbc : (b+c)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,c] using hTr
    let u := (b+1)%10+(b+c)%10
    let L := N152CarrySeparation.NeutralRunInverse.aligned S ((b+1)/10) 1
    have hDform : D=0::u::L := by
      rw [hDword,aligned_cons,aligned_cons]
      simp only [hTr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv,u,c,L]
    have hL : bounded L := by
      intro x hx
      apply hD x
      rw [hDform]
      exact List.mem_cons_of_mem 0 (List.mem_cons_of_mem u hx)
    have hu : u≤18 := by
      apply hD u
      rw [hDform]
      exact List.mem_cons_of_mem 0 List.mem_cons_self
    let q := exitCarry L.reverse 1
    have hq : q≤1 := exit_bound L.reverse 1 (by decide)
      (fun x hx => hL x (List.mem_reverse.mp hx))
    let r := (u+q)/10
    have hr : r≤1 := by dsimp only [r]; omega
    have htail : exitCarry (u::L).reverse 1=r := by
      simp only [List.reverse_cons,exit_append,exitCarry,q,r]
    have hwhole : exitCarry (0::u::L).reverse 1=0 := by
      rw [List.reverse_cons,exit_append]
      change (0+exitCarry (u::L).reverse 1)/10=0
      rw [htail]
      exact Nat.div_eq_of_lt (by omega)
    have hlo : digits (0::u::L) 1=1::(u%10)::digits L (u/10) := by rfl
    have helo : exitCarry (0::u::L) 1=exitCarry L (u/10) := by rfl
    have hhi : (digits (0::u::L).reverse 1).reverse=
        r::((u+q)%10)::(digits L.reverse 1).reverse := by
      have h0 := ffba_twelve_nine_nine_reverse_digits_cons 0 (u::L) 1
      have hu' := ffba_twelve_nine_nine_reverse_digits_cons u L 1
      rw [hu',htail] at h0
      have hm : (0+r)%10=r := by omega
      rw [hm] at h0
      simpa only [q] using h0
    let v := u%10+r
    let R := phase34AfterSecond L u
    have hf : phase34Prefix (0::u::L)=2::v::R := by
      simp only [phase34Prefix,hlo,helo,hhi,hwhole,Nat.reduceAdd,
        Nat.add_zero,List.cons_append,List.zipWith_cons_cons,R,v,
        phase34AfterSecond,q]
    have hcut : 2::v::R=E++[10] := by
      rw [hDform] at hmap
      exact hf.symm.trans hmap
    have hlen := congrArg (fun X : List Nat => X.length) hcut
    have hRlen : R.length=L.length+1 := by
      simp [R,phase34AfterSecond,digits_length]
    cases E with
    | nil =>
      simp only [List.length_cons,List.length_nil,List.length_append] at hlen
      omega
    | cons a E1 =>
      cases E1 with
      | nil =>
        simp only [List.length_cons,List.length_nil,List.length_append] at hlen
        omega
      | cons d W =>
        have heq : 2=a ∧ v=d ∧ R=W++[10] := by
          simpa only [List.cons_append,List.cons.injEq] using hcut
        have hEform : a::d::W=2::v::W := by rw [heq.1,heq.2.1]
        have hW : bounded W := by
          intro x hx
          exact hE x (List.mem_cons_of_mem a (List.mem_cons_of_mem d hx))
        let g := exitCarry W.reverse 1
        have hg : g≤1 := exit_bound W.reverse 1 (by decide)
          (fun x hx => hW x (List.mem_reverse.mp hx))
        have hout : (v+g)/10=1 := by
          rw [hEform] at hEr
          simpa only [List.tail_cons,List.reverse_cons,exit_append,exitCarry,g] using hEr
        obtain ⟨hucases,houtputs⟩ := scalar_output_rows u q v g hu hq hg rfl hout
        have hsource := scalar_source_rows b c u hb hc hbc rfl hucases
        have hSne : S≠[] := by
          intro hnil
          have hc1 : c=1 := by simp only [c,hnil,List.reverse_nil,exitCarry]
          rcases hsource with ⟨_,hc0,_⟩|⟨_,_,hu18⟩|⟨_,hc0,_⟩
          · omega
          · have hLnil : L=[] := by
              simp [L,hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits]
            have hRsingle : R=[14] := by
              simp [R,phase34AfterSecond,hLnil,hu18,digits,exitCarry]
            have hlast := congrArg (fun X : List Nat => X.getLastD 0) heq.2.2
            rw [hRsingle] at hlast
            simp [List.getLastD_concat] at hlast
          · omega
        have hLlen : L.length=S.length := by
          simp [L,N152CarrySeparation.NeutralRunInverse.aligned,digits_length]
        have hWlen : W.length=S.length := by
          have he := congrArg List.length heq.2.2
          simp only [List.length_append,List.length_cons,List.length_nil] at he
          omega
        have hWne : W≠[] := by
          intro hnil
          have hzero : S.length=0 := by simpa only [hnil,List.length_nil] using hWlen.symm
          exact hSne (List.length_eq_zero_iff.mp hzero)
        exact ⟨b,S,u,L,v,W,rfl,hS,hSne,rfl,hL,hDform,hEform,hW,hWne,
          heq.2.2,hWlen,hsource,houtputs⟩

abbrev Phase33TenSourceTrace (Q : Nat → List Nat) : Prop :=
  ∃ T, Q 33=10::T ∧ bounded T ∧ exitCarry T.reverse 1=0 ∧
    TenSuffixSources T (Q 34) (Q 35)

theorem phase31_trace_phase33_ten_sources
    (Q : Nat → List Nat) (htrace : PhaseThirtyOneThirtyEightTrace Q)
    (h10 : (Q 33).headD 0=10) : Phase33TenSourceTrace Q := by
  have hheads := (phase31_thirty_eight_head_states Q htrace).1
  have hports : exitCarry (Q 33).tail.reverse 1=0 ∧
      (Q 35).headD 0=2 ∧ exitCarry (Q 35).tail.reverse 1=1 := by
    rw [h10] at hheads
    simpa [PhaseThirtyThreeHeadState] using hheads
  obtain ⟨_,_,_,_,_,_,h33,hrow34,_,_,h34,hm34,h35,_⟩ := htrace
  cases hQ33 : Q 33 with
  | nil =>
    have hz : (0:Nat)=10 := by simpa only [hQ33,List.headD_nil] using h10
    omega
  | cons a T =>
    have ha : a=10 := by simpa only [hQ33,List.headD_cons] using h10
    subst a
    have hT : bounded T := by
      intro x hx
      apply h33 x
      rw [hQ33]
      exact List.mem_cons_of_mem 10 hx
    have hTr : exitCarry T.reverse 1=0 := by
      simpa only [hQ33,List.tail_cons] using hports.1
    have hDword : Q 34=N152CarrySeparation.NeutralRunInverse.aligned (10::T) 0 1 := by
      simpa only [hQ33] using hrow34
    exact ⟨T,hQ33,hT,hTr,phase34_ten_reverse_tail_sources T (Q 34) (Q 35)
      hT h34 h35 hTr hDword hm34 hports.2.2⟩

theorem returning_phase33_ten_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (h10 : (Q 33).headD 0=10) :
    PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TenSourceTrace Q := by
  have htrace := returning_phase31_thirty_eight_trace Q h
  exact ⟨htrace,phase31_trace_phase33_ten_sources Q htrace h10⟩

#print axioms phase34_ten_reverse_tail_sources
#print axioms phase31_trace_phase33_ten_sources
#print axioms returning_phase33_ten_sources
end PhaseThirtyThreeTenSources
end UniformCapLeftTailDynamics
