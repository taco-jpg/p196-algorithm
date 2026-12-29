import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFiveOnePullback
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyFourThirtySixCommonSources
import Lean.PrivateName

/-! A common phase34/36 selection after the actual phase35 prefix7,5,2,11.
Both complete terminal10 and terminal4 cuts are retained. Source-only. -/
namespace UniformCapLeftTailDynamics
open N76UniformCapAccounting
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseEighteenPrefix PhaseThirtyFiveOnePullback
open PhaseThirtySixCommonInverseSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFourThirtySixCommonSources
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseThirtyFourThirtySixFifthEighteen

macro "common34_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

private theorem zero_quotient_head_le_nine (a r : Nat)
    (h : (a+r)/10=0) : a≤9 := by omega

private theorem nine_zero_target_source_scalar (a r p : Nat)
    (h : (a+r)/10=0) (hp : a%10+9=p) : a=p-9 := by
  have ha : a≤9 := zero_quotient_head_le_nine a r h
  have ham : a%10=a := Nat.mod_eq_of_lt (by omega)
  rw [ham] at hp
  omega

private theorem small_remainder_pad (p r : Nat)
    (hr : r≤1) (hp : p%10≤8) : (p+r)%10=p%10+r := by
  rw [Nat.add_mod]
  have hrm : r%10=r := Nat.mod_eq_of_lt (by omega)
  rw [hrm]
  exact Nat.mod_eq_of_lt (by omega)

private theorem first_eleven_source (m a r : Nat)
    (hm : m=2 ∨ m=11) (ha : a≤18) (hr : r≤1)
    (hcell : (a+m/10)%10+(m+(a+r)/10)%10=11) :
    ((m=2 ∧ a=9 ∧ r=0) ∨ a=18) ∧ (a+m/10)/10=a/10 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hm with rfl | rfl <;> rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hcell
  all_goals first | decide | omega

private theorem eighteen_fourteen_source (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (hcell : (a+18/10)%10+(18+(a+r)/10)%10=14) :
    (a=5 ∨ a=14) ∧ (a+18/10)/10=a/10 := by
  have has : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨
      a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨
      a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  have hrs : r=0 ∨ r=1 := by omega
  rcases hrs with rfl | rfl <;>
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hcell
  all_goals first | decide | omega

private theorem selected_fifth_source (a r b : Nat)
    (ha : a≤18) (hr : r≤1) (hq : (a+r)/10=1)
    (hb : b=9 ∨ b=18)
    (hhead : b=(a+1)%10+(a+r)%10) :
    (a=14 ∧ r=0 ∧ b=9) ∨ (a=18 ∧ r=1 ∧ b=18) := by
  have ha9 : 9≤a := by omega
  by_cases heq : a=9
  · subst a
    have hr1 : r=1 := by omega
    subst r
    simp only [Nat.reduceAdd,Nat.reduceMod] at hhead
    rcases hb with hb | hb <;> omega
  · have ha10 : 10≤a := by omega
    have hm1 : (a+1)%10=a+1-10 := by omega
    have hmr : (a+r)%10=a+r-10 := by omega
    rw [hm1,hmr] at hhead
    rcases hb with hb9 | hb18
    · exact Or.inl ⟨by omega,by omega,hb9⟩
    · exact Or.inr ⟨by omega,by omega,hb18⟩

private theorem nine_before_state_zero (r : Nat)
    (h : (9+r)%10+9/10=9+r) : r=0 := by omega

private theorem selected_small_source (t v : Nat)
    (ht : t=12 ∨ t=14 ∨ t=16)
    (hv : v=t-9 ∨ v=t) (hv9 : v≤9) : v≤7 := by
  rcases ht with rfl | rfl | rfl <;> omega

private theorem zero_reverse_small_aligned_head (a r v : Nat)
    (hr : r≤1) (hq : (a+r)/10=0)
    (hv : v=(a+1)%10+(a+r)%10) (hv7 : v≤7) : a≤3 := by
  have ha9 : a≤9 := zero_quotient_head_le_nine a r hq
  by_cases heq : a=9
  · subst a
    have hr0 : r=0 := by omega
    subst r
    simp only [Nat.reduceAdd,Nat.reduceMod] at hv
    omega
  · have ha8 : a≤8 := by omega
    have hm1 : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    have hmr : (a+r)%10=a+r := Nat.mod_eq_of_lt (by omega)
    rw [hm1,hmr] at hv
    omega

private theorem append_ten_ne_nil (T : List Nat) : T++[10]≠[] := by
  intro hh
  have hbad : T.length+1=0 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,
      Nat.zero_add] using congrArg List.length hh
  exact Nat.succ_ne_zero T.length hbad

private theorem phase34_cell_cons
    (p a : Nat) (A : List Nat)
    (hq : (a+p/10)/10=a/10) :
    phase34AfterCell p (a::A)=
      ((a+p/10)%10+(p+exitCarry (a::A).reverse 1)%10)::
        phase34AfterCell a A := by
  have hh := common34_reverse_digits_cons a A 1
  simp only [phase34AfterCell,digits,exitCarry,hh,hq,
    List.cons_append,List.zipWith_cons_cons]

private theorem right_pad_lower (x p r : Nat) : p≤x+(p+r) := by omega

/-- The complete terminal10 map prevents the singleton-source border
from being mistaken for the head of a nonempty target prefix. -/
theorem phase34_remainder_pad_target_head_lower
    (p : Nat) (G T : List Nat) (hG : bounded G)
    (hp : p%10≤8) (hTne : T≠[])
    (hmap : phase34AfterCell p G=T++[10]) :
    p%10≤T.headD 0 := by
  cases T with
  | nil => exact False.elim (hTne rfl)
  | cons t S =>
    cases G with
    | nil =>
      have hempty : ([] : List Nat)=S++[10] := by
        simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
      exact False.elim (append_ten_ne_nil S hempty.symm)
    | cons a A =>
      have hr : exitCarry (a::A).reverse 1≤1 :=
        exit_bound (a::A).reverse 1 (by decide)
          (fun x hx => hG x (List.mem_reverse.mp hx))
      have hpad := small_remainder_pad p (exitCarry (a::A).reverse 1) hr hp
      have ht : t=(a+p/10)%10+(p%10+exitCarry (a::A).reverse 1) := by
        have hh := (congrArg (fun L : List Nat => L.headD 0) hmap).symm
        simpa only [phase34AfterCell,digits,List.cons_append,
          List.zipWith_cons_cons,List.headD_cons,hpad] using hh
      have hlow := right_pad_lower ((a+p/10)%10) (p%10)
        (exitCarry (a::A).reverse 1)
      simpa only [List.headD_cons,ht] using hlow

/-- Both actual phase34 inlet arms m2/m11 force the same following
target head at least4 when the next output is14. -/
theorem phase34_eleven_fourteen_following_lower
    (m : Nat) (M T : List Nat) (hm : m=2 ∨ m=11)
    (hM : bounded M) (hTne : T≠[])
    (hmap : phase34AfterCell m M=(11::14::T)++[10]) :
    4≤T.headD 0 := by
  cases M with
  | nil =>
    have hempty : ([] : List Nat)=(14::T)++[10] := by
      simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.cons_append,List.zipWith_cons_cons,
        List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hmap
    exact False.elim (append_ten_ne_nil (14::T) hempty.symm)
  | cons a H =>
    have ha : a≤18 := hM a List.mem_cons_self
    have hH : bounded H := fun x hx => hM x (List.mem_cons_of_mem a hx)
    have hrH : exitCarry H.reverse 1≤1 :=
      exit_bound H.reverse 1 (by decide)
        (fun x hx => hH x (List.mem_reverse.mp hx))
    have hfirst : (a+m/10)%10+(m+(a+exitCarry H.reverse 1)/10)%10=11 := by
      simpa only [phase34AfterCell,digits,List.reverse_cons,exit_append,
        exitCarry,List.cons_append,List.zipWith_cons_cons,List.headD_cons]
        using congrArg (fun L : List Nat => L.headD 0) hmap
    have hfirstRows := first_eleven_source m a (exitCarry H.reverse 1)
      hm ha hrH hfirst
    have hcut : phase34AfterCell a H=(14::T)++[10] := by
      have hh := hmap
      rw [phase34_cell_cons m a H hfirstRows.2] at hh
      simpa only [List.cons_append] using (List.cons.inj hh).2
    cases H with
    | nil =>
      have hempty : ([] : List Nat)=T++[10] := by
        simpa only [phase34AfterCell,digits,exitCarry,List.reverse_nil,
          List.nil_append,List.cons_append,List.zipWith_cons_cons,
          List.zipWith_nil_left,List.tail_cons] using congrArg List.tail hcut
      exact False.elim (append_ten_ne_nil T hempty.symm)
    | cons b C =>
      have hb : b≤18 := hH b List.mem_cons_self
      have hC : bounded C := fun x hx => hH x (List.mem_cons_of_mem b hx)
      have hrC : exitCarry C.reverse 1≤1 :=
        exit_bound C.reverse 1 (by decide)
          (fun x hx => hC x (List.mem_reverse.mp hx))
      rcases hfirstRows.1 with ⟨_,ha9,hH0⟩ | ha18
      · subst a
        have hq0 : (b+exitCarry C.reverse 1)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hH0
        have hcell : b%10+9=14 := by
          simpa only [phase34AfterCell,digits,hH0,Nat.reduceDiv,
            Nat.add_zero,Nat.reduceMod,List.cons_append,
            List.zipWith_cons_cons,List.headD_cons]
            using congrArg (fun L : List Nat => L.headD 0) hcut
        have hb5 : b=5 :=
          nine_zero_target_source_scalar b (exitCarry C.reverse 1) 14 hq0 hcell
        subst b
        have htail : phase34AfterCell 5 C=T++[10] := by
          have hh := hcut
          rw [phase34_cell_cons 9 5 C (by decide)] at hh
          simpa only [List.cons_append] using (List.cons.inj hh).2
        have hlow : 5≤T.headD 0 :=
          phase34_remainder_pad_target_head_lower 5 C T hC (by decide) hTne htail
        exact Nat.le_trans (by decide : (4:Nat)≤5) hlow
      · subst a
        have hcell :
            (b+18/10)%10+(18+(b+exitCarry C.reverse 1)/10)%10=14 := by
          simpa only [phase34AfterCell,digits,List.reverse_cons,exit_append,
            exitCarry,List.cons_append,List.zipWith_cons_cons,List.headD_cons]
            using congrArg (fun L : List Nat => L.headD 0) hcut
        have hrows := eighteen_fourteen_source b (exitCarry C.reverse 1) hb hrC hcell
        have htail : phase34AfterCell b C=T++[10] := by
          have hh := hcut
          rw [phase34_cell_cons 18 b C hrows.2] at hh
          simpa only [List.cons_append] using (List.cons.inj hh).2
        have hp : b%10≤8 := by
          rcases hrows.1 with h5 | h14
          · simpa only [h5] using (show (5:Nat)%10≤8 by decide)
          · simpa only [h14] using (show (14:Nat)%10≤8 by decide)
        have hp4 : 4≤b%10 := by
          rcases hrows.1 with h5 | h14
          · simpa only [h5] using (show (4:Nat)≤5%10 by decide)
          · simpa only [h14] using (show (4:Nat)≤14%10 by decide)
        exact Nat.le_trans hp4
          (phase34_remainder_pad_target_head_lower b C T hC hp hTne htail)

/-- In the actual phase36 fifth-source9 arm, the reviewed complete
inverse fixes the same reflected suffix port to0 and the next source
to3/5/7. The aligned original suffix consequently has head at most3. -/
theorem phase36_fourteen_fifth_following_small
    (U T D : List Nat) (t : Nat) (hU : bounded U) (hT : bounded T)
    (hTr : exitCarry T.reverse 1=0)
    (hUword : U=14::10::5::3::9::aligned T 1 1)
    (ht : t=12 ∨ t=14 ∨ t=16)
    (hmap : phase18Prefix U=(8::6::6::8::12::t::D)++[4]) :
    T≠[] ∧ T.headD 0≤3 := by
  obtain ⟨a0,a1,a2,a3,b,v,R,hUfull,hR,hRne,ha0,ha1,ha2,ha3,
    hb,hv,hbi,hvi,hcut,hbefore,hfinal,hafter,hquot⟩ :=
      phase36_eight_six_six_eight_twelve_continuation_sources U D t hU ht hmap
  have hb9 : b=9 := by
    simpa only [hUword,List.tail_cons,List.headD_cons] using
      (congrArg (fun L : List Nat => L.tail.tail.tail.tail.headD 0) hUfull).symm
  have hAligned : aligned T 1 1=v::R := by
    simpa only [hUword,List.tail_cons] using
      congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail) hUfull
  have hbefore9 : (9+exitCarry (v::R).reverse 0)%10+9/10=
      9+exitCarry (v::R).reverse 0 := by
    simpa only [hb9] using hbefore
  have hvRr : exitCarry (v::R).reverse 0=0 :=
    nine_before_state_zero (exitCarry (v::R).reverse 0) hbefore9
  have hvq : (v+exitCarry R.reverse 0)/10=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hvRr
  have hv9 : v≤9 := zero_quotient_head_le_nine v (exitCarry R.reverse 0) hvq
  have hv7 : v≤7 := selected_small_source t v ht hv hv9
  cases T with
  | nil =>
    have hbad : ([] : List Nat)=v::R := hAligned
    cases hbad
  | cons k S =>
    have hS : bounded S := fun x hx => hT x (List.mem_cons_of_mem k hx)
    have hrS : exitCarry S.reverse 1≤1 :=
      exit_bound S.reverse 1 (by decide)
        (fun x hx => hS x (List.mem_reverse.mp hx))
    have hkq : (k+exitCarry S.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hTr
    have hvhead : v=(k+1)%10+(k+exitCarry S.reverse 1)%10 := by
      simpa only [aligned_cons,List.headD_cons] using
        (congrArg (fun L : List Nat => L.headD 0) hAligned).symm
    have hk3 := zero_reverse_small_aligned_head k (exitCarry S.reverse 1) v
      hrS hkq hvhead hv7
    constructor
    · intro hn
      cases hn
    · simpa only [List.headD_cons] using hk3

abbrev FifthEighteenSources (U A M D : List Nat) (m t : Nat) : Prop :=
  ∃ T, A=18::T ∧ bounded T ∧ T≠[] ∧
    exitCarry T 1=1 ∧ exitCarry T.reverse 1=1 ∧
    U=14::10::5::3::18::aligned T 1 1 ∧
    phase34AfterCell m M=(11::18::T)++[10] ∧
    phase18Prefix U=(8::6::6::8::12::t::D)++[4]

/-- The shared fifth18 selection uses both complete terminal cuts on
the same A and M. Both phase34 inlet arms are allowed throughout. -/
theorem phase34_phase36_fifth_eighteen
    (U A M D : List Nat) (m t : Nat)
    (hU : bounded U) (hA : bounded A) (hM : bounded M)
    (hm : m=2 ∨ m=11) (ht : t=12 ∨ t=14 ∨ t=16)
    (hAf : exitCarry A 1=1) (hAr : exitCarry A.reverse 1=1)
    (hUword : U=14::10::5::3::aligned A 1 1)
    (h34 : phase34AfterCell m M=(11::A)++[10])
    (h36 : phase18Prefix U=(8::6::6::8::12::t::D)++[4]) :
    FifthEighteenSources U A M D m t := by
  obtain ⟨a0,a1,a2,a3,b,v,R,hUfull,hR,hRne,ha0,ha1,ha2,ha3,
    hb,hv,hbi,hvi,hcut,hbefore,hfinal,hafter,hquot⟩ :=
      phase36_eight_six_six_eight_twelve_continuation_sources U D t hU ht h36
  have hAligned : aligned A 1 1=b::v::R := by
    simpa only [hUword,List.tail_cons] using
      congrArg (fun L : List Nat => L.tail.tail.tail.tail) hUfull
  cases A with
  | nil =>
    have hbad : ([] : List Nat)=b::v::R := hAligned
    cases hbad
  | cons a T =>
    have ha : a≤18 := hA a List.mem_cons_self
    have hT : bounded T := fun x hx => hA x (List.mem_cons_of_mem a hx)
    have hrT : exitCarry T.reverse 1≤1 :=
      exit_bound T.reverse 1 (by decide)
        (fun x hx => hT x (List.mem_reverse.mp hx))
    have hq : (a+exitCarry T.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hAr
    have hhead : b=(a+1)%10+(a+exitCarry T.reverse 1)%10 := by
      simpa only [aligned_cons,List.headD_cons] using
        (congrArg (fun L : List Nat => L.headD 0) hAligned).symm
    have hrows := selected_fifth_source a (exitCarry T.reverse 1) b
      ha hrT hq hb hhead
    rcases hrows with ⟨ha14,hTr0,hb9⟩ | ⟨ha18,hTr1,hb18⟩
    · have hU14 : U=14::10::5::3::9::aligned T 1 1 := by
        simpa only [ha14,hTr0,aligned_cons,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod] using hUword
      have hUpper := phase36_fourteen_fifth_following_small U T D t
        hU hT hTr0 hU14 ht h36
      have hLower := phase34_eleven_fourteen_following_lower m M T hm hM
        hUpper.1 (by simpa only [ha14] using h34)
      exact False.elim ((show ¬(4:Nat)≤3 by decide)
        (Nat.le_trans hLower hUpper.2))
    · have hTailAligned : aligned T 1 1=v::R := by
        simpa only [ha18,aligned_cons,List.tail_cons,
          Nat.reduceAdd,Nat.reduceDiv] using congrArg List.tail hAligned
      have hTne : T≠[] := by
        intro hn
        have hbad : ([] : List Nat)=v::R := by
          simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,
            digits,List.reverse_nil,List.zipWith_nil_left] using hTailAligned
        cases hbad
      have hTf : exitCarry T 1=1 := by
        simpa only [ha18,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hAf
      have hU18 : U=14::10::5::3::18::aligned T 1 1 := by
        simpa only [ha18,hTr1,aligned_cons,Nat.reduceAdd,
          Nat.reduceDiv,Nat.reduceMod] using hUword
      exact ⟨T,by rw [ha18],hT,hTne,hTf,hTr1,hU18,
        by simpa only [ha18] using h34,h36⟩

abbrev Phase35FifthEighteenWord (Q : Nat → List Nat) : Prop :=
  ∃ E, Q 35=7::5::2::11::18::E ∧ bounded E ∧ E≠[] ∧
    exitCarry E 1=1 ∧ exitCarry E.reverse 1=1 ∧
    Q 36=14::10::5::3::18::aligned E 1 1

abbrev Phase37FifthEighteenTrace
    (Q : Nat → List Nat) (D : List Nat) (t : Nat) : Prop :=
  ∃ K L J a m B M A,
    Q 33=12::9::K ∧ Q 34=5::0::L ∧ Q 35=7::5::J ∧
    Q 37=8::6::6::8::12::t::D ∧
    CommonOpeningSources K L J (Q 36) (t::D) ∧
    K=a::B ∧ L=m::M ∧ J=2::11::A ∧ bounded B ∧
    M=aligned B 1 1 ∧
    ((a=10 ∧ m=2 ∧ exitCarry B.reverse 1=1 ∧ exitCarry L.reverse 1=0) ∨
     (a=15 ∧ m=11 ∧ exitCarry B.reverse 1=0 ∧ exitCarry L.reverse 1=1)) ∧
    FifthEighteenSources (Q 36) A M D m t

/-- The complete original common physical producer is the first
conjunct. Its actual K/L/J/A words, both phase34 arms and both terminal
maps are retained in the new trace, with no phase12 premise. -/
theorem returning_phase37_selected_fifth_eighteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (D : List Nat) (t : Nat) (ht : t=12 ∨ t=14 ∨ t=16)
    (h37prefix : Q 37=8::6::6::8::12::t::D) :
    (Head12CompleteTrace Q ∧ Phase37CommonOpeningTrace Q (t::D)) ∧
      Phase37FifthEighteenTrace Q D t ∧ Phase35FifthEighteenWord Q := by
  have hKeep := returning_phase37_eight_six_six_eight_twelve_sources Q h
    (t::D) h37prefix
  have hSaved := hKeep.2
  obtain ⟨K,L,J,h33,h34,h35,h37,hCommon⟩ := hSaved
  have hCommonSaved := hCommon
  obtain ⟨hK,hKne,hL,hJ,hU,hKr,hKf,hJf,hJr,hLdef,h34cut,hUdef,h36cut,
    a,m,B,M,A,b,R,hKword,hLword,hJword,hB,hM,hA,hAne,hMdef,hBf,
    hArms,hAf,hAr,hResidual,hUshape,hPair,hR,hRne,hb,hbi,hcut,hstate⟩ :=
      hCommonSaved
  have hm : m=2 ∨ m=11 := by
    rcases hArms with ⟨_,hm2,_,_⟩ | ⟨_,hm11,_,_⟩
    · exact Or.inl hm2
    · exact Or.inr hm11
  have hUfull : Q 36=14::10::5::3::aligned A 1 1 := by
    rw [hPair]
    exact hUshape
  have hSelected := phase34_phase36_fifth_eighteen (Q 36) A M D m t
    hU hA hM hm ht hAf hAr hUfull hResidual h36cut
  have hWord : Phase35FifthEighteenWord Q := by
    obtain ⟨E,hA18,hE,hEne,hEf,hEr,hU18,h34full,h36full⟩ := hSelected
    refine ⟨E,?_,hE,hEne,hEf,hEr,hU18⟩
    rw [h35,hJword,hA18]
  exact ⟨hKeep,
    ⟨K,L,J,a,m,B,M,A,h33,h34,h35,h37,hCommon,hKword,hLword,hJword,
      hB,hMdef,hArms,hSelected⟩,hWord⟩

#print axioms phase34_remainder_pad_target_head_lower
#print axioms phase34_eleven_fourteen_following_lower
#print axioms phase36_fourteen_fifth_following_small
#print axioms phase34_phase36_fifth_eighteen
#print axioms returning_phase37_selected_fifth_eighteen
end PhaseThirtyFourThirtySixFifthEighteen
end UniformCapLeftTailDynamics
