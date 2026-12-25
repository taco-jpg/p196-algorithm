import P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenHeadEdges
import P196.UniformCapLeftTailDynamics.RootEightClosingSeventeenEighteenRelay
import P196.UniformCapLeftTailDynamics.RootEightClosingPrefixHead
import P196.UniformCapLeftTailDynamics.RootEightClosingSixGeneralPrefix
import P196.UniformCapLeftTailDynamics.OpeningHeads

/-! Couple the actual Q1 and Q3 prefix heads and reverse-tail carries
to the original root and the same closing prefix of Q227. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open OpeningSixthInternal OpeningThirdInternal
open ClosingSixSeventeenOpening ClosingSeventeenEighteen
open ClosingSeventeenHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSeventeenHeads
private theorem actual_phase4_pad (D : List Nat) (hD : bounded D) :
    phase4Pad D=1+exitCarry D.reverse 0 := by
  have hb := exit_bound D.reverse 0 (by decide)
    (by simpa [bounded] using hD)
  have he : exitCarry (D++[9,5,14,14,14,14]).reverse 1=
      exitCarry D.reverse 0 := by
    simp [List.reverse_append,exitCarry]
  unfold phase4Pad
  rw [he]
  by_cases hz : exitCarry D.reverse 0=0
  · simp [hz]
  · have h1 : exitCarry D.reverse 0=1 := by omega
    simp [h1]

private theorem opening_head_split (P : List Nat) (hP : bounded P)
    (hh : P.headD 0=8 ∨ P.headD 0=17 ∨ P.headD 0=18) :
    ((P.headD 0=8 ∨ P.headD 0=17) ∧ (openingPrefix P).headD 0=12) ∨
    (P.headD 0=18 ∧ (openingPrefix P).headD 0=13) := by
  cases P with
  | nil =>
      change (0=8 ∨ 0=17 ∨ 0=18) at hh
      omega
  | cons p A =>
      let j := exitCarry A.reverse 1
      have hA : bounded A := by
        intro x hx
        exact hP x (by simp [hx])
      have hj : j≤1 :=
        exit_bound A.reverse 1 (by decide) (by simpa [bounded] using hA)
      have hrev : exitCarry (p::A).reverse 1=(p+j)/10 := by
        simp [List.reverse_cons,exit_append,exitCarry,j]
      have he : (openingPrefix (p::A)).headD 0=
          (p+1)%10+(3+(p+j)/10) := by
        change (p+1)%10+(3+exitCarry (p::A).reverse 1)=
          (p+1)%10+(3+(p+j)/10)
        rw [hrev]
      change p=8 ∨ p=17 ∨ p=18 at hh
      rcases hh with hp8|hp17|hp18
      · subst p
        have hq : (8+j)/10=0 := Nat.div_eq_of_lt (by omega)
        have hr : (openingPrefix (8::A)).headD 0=12 := by
          simpa only [hq,Nat.reduceAdd,Nat.reduceMod] using he
        exact Or.inl ⟨Or.inl rfl,hr⟩
      · subst p
        have hq : (17+j)/10=1 := by omega
        have hr : (openingPrefix (17::A)).headD 0=12 := by
          simpa only [hq,Nat.reduceAdd,Nat.reduceMod] using he
        exact Or.inl ⟨Or.inr rfl,hr⟩
      · subst p
        have hq : (18+j)/10=1 := by omega
        have hr : (openingPrefix (18::A)).headD 0=13 := by
          simpa only [hq,Nat.reduceAdd,Nat.reduceMod] using he
        exact Or.inr ⟨rfl,hr⟩

def HeadCoupling (Q : Nat → List Nat) (P : List Nat) : Prop :=
  let P0 := P++[18]
  let R := openingPrefix P0
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  let C := phase2Prefix B
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
  let E := ShiftedZeroPrefix.word D (phase4Pad D)
  ∃ S T : List Nat, Q 227=(6::S)++[18,12,9,13,12] ∧
    bounded S ∧ bounded T ∧ exitCarry S 0=0 ∧ exitCarry S.reverse 1=0 ∧
    P0=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 ∧
    Q 1=R++[14,6,8,14,8] ∧ Q 3=C++[4,12,16,16] ∧
    exitCarry R.tail.reverse 1=1 ∧ exitCarry C.tail.reverse 0=1 ∧
    ((R.headD 0=12 ∧ B.headD 0=6 ∧ C.headD 0=10 ∧
       D.headD 0=2 ∧ E.headD 0=3 ∧
       ((P0.headD 0=8 ∧ S=4::T ∧ exitCarry T.reverse 1=0) ∨
        (P0.headD 0=17 ∧ S=8::T ∧ exitCarry T.reverse 1=1))) ∨
     (R.headD 0=13 ∧ B.headD 0=8 ∧ C.headD 0=12 ∧
       D.headD 0=6 ∧ E.headD 0=7 ∧
       P0.headD 0=18 ∧ S=9::T ∧ exitCarry T.reverse 1=0))
end ClosingSeventeenHeads


theorem returning_left_root_eight_fifth_six_seventeen_eighteen_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,17,6,0,8,6,2]) :
    ClosingSeventeenHeads.HeadCoupling Q P := by
  let P0 := P++[18]
  let R := openingPrefix P0
  let B := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  let C := phase2Prefix B
  let D := N152CarrySeparation.NeutralRunInverse.aligned C 1 0
  let E := ShiftedZeroPrefix.word D (phase4Pad D)
  have ht := returning_left_root_eight_fifth_six_seventeen_eighteen_prefix
    Q h P hroot
  dsimp only [ClosingSeventeenEighteen.Trace] at ht
  obtain ⟨hrow1,_,_,_,_,_,_,_,_,hrow3,_,_,_,hCrev,
    _,_,_,_,_,_,_,_,hRb,hBb,hCb,hDb,hEb⟩ := ht
  have hr := returning_left_root_eight_fifth_six_seventeen_eighteen_relay
    Q h P hroot
  change ClosingSeventeenRelay.FifteenTenRelay Q E at hr
  dsimp only [ClosingSeventeenRelay.FifteenTenRelay] at hr
  obtain ⟨_,_,_,_,_,_,_,T7,F,_,_,_,_,hEformHeads⟩ := hr
  have hEheads : E.headD 0=3 ∨ E.headD 0=7 := by
    rcases hEformHeads with ⟨he,_,_⟩|⟨he,_,_⟩
    · exact Or.inl (by simpa only [he,List.headD_cons])
    · exact Or.inr (by simpa only [he,List.headD_cons])
  have hroot' : Q 0=P0++[17,6,0,8,6,2] := by
    simpa only [P0,List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨S,hrow227,hSb,hSzero,hSrev,hP0,_,_,hP0b⟩ :=
    returning_left_root_eight_fifth_six_closing_prefix Q h P0 17 hroot'
  change Q 227=(6::S)++[18,12,9,13,12] at hrow227
  change exitCarry S 0=0 at hSzero
  have hP0ne : P0≠[] := by simp [P0]
  have hP0heads : P0.headD 0=8 ∨ P0.headD 0=17 ∨ P0.headD 0=18 := by
    cases hs : P0 with
    | nil => exact False.elim (hP0ne hs)
    | cons a A =>
        have hactual : Q 0=a::(A++[17,6,0,8,6,2]) := by
          simpa only [hs,List.cons_append] using hroot'
        have hh := UniformCapOpeningHeads.returning_left_root_head
          0 Q h (⟨0,by decide⟩ : Fin 3) a (A++[17,6,0,8,6,2]) hactual
        simpa only [hs,List.headD_cons] using hh
  have hopen := ClosingSeventeenHeads.opening_head_split P0 hP0b hP0heads
  have hRheads : R.headD 0=12 ∨ R.headD 0=13 := by
    rcases hopen with ⟨_,hr12⟩|⟨_,hr13⟩
    · exact Or.inl hr12
    · exact Or.inr hr13
  have hEform : E=ShiftedZeroPrefix.word D (1+exitCarry D.reverse 0) := by
    change ShiftedZeroPrefix.word D (phase4Pad D)=_
    rw [ClosingSeventeenHeads.actual_phase4_pad D hDb]
  have hc := phase2_aligned_zero_head_chain B C D E
    hBb hCb hDb rfl rfl hCrev hEform hEheads
  have hCheads : C.headD 0=10 ∨ C.headD 0=12 := by
    rcases hc.2 with hh|hh
    · exact Or.inl hh.1
    · exact Or.inr hh.1
  have hrbc := aligned_phase2_head_chain R B C hRb hBb rfl rfl hRheads hCheads
  obtain ⟨T,hTb,hclosing⟩ :=
    ClosingPrefixHead.aligned_zero_one_root_head S P0 hSb hSrev hP0 hP0heads
  change ∃ S T : List Nat, Q 227=(6::S)++[18,12,9,13,12] ∧
    bounded S ∧ bounded T ∧ exitCarry S 0=0 ∧ exitCarry S.reverse 1=0 ∧
    P0=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 ∧
    Q 1=R++[14,6,8,14,8] ∧ Q 3=C++[4,12,16,16] ∧
    exitCarry R.tail.reverse 1=1 ∧ exitCarry C.tail.reverse 0=1 ∧
    ((R.headD 0=12 ∧ B.headD 0=6 ∧ C.headD 0=10 ∧
       D.headD 0=2 ∧ E.headD 0=3 ∧
       ((P0.headD 0=8 ∧ S=4::T ∧ exitCarry T.reverse 1=0) ∨
        (P0.headD 0=17 ∧ S=8::T ∧ exitCarry T.reverse 1=1))) ∨
     (R.headD 0=13 ∧ B.headD 0=8 ∧ C.headD 0=12 ∧
       D.headD 0=6 ∧ E.headD 0=7 ∧
       P0.headD 0=18 ∧ S=9::T ∧ exitCarry T.reverse 1=0))
  refine ⟨S,T,hrow227,hSb,hTb,hSzero,hSrev,hP0,hrow1,hrow3,hrbc.1,hc.1,?_⟩
  rcases hrbc.2 with ⟨hr12,hb6,hc10⟩|⟨hr13,hb8,hc12⟩
  · have hde : D.headD 0=2 ∧ E.headD 0=3 := by
      rcases hc.2 with ⟨_,hd,he⟩|⟨hc12,_,_⟩
      · exact ⟨hd,he⟩
      · exact False.elim ((by decide : (10 : Nat)≠12)
          (hc10.symm.trans hc12))
    have hp : P0.headD 0=8 ∨ P0.headD 0=17 := by
      rcases hopen with ⟨hp,_⟩|⟨_,hr13⟩
      · exact hp
      · omega
    refine Or.inl ⟨hr12,hb6,hc10,hde.1,hde.2,?_⟩
    rcases hclosing with h8|h17|⟨h18,_,_⟩
    · exact Or.inl h8
    · exact Or.inr h17
    · omega
  · have hde : D.headD 0=6 ∧ E.headD 0=7 := by
      rcases hc.2 with ⟨hc10,_,_⟩|⟨_,hd,he⟩
      · exact False.elim ((by decide : (10 : Nat)≠12)
          (hc10.symm.trans hc12))
      · exact ⟨hd,he⟩
    have hp : P0.headD 0=18 := by
      rcases hopen with ⟨_,hr12⟩|⟨hp,_⟩
      · omega
      · exact hp
    have hs : S=9::T ∧ exitCarry T.reverse 1=0 := by
      rcases hclosing with ⟨h8,_,_⟩|⟨h17,_,_⟩|⟨_,hS,hT⟩
      · omega
      · omega
      · exact ⟨hS,hT⟩
    exact Or.inr ⟨hr13,hb8,hc12,hde.1,hde.2,hp,hs.1,hs.2⟩

theorem checked_left_root_eight_fifth_six_seventeen_eighteen_heads
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,17,6,0,8,6,2]) :
    ClosingSeventeenHeads.HeadCoupling (rowFn rows) P :=
  returning_left_root_eight_fifth_six_seventeen_eighteen_heads
    (rowFn rows) (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_left_root_eight_fifth_six_seventeen_eighteen_heads
#print axioms checked_left_root_eight_fifth_six_seventeen_eighteen_heads
end UniformCapLeftTailDynamics
