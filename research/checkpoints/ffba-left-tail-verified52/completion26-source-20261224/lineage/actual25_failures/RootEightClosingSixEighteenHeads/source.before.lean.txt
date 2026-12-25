import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenHeadEdges
import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenZeroRelay
import P196.UniformCapLeftTailDynamics.RootEightClosingPrefixHead
import P196.UniformCapLeftTailDynamics.OpeningHeads

/-! The original sixth-eighteen cap couples its closing head to the
complete physical prefix chain through the phase7 moving border. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open ClosingSixEighteenPrefix ClosingSixEighteenRelay
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace ClosingSixEighteenHeads
private theorem returning_prefix_bounded
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (t : Nat) (ht : t<228) (P Z : List Nat) (hrow : Q t=P++Z) :
    bounded P := by
  have hs := h t ht
  intro x hx
  apply hs.1 x
  rw [Nat.mod_eq_of_lt ht,hrow]
  exact List.mem_append_left _ (List.mem_append_left _ hx)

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
  let R := openingPrefix P
  let B := aligned R 1 1
  let C := phase2Prefix B
  let D := aligned C 1 0
  let E := phase4Prefix D
  let V := aligned E 1 1
  ∃ S T F : List Nat, Q 227=(6::S)++[18,12,9,13,12] ∧
    bounded S ∧ bounded T ∧ bounded F ∧
    exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧ P=aligned S 0 1 ∧
    Q 1=R++[15,6,8,14,8] ∧ Q 3=C++[6,12,16,16] ∧
    Q 5=E++[9,10,10] ∧ Q 6=V++[0,2,2] ∧
    exitCarry R.tail.reverse 1=1 ∧ exitCarry C.tail.reverse 0=1 ∧
    ((R.headD 0=12 ∧ B.headD 0=6 ∧ C.headD 0=10 ∧
       D.headD 0=2 ∧ E=3::F ∧ exitCarry F.reverse 1=0 ∧ V.headD 0=7 ∧
       ((P.headD 0=8 ∧ S=4::T ∧ exitCarry T.reverse 1=0) ∨
        (P.headD 0=17 ∧ S=8::T ∧ exitCarry T.reverse 1=1))) ∨
     (R.headD 0=13 ∧ B.headD 0=8 ∧ C.headD 0=12 ∧
       D.headD 0=6 ∧ E=7::F ∧ exitCarry F.reverse 1=1 ∧ V.headD 0=16 ∧
       P.headD 0=18 ∧ S=9::T ∧ exitCarry T.reverse 1=0))
end ClosingSixEighteenHeads

theorem returning_left_root_eight_fifth_six_eighteen_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hroot : Q 0=P++[18,6,0,8,6,2]) :
    ClosingSixEighteenHeads.HeadCoupling Q P := by
  let R := openingPrefix P
  let B := aligned R 1 1
  let C := phase2Prefix B
  let D := aligned C 1 0
  let E := phase4Prefix D
  let V := aligned E 1 1
  have hp := returning_left_root_eight_fifth_six_eighteen_whole_prefix Q h P hroot
  dsimp only [SixEighteenWholePrefix] at hp
  obtain ⟨⟨S,hrow227,hSb,hSone,hSrev,hP,_,_,hPb⟩,
    hrow1,_,_,hrow2,hrow3,_,hCrev,hrow4⟩ := hp
  have hRb : bounded R := ClosingSixEighteenHeads.returning_prefix_bounded
    Q h 1 (by decide) R [15,6,8,14,8] hrow1
  have hBb : bounded B := ClosingSixEighteenHeads.returning_prefix_bounded
    Q h 2 (by decide) B [11,13,17,8,17] hrow2
  have hCb : bounded C := ClosingSixEighteenHeads.returning_prefix_bounded
    Q h 3 (by decide) C [6,12,16,16] hrow3
  have hDb : bounded D := ClosingSixEighteenHeads.returning_prefix_bounded
    Q h 4 (by decide) D [13,5,14,14] hrow4
  have h4 := h 4 (by decide)
  change Accept (leftFrame (tableFrame 4) 1 5 10)
    (Q 4++[14,14]) (Q 5++[10,10]) at h4
  rw [hrow4] at h4
  have hrow5 : Q 5=E++[9,10,10] := phase4_thirteen_five_prefix D (Q 5)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using h4)
  have hz := returning_left_root_eight_fifth_six_eighteen_zero_relay Q h P hroot
  change ZeroTenRelay Q E at hz
  dsimp only [ZeroTenRelay] at hz
  obtain ⟨hEb,_,hEr,hrow6,hVb,_,_,T7,hK,_,_,_,_⟩ := hz
  obtain ⟨F,hEF⟩ := ClosingSixEighteenHeads.zero_aligned_head E V T7
    hEb hVb rfl hEr hK
  have hFb : bounded F := by
    intro x hx
    rcases hEF with ⟨he,_,_⟩|⟨he,_,_⟩
    · exact hEb x (by rw [he]; simp [hx])
    · exact hEb x (by rw [he]; simp [hx])
  have hEheads : E.headD 0=3 ∨ E.headD 0=7 := by
    rcases hEF with ⟨he,_,_⟩|⟨he,_,_⟩
    · exact Or.inl (by simpa only [he,List.headD_cons])
    · exact Or.inr (by simpa only [he,List.headD_cons])
  have hPne : P≠[] := by
    intro hp0
    cases S with
    | nil =>
        change (0 : Nat)=1 at hSone
        omega
    | cons s A =>
        rw [aligned_cons,hp0] at hP
        contradiction
  have hPheads : P.headD 0=8 ∨ P.headD 0=17 ∨ P.headD 0=18 := by
    cases hs : P with
    | nil => exact False.elim (hPne hs)
    | cons a A =>
        have hactual : Q 0=a::(A++[18,6,0,8,6,2]) := by
          simpa only [hs,List.cons_append] using hroot
        have hh := UniformCapOpeningHeads.returning_left_root_head
          0 Q h (⟨0,by decide⟩ : Fin 3) a (A++[18,6,0,8,6,2]) hactual
        simpa only [hs,List.headD_cons] using hh
  have hopen := ClosingSixEighteenHeads.opening_head_split P hPb hPheads
  have hRheads : R.headD 0=12 ∨ R.headD 0=13 := by
    rcases hopen with ⟨_,hr⟩|⟨_,hr⟩
    · exact Or.inl hr
    · exact Or.inr hr
  have hc := ClosingSixEighteenHeads.phase2_aligned_phase4_head_chain
    B C D E hBb hCb hDb rfl rfl hCrev rfl hEheads
  have hCheads : C.headD 0=10 ∨ C.headD 0=12 := by
    rcases hc.2 with ⟨hh,_,_⟩|⟨hh,_,_⟩
    · exact Or.inl hh
    · exact Or.inr hh
  have hrbc := ClosingSixEighteenHeads.aligned_phase2_head_chain
    R B C hRb hBb rfl rfl hRheads hCheads
  obtain ⟨T,hTb,hclosing⟩ := ClosingPrefixHead.aligned_zero_one_root_head
    S P hSb hSrev hP hPheads
  change ∃ S T F : List Nat, Q 227=(6::S)++[18,12,9,13,12] ∧
    bounded S ∧ bounded T ∧ bounded F ∧
    exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧ P=aligned S 0 1 ∧
    Q 1=R++[15,6,8,14,8] ∧ Q 3=C++[6,12,16,16] ∧
    Q 5=E++[9,10,10] ∧ Q 6=V++[0,2,2] ∧
    exitCarry R.tail.reverse 1=1 ∧ exitCarry C.tail.reverse 0=1 ∧
    ((R.headD 0=12 ∧ B.headD 0=6 ∧ C.headD 0=10 ∧
       D.headD 0=2 ∧ E=3::F ∧ exitCarry F.reverse 1=0 ∧ V.headD 0=7 ∧
       ((P.headD 0=8 ∧ S=4::T ∧ exitCarry T.reverse 1=0) ∨
        (P.headD 0=17 ∧ S=8::T ∧ exitCarry T.reverse 1=1))) ∨
     (R.headD 0=13 ∧ B.headD 0=8 ∧ C.headD 0=12 ∧
       D.headD 0=6 ∧ E=7::F ∧ exitCarry F.reverse 1=1 ∧ V.headD 0=16 ∧
       P.headD 0=18 ∧ S=9::T ∧ exitCarry T.reverse 1=0))
  refine ⟨S,T,F,hrow227,hSb,hTb,hFb,hSone,hSrev,hP,hrow1,hrow3,
    hrow5,hrow6,hrbc.1,hc.1,?_⟩
  rcases hrbc.2 with ⟨hr12,hb6,hc10⟩|⟨hr13,hb8,hc12⟩
  · have hde : D.headD 0=2 ∧ E.headD 0=3 := by
      rcases hc.2 with ⟨_,hd,he⟩|⟨hc12,_,_⟩
      · exact ⟨hd,he⟩
      · omega
    have hef : E=3::F ∧ exitCarry F.reverse 1=0 ∧ V.headD 0=7 := by
      rcases hEF with hh|⟨he,_,_⟩
      · exact hh
      · have hh : E.headD 0=7 := by simp only [he,List.headD_cons]
        omega
    have hp : P.headD 0=8 ∨ P.headD 0=17 := by
      rcases hopen with ⟨hp,_⟩|⟨_,hr13⟩
      · exact hp
      · omega
    refine Or.inl ⟨hr12,hb6,hc10,hde.1,hef.1,hef.2.1,hef.2.2,?_⟩
    rcases hclosing with h8|h17|⟨h18,_,_⟩
    · exact Or.inl h8
    · exact Or.inr h17
    · omega
  · have hde : D.headD 0=6 ∧ E.headD 0=7 := by
      rcases hc.2 with ⟨hc10,_,_⟩|⟨_,hd,he⟩
      · omega
      · exact ⟨hd,he⟩
    have hef : E=7::F ∧ exitCarry F.reverse 1=1 ∧ V.headD 0=16 := by
      rcases hEF with ⟨he,_,_⟩|hh
      · have hh : E.headD 0=3 := by simp only [he,List.headD_cons]
        omega
      · exact hh
    have hp : P.headD 0=18 := by
      rcases hopen with ⟨_,hr12⟩|⟨hp,_⟩
      · omega
      · exact hp
    have hs : S=9::T ∧ exitCarry T.reverse 1=0 := by
      rcases hclosing with ⟨h8,_,_⟩|⟨h17,_,_⟩|⟨_,hS,hT⟩
      · omega
      · omega
      · exact ⟨hS,hT⟩
    exact Or.inr ⟨hr13,hb8,hc12,hde.1,hef.1,hef.2.1,hef.2.2,hp,hs.1,hs.2⟩

theorem checked_left_root_eight_fifth_six_eighteen_heads
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P : List Nat) (hroot : rowFn rows 0=P++[18,6,0,8,6,2]) :
    ClosingSixEighteenHeads.HeadCoupling (rowFn rows) P :=
  returning_left_root_eight_fifth_six_eighteen_heads
    (rowFn rows) (returning_left_of_checked 0 rows h) P hroot

#print axioms returning_left_root_eight_fifth_six_eighteen_heads
#print axioms checked_left_root_eight_fifth_six_eighteen_heads
end UniformCapLeftTailDynamics
