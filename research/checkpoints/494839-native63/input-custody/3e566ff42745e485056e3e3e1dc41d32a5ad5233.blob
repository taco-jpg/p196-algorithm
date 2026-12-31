import P196.W20ScalarT240.Terminal69SixSeventhFuturePortsAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhColumnRefinedActual

namespace W20ScalarT240.Terminal69SixSeventhFuturePorts
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
abbrev Q := Terminal69SixSeventhColumnRefined.Q
abbrev H := Terminal69SixSeventhColumnRefined.H

theorem profile_high_gate
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77) :
    (v75+J75.val)/10=1 →
      (F77 (F76 v75 J75.val) J76.val+J77.val)/10=0 := by
  intro one
  have vone : V75.val=1 := old.link75.trans one
  have ten : v77=10 := by simpa only [vone] using old.incoming.2.2.2.2.2
  have bzero := Terminal69EightSeventhSeventeenFuture.flow_ten_zero
    v77 v78 v79 z0 B77.val C78.val D79.val ten old.prior.prior.prior.selected
  have gate := old.link77.symm.trans bzero
  rw [old.image76_high vone,old.image75] at gate
  exact gate


theorem profile_late_port
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77)
    (hv : 9≤v71e ∧ v71e≤13) :
    LatePort v71e J71.val J72.val J73.val w72e t73 u74 v75 := by
  have teq : t73=phase73 v71e J71.val J72.val := by
    rw [old.image72,old.image71]
    rfl
  have ueq : u74=phase74 v71e J71.val J72.val J73.val := by
    rw [old.image73,teq]
    rfl
  have peq : v75=phase75 v71e J71.val J72.val J73.val J74.val := by
    rw [old.image74,ueq]
    rfl
  have highgate := profile_high_gate width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 old
  have agate : (t73+J73.val)/10=1 := old.link73.symm.trans old.incoming.2.1
  have gate : LateGate v71e J71.val J72.val J73.val J74.val
      J75.val J76.val J77.val := by
    unfold LateGate
    rw [←teq,←peq]
    exact ⟨old.link71,agate,highgate⟩
  have ans := late_port v71e J71 J72 J73 J74 J75 J76 J77 hv gate
  simpa only [←old.image71,←teq,←ueq,←peq] using ans



theorem profile_high_shape
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77)
    (one : V75.val=1) :
    HighLateShape v75 J75.val J76.val J77.val z76 r77 := by
  have cut : (v75+J75.val)/10=1 := old.link75.symm.trans one
  have gate := profile_high_gate width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 old cut
  have bound : v75≤18 := old.bounds.2.2.2.2.2.1
  have shape := high_late_shape v75 J75 J76 J77 bound cut gate
  rw [←old.image75,←old.image76_high one] at shape
  exact shape

structure FutureColumns
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2) : Prop where
  prior : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77
  phase71_bounds : 9≤v71e ∧ v71e≤13
  old75cut : V75.val=H rows base 75 6
  selected : LatePort v71e J71.val J72.val J73.val w72e t73 u74 v75
  phase75_values : v75∈[6,7,8,9,10,14]
  nine_port : v71e=9 →
    J71.val=1 ∧ J72.val=1 ∧ J73.val=0 ∧
      w72e=9 ∧ t73=18 ∧ u74=17 ∧ v75=14
  twelve_port : v71e=12 →
    J71.val=1 ∧ J73.val=1 ∧ w72e=5 ∧ t73=13 ∧ u74=8 ∧ v75=14
  high_shape : V75.val=1 →
    HighLateShape v75 J75.val J76.val J77.val z76 r77

theorem profile_future_columns
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (n73 u74s v75s n76 v77 v78 v79 z0 p72 : Nat)
    (A73 U74 V75 A76 B77 C78 D79 D72 C72 : Fin 2)
    (u70e v71e w72e t73 u74 v75 z76 r77 : Nat)
    (J70 J71 J72 J73 J74 J75 J76 J77 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.LateColumnProfile width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77)
    (hv : 9≤v71e ∧ v71e≤13) :
    FutureColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 := by
  have selected := profile_late_port width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 old hv
  exact {
    prior := old
    phase71_bounds := hv
    old75cut := old.prior.prior.ccut
    selected := selected
    phase75_values := late_values v71e J71.val J72.val J73.val w72e t73 u74 v75 selected
    nine_port := fun nine =>
      nine_port v71e J71.val J72.val J73.val w72e t73 u74 v75 nine selected
    twelve_port := fun twelve =>
      twelve_port v71e J71.val J72.val J73.val w72e t73 u74 v75 twelve selected
    high_shape := profile_high_shape width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 u70e v71e w72e t73 u74 v75 z76 r77 J70 J71 J72 J73 J74 J75 J76 J77 old }

private theorem early_phase71_bounds (r u v a : Nat)
    (selected : Terminal69SixSeventhColumnRefined.EarlyPort r u v a) : 9≤v ∧ v≤13 := by
  unfold Terminal69SixSeventhColumnRefined.EarlyPort at selected
  omega

structure SixFutureRefinement (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal69SixSeventhColumnRefined.SixRefinement width rows base
  late_port : LatePort ((Q rows base 71).getD 7 0)
    (H rows base 71 8) (H rows base 72 8) (H rows base 73 7)
    ((Q rows base 72).getD 7 0) ((Q rows base 73).getD 6 0)
    ((Q rows base 74).getD 6 0) ((Q rows base 75).getD 6 0)
  phase75_values : (Q rows base 75).getD 6 0∈[6,7,8,9,10,14]
  nine_port : (Q rows base 71).getD 7 0=9 →
    H rows base 71 8=1 ∧ H rows base 72 8=1 ∧ H rows base 73 7=0 ∧
      (Q rows base 72).getD 7 0=9 ∧ (Q rows base 73).getD 6 0=18 ∧
      (Q rows base 74).getD 6 0=17 ∧ (Q rows base 75).getD 6 0=14
  twelve_port : (Q rows base 71).getD 7 0=12 →
    H rows base 71 8=1 ∧ H rows base 73 7=1 ∧
      (Q rows base 72).getD 7 0=5 ∧ (Q rows base 73).getD 6 0=13 ∧
      (Q rows base 74).getD 6 0=8 ∧ (Q rows base 75).getD 6 0=14
  high_shape : H rows base 75 6=1 →
    HighLateShape ((Q rows base 75).getD 6 0)
      (H rows base 75 7) (H rows base 76 7) (H rows base 77 6)
      ((Q rows base 76).getD 6 0) ((Q rows base 77).getD 5 0)

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2)
    (n73 u74s v75s : Nat) (A73 U74 V75 : Fin 2)
    (p72 : Nat) (C72 : Fin 2)
    (p67 p68 : Nat) (K67 K68 : Fin 2)
    (p65 p66 : Nat) (K65 K66 : Fin 2) : Prop where
  prior : Terminal69SixSeventhColumnRefined.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  future_columns : (Q rows base 69).getD 6 0=6 →
    ∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,
    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,
      FutureColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        new70 new71 new72 new73 new74 new75 new76 new77
        j70 j71 j72 j73 j74 j75 j76 j77
  future : (Q rows base 69).getD 6 0=6 → SixFutureRefinement width rows base

theorem profile_original
    (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2)
    (n73 u74s v75s : Nat) (A73 U74 V75 : Fin 2)
    (p72 : Nat) (C72 : Fin 2)
    (p67 p68 : Nat) (K67 K68 : Fin 2)
    (p65 p66 : Nat) (K65 K66 : Fin 2)
    (old : Terminal69SixSeventhColumnRefined.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have future_columns : (Q rows base 69).getD 6 0=6 →
    ∃ new70 new71 new72 new73 new74 new75 new76 new77 : Nat,
    ∃ j70 j71 j72 j73 j74 j75 j76 j77 : Fin 2,
      FutureColumns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72
        A73 U74 V75 A76 B77 C78 D79 D72 C72
        new70 new71 new72 new73 new74 new75 new76 new77
        j70 j71 j72 j73 j74 j75 j76 j77 := by
    intro six
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,j70,j71,j72,j73,j74,j75,j76,j77,col⟩ := old.late_columns six
    have early := old.six_early_port six
    have actual_bounds := early_phase71_bounds
      ((Q rows base 69).getD 7 0) ((Q rows base 70).getD 7 0)
      ((Q rows base 71).getD 7 0) (H rows base 69 8) early
    have bounds : 9≤new71 ∧ new71≤13 := by
      simpa only [col.v71value] using actual_bounds
    have future := profile_future_columns width rows base n73 u74s v75s n76 v77 v78 v79 z0 p72 A73 U74 V75 A76 B77 C78 D79 D72 C72 new70 new71 new72 new73 new74 new75 new76 new77 j70 j71 j72 j73 j74 j75 j76 j77 col bounds
    exact ⟨new70,new71,new72,new73,new74,new75,new76,new77,j70,j71,j72,j73,j74,j75,j76,j77,future⟩
  have future : (Q rows base 69).getD 6 0=6 → SixFutureRefinement width rows base := by
    intro six
    obtain ⟨new70,new71,new72,new73,new74,new75,new76,new77,j70,j71,j72,j73,j74,j75,j76,j77,col⟩ := future_columns six
    have selected : LatePort ((Q rows base 71).getD 7 0) (H rows base 71 8) (H rows base 72 8) (H rows base 73 7) ((Q rows base 72).getD 7 0) ((Q rows base 73).getD 6 0) ((Q rows base 74).getD 6 0) ((Q rows base 75).getD 6 0) := by
      simpa only [col.prior.v71value,col.prior.J71cut,col.prior.J72cut,
        col.prior.J73cut,col.prior.w72value,col.prior.t73value,
        col.prior.u74value,col.prior.v75value] using col.selected
    have shape : H rows base 75 6=1 →
        HighLateShape ((Q rows base 75).getD 6 0)
          (H rows base 75 7) (H rows base 76 7) (H rows base 77 6)
          ((Q rows base 76).getD 6 0) ((Q rows base 77).getD 5 0) := by
      intro one
      have vone : V75.val=1 := col.old75cut.trans one
      have ans := col.high_shape vone
      simpa only [col.prior.v75value,col.prior.J75cut,col.prior.J76cut,
        col.prior.J77cut,col.prior.z76value,col.prior.r77value] using ans
    exact {
      prior := {
        width_nine := old.six_width_nine six
        high70one := old.six_high70_one six
        early_port := old.six_early_port six
        late_forbidden := old.six_late_forbidden six
        twelve_requires_cut := old.six_twelve_cut six
        thirteen_requires_cut := old.six_thirteen_cut six }
      late_port := selected
      phase75_values := late_values ((Q rows base 71).getD 7 0) (H rows base 71 8) (H rows base 72 8) (H rows base 73 7) ((Q rows base 72).getD 7 0) ((Q rows base 73).getD 6 0) ((Q rows base 74).getD 6 0) ((Q rows base 75).getD 6 0) selected
      nine_port := fun nine => nine_port ((Q rows base 71).getD 7 0) (H rows base 71 8) (H rows base 72 8) (H rows base 73 7) ((Q rows base 72).getD 7 0) ((Q rows base 73).getD 6 0) ((Q rows base 74).getD 6 0) ((Q rows base 75).getD 6 0) nine selected
      twelve_port := fun twelve => twelve_port ((Q rows base 71).getD 7 0) (H rows base 71 8) (H rows base 72 8) (H rows base 73 7) ((Q rows base 72).getD 7 0) ((Q rows base 73).getD 6 0) ((Q rows base 74).getD 6 0) ((Q rows base 75).getD 6 0) twelve selected
      high_shape := shape }
  exact { prior := old, future_columns := future_columns, future := future }

theorem caps_phase57_five_seventeen_four69two_seventh69_six_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
    ∃ x73 u72 : Fin 19,
    ∃ B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2,
    ∃ u74 v75 w76 r77 y78 z79 t0 p2 : Nat,
    ∃ j0 j1 j2 j3 j4 : Fin 2,
    ∃ b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
    ∃ s69 u70 v71 w72 : Nat, ∃ A69 B70 C71 D72 : Fin 2,
    ∃ z0 y1 : Nat, ∃ J0 J1 J2 J3 J4 A0 A1 : Fin 2,
    ∃ n76 v77 v78 v79 : Nat, ∃ A76 B77 C78 D79 : Fin 2,
    ∃ n73 u74s v75s : Nat, ∃ A73 U74 V75 : Fin 2,
    ∃ p72 : Nat, ∃ C72 : Fin 2,
    ∃ p67 p68 : Nat, ∃ K67 K68 : Fin 2,
    ∃ p65 p66 : Nat, ∃ K65 K66 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,old⟩ :=
    Terminal69SixSeventhColumnRefined.caps_phase57_five_seventeen_four69two_seventh69_six_columns_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_six_future_refinement
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=6 → SixFutureRefinement width rows base := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_six_future_profile width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.future

theorem caps_phase57_five_seventeen_four69two_seventh69_six_phase75_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=6 →
      (Q rows base 75).getD 6 0∈[6,7,8,9,10,14] := by
  intro six
  exact (caps_phase57_five_seventeen_four69two_seventh69_six_future_refinement
    width rows hc base hb hfive hseventeen hfifth hone htwo six).phase75_values

#print axioms profile_high_gate
#print axioms profile_late_port
#print axioms profile_high_shape
#print axioms profile_future_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_future_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_future_refinement
#print axioms caps_phase57_five_seventeen_four69two_seventh69_six_phase75_values
end W20ScalarT240.Terminal69SixSeventhFuturePorts
