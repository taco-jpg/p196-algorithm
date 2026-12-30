import P196.UniformCapGluing.RightTerminalSuffix

set_option warningAsError true

/-! Source proposal: exact full-window contradictions for fifty-three explicit
five-cell roots. This file does not claim that every actual five-cell root
belongs to this list. The finite membership/charge adapter is a separate obligation;
no third-suffix alphabet is assumed. No graph or solver certificate is introduced.
All repeated phase/word tails below share one proof declaration.
Uncompiled until strict Lean compilation and official replay are recorded. -/
namespace N76RightWidthFiveLiteral
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def phaseFrame (t : Nat) : CapFrame :=
  rightFrame (tableFrame (t%76)) (sixCarry 0 t) (sixDigit 0 t)
    (sixValue 0 ((t+1)%228))
private def collar (t : Nat) : List Nat := [sixValue 0 t,sixValue 0 t]

/-- Cancel the actual target-left border, right border and uniform collar.
The target-left border is retained at the advancing phase7. -/
private theorem force_next (R : Nat → List Nat) (h : Right228 R 0)
    (t : Nat) (ht : t<228) (A B : List Nat) (hA : R t=A)
    (hw : frameWindow (phaseFrame t) (collar t++A)=
      (phaseFrame t).targetLeft++
        ((collar ((t+1)%228)++B)++(phaseFrame t).targetRight)) :
    R ((t+1)%228)=B := by
  have he : frameWindow (phaseFrame t) (collar t++R t)=
      (phaseFrame t).targetLeft++
        ((collar ((t+1)%228)++R ((t+1)%228))++
          (phaseFrame t).targetRight) := by
    simpa only [phaseFrame,collar,List.append_assoc] using (h t ht).2.2.1
  rw [hA] at he
  have he1 := (List.append_right_inj (phaseFrame t).targetLeft).mp
    (he.symm.trans hw)
  exact (List.append_right_inj (collar ((t+1)%228))).mp
    ((List.append_left_inj (phaseFrame t).targetRight).mp he1)

private theorem exclude_8_000 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 8=[17,9,1,3,11]) : False := by
  have hw := (h 8 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 6=(([16,16]++R 9)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_7_001 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 7=[4,8,9,10,11]) : False := by
  have hnext : R 8=[17,9,1,3,11] :=
    force_next R h 7 (by decide) [4,8,9,10,11] [17,9,1,3,11] hA (by rfl)
  exact exclude_8_000 R h hnext

private theorem exclude_6_002 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 6=[1,9,16,0,17]) : False := by
  have hw := (h 6 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 9=(([4,4]++R 7)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_6_003 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 6=[2,3,12,4,7]) : False := by
  have hw := (h 6 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 8=(([4,4]++R 7)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_6_004 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 6=[2,6,12,7,13]) : False := by
  have hnext : R 7=[4,8,9,10,11] :=
    force_next R h 6 (by decide) [2,6,12,7,13] [4,8,9,10,11] hA (by rfl)
  exact exclude_7_001 R h hnext

private theorem exclude_5_005 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 5=[10,9,7,10,8]) : False := by
  have hnext : R 6=[1,9,16,0,17] :=
    force_next R h 5 (by decide) [10,9,7,10,8] [1,9,16,0,17] hA (by rfl)
  exact exclude_6_002 R h hnext

private theorem exclude_5_006 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 5=[10,9,8,12,9]) : False := by
  have hw := (h 5 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 11=(([2,2]++R 6)++[10]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_5_007 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 5=[10,11,5,12,3]) : False := by
  have hnext : R 6=[2,3,12,4,7] :=
    force_next R h 5 (by decide) [10,11,5,12,3] [2,3,12,4,7] hA (by rfl)
  exact exclude_6_003 R h hnext

private theorem exclude_5_008 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 5=[10,11,13,16,10]) : False := by
  have hw := (h 5 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 11=(([2,2]++R 6)++[10]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_5_009 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 5=[10,12,15,13,6]) : False := by
  have hnext : R 6=[2,6,12,7,13] :=
    force_next R h 5 (by decide) [10,12,15,13,6] [2,6,12,7,13] hA (by rfl)
  exact exclude_6_004 R h hnext

private theorem exclude_4_010 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,9,8,12,6]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_011 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,9,9,0,15]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_012 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,9,13,16,16]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 11=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_013 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,9,17,8,15]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_014 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,11,2,2,4]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 8=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_015 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,13,4,8,10]) : False := by
  have hnext : R 5=[10,9,8,12,9] :=
    force_next R h 4 (by decide) [5,13,4,8,10] [10,9,8,12,9] hA (by rfl)
  exact exclude_5_006 R h hnext

private theorem exclude_4_016 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,13,12,16,10]) : False := by
  have hnext : R 5=[10,9,7,10,8] :=
    force_next R h 4 (by decide) [5,13,12,16,10] [10,9,7,10,8] hA (by rfl)
  exact exclude_5_005 R h hnext

private theorem exclude_4_017 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,15,9,2,1]) : False := by
  have hnext : R 5=[10,11,5,12,3] :=
    force_next R h 4 (by decide) [5,15,9,2,1] [10,11,5,12,3] hA (by rfl)
  exact exclude_5_007 R h hnext

private theorem exclude_4_018 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[5,15,16,18,10]) : False := by
  have hnext : R 5=[10,11,13,16,10] :=
    force_next R h 4 (by decide) [5,15,16,18,10] [10,11,13,16,10] hA (by rfl)
  exact exclude_5_008 R h hnext

private theorem exclude_4_019 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[6,0,11,11,14]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 9=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_020 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,5,9,12,14]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 9=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_021 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,5,17,12,6]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_022 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,6,0,5,17]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 12=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_023 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,6,6,9,15]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_024 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,7,9,11,4]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 8=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_025 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,7,17,14,10]) : False := by
  have hnext : R 5=[10,12,15,13,6] :=
    force_next R h 4 (by decide) [14,7,17,14,10] [10,12,15,13,6] hA (by rfl)
  exact exclude_5_009 R h hnext

private theorem exclude_4_026 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,13,17,4,6]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_027 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,14,3,9,4]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 8=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_028 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,14,5,13,6]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_029 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,14,6,1,15]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_030 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,14,14,1,7]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 11=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_031 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,14,14,9,15]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 10=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_032 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,14,16,13,17]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 12=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_4_033 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 4=[14,16,7,11,4]) : False := by
  have hw := (h 4 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 8=(([10,10]++R 5)++[5]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_3_034 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,4,4,6,3]) : False := by
  have hnext : R 4=[5,9,8,12,6] :=
    force_next R h 3 (by decide) [12,4,4,6,3] [5,9,8,12,6] hA (by rfl)
  exact exclude_4_010 R h hnext

private theorem exclude_3_035 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,4,4,10,7]) : False := by
  have hnext : R 4=[5,9,9,0,15] :=
    force_next R h 3 (by decide) [12,4,4,10,7] [5,9,9,0,15] hA (by rfl)
  exact exclude_4_011 R h hnext

private theorem exclude_3_036 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,4,8,14,7]) : False := by
  have hnext : R 4=[5,9,17,8,15] :=
    force_next R h 3 (by decide) [12,4,8,14,7] [5,9,17,8,15] hA (by rfl)
  exact exclude_4_013 R h hnext

private theorem exclude_3_037 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,5,1,1,2]) : False := by
  have hnext : R 4=[5,11,2,2,4] :=
    force_next R h 3 (by decide) [12,5,1,1,2] [5,11,2,2,4] hA (by rfl)
  exact exclude_4_014 R h hnext

private theorem exclude_3_038 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,6,2,4,5]) : False := by
  have hnext : R 4=[5,13,4,8,10] :=
    force_next R h 3 (by decide) [12,6,2,4,5] [5,13,4,8,10] hA (by rfl)
  exact exclude_4_015 R h hnext

private theorem exclude_3_039 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,6,6,8,5]) : False := by
  have hnext : R 4=[5,13,12,16,10] :=
    force_next R h 3 (by decide) [12,6,6,8,5] [5,13,12,16,10] hA (by rfl)
  exact exclude_4_016 R h hnext

private theorem exclude_3_040 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,6,6,12,9]) : False := by
  have hw := (h 3 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 5=(([14,14]++R 4)++[4]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_3_041 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,6,10,16,9]) : False := by
  have hw := (h 3 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 5=(([14,14]++R 4)++[4]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_3_042 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,7,4,11,0]) : False := by
  have hnext : R 4=[5,15,9,2,1] :=
    force_next R h 3 (by decide) [12,7,4,11,0] [5,15,9,2,1] hA (by rfl)
  exact exclude_4_017 R h hnext

private theorem exclude_3_043 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,7,8,9,5]) : False := by
  have hnext : R 4=[5,15,16,18,10] :=
    force_next R h 3 (by decide) [12,7,8,9,5] [5,15,16,18,10] hA (by rfl)
  exact exclude_4_018 R h hnext

private theorem exclude_3_044 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,9,6,8,8]) : False := by
  have hnext : R 4=[5,9,13,16,16] :=
    force_next R h 3 (by decide) [12,9,6,8,8] [5,9,13,16,16] hA (by rfl)
  exact exclude_4_012 R h hnext

private theorem exclude_3_045 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[12,9,15,5,7]) : False := by
  have hnext : R 4=[6,0,11,11,14] :=
    force_next R h 3 (by decide) [12,9,15,5,7] [6,0,11,11,14] hA (by rfl)
  exact exclude_4_019 R h hnext

private theorem exclude_3_046 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,12,4,6,7]) : False := by
  have hnext : R 4=[14,5,9,12,14] :=
    force_next R h 3 (by decide) [16,12,4,6,7] [14,5,9,12,14] hA (by rfl)
  exact exclude_4_020 R h hnext

private theorem exclude_3_047 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,12,8,6,3]) : False := by
  have hnext : R 4=[14,5,17,12,6] :=
    force_next R h 3 (by decide) [16,12,8,6,3] [14,5,17,12,6] hA (by rfl)
  exact exclude_4_021 R h hnext

private theorem exclude_3_048 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,12,9,12,8]) : False := by
  have hnext : R 4=[14,6,0,5,17] :=
    force_next R h 3 (by decide) [16,12,9,12,8] [14,6,0,5,17] hA (by rfl)
  exact exclude_4_022 R h hnext

private theorem exclude_3_049 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,12,12,14,7]) : False := by
  have hnext : R 4=[14,6,6,9,15] :=
    force_next R h 3 (by decide) [16,12,12,14,7] [14,6,6,9,15] hA (by rfl)
  exact exclude_4_023 R h hnext

private theorem exclude_3_050 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,13,8,7,5]) : False := by
  have hnext : R 4=[14,7,17,14,10] :=
    force_next R h 3 (by decide) [16,13,8,7,5] [14,7,17,14,10] hA (by rfl)
  exact exclude_4_025 R h hnext

private theorem exclude_3_051 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,13,9,5,2]) : False := by
  have hnext : R 4=[14,7,9,11,4] :=
    force_next R h 3 (by decide) [16,13,9,5,2] [14,7,9,11,4] hA (by rfl)
  exact exclude_4_024 R h hnext

private theorem exclude_3_052 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,16,8,2,3]) : False := by
  have hnext : R 4=[14,13,17,4,6] :=
    force_next R h 3 (by decide) [16,16,8,2,3] [14,13,17,4,6] hA (by rfl)
  exact exclude_4_026 R h hnext

private theorem exclude_3_053 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,16,11,4,2]) : False := by
  have hnext : R 4=[14,14,3,9,4] :=
    force_next R h 3 (by decide) [16,16,11,4,2] [14,14,3,9,4] hA (by rfl)
  exact exclude_4_027 R h hnext

private theorem exclude_3_054 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,16,12,6,3]) : False := by
  have hnext : R 4=[14,14,5,13,6] :=
    force_next R h 3 (by decide) [16,16,12,6,3] [14,14,5,13,6] hA (by rfl)
  exact exclude_4_028 R h hnext

private theorem exclude_3_055 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,16,12,10,7]) : False := by
  have hnext : R 4=[14,14,6,1,15] :=
    force_next R h 3 (by decide) [16,16,12,10,7] [14,14,6,1,15] hA (by rfl)
  exact exclude_4_029 R h hnext

private theorem exclude_3_056 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,16,16,10,3]) : False := by
  have hnext : R 4=[14,14,14,1,7] :=
    force_next R h 3 (by decide) [16,16,16,10,3] [14,14,14,1,7] hA (by rfl)
  exact exclude_4_030 R h hnext

private theorem exclude_3_057 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,16,16,14,7]) : False := by
  have hnext : R 4=[14,14,14,9,15] :=
    force_next R h 3 (by decide) [16,16,16,14,7] [14,14,14,9,15] hA (by rfl)
  exact exclude_4_031 R h hnext

private theorem exclude_3_058 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,16,17,16,8]) : False := by
  have hnext : R 4=[14,14,16,13,17] :=
    force_next R h 3 (by decide) [16,16,17,16,8] [14,14,16,13,17] hA (by rfl)
  exact exclude_4_032 R h hnext

private theorem exclude_3_059 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 3=[16,17,13,5,2]) : False := by
  have hnext : R 4=[14,16,7,11,4] :=
    force_next R h 3 (by decide) [16,17,13,5,2] [14,16,7,11,4] hA (by rfl)
  exact exclude_4_033 R h hnext

private theorem exclude_2_060 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[4,0,4,6,10]) : False := by
  have hnext : R 3=[12,4,4,10,7] :=
    force_next R h 2 (by decide) [4,0,4,6,10] [12,4,4,10,7] hA (by rfl)
  exact exclude_3_035 R h hnext

private theorem exclude_2_061 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[4,1,0,1,10]) : False := by
  have hnext : R 3=[12,5,1,1,2] :=
    force_next R h 2 (by decide) [4,1,0,1,10] [12,5,1,1,2] hA (by rfl)
  exact exclude_3_037 R h hnext

private theorem exclude_2_062 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[4,2,4,4,10]) : False := by
  have hnext : R 3=[12,6,6,8,5] :=
    force_next R h 2 (by decide) [4,2,4,4,10] [12,6,6,8,5] hA (by rfl)
  exact exclude_3_039 R h hnext

private theorem exclude_2_063 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[4,2,8,8,10]) : False := by
  have hnext : R 3=[12,6,10,16,9] :=
    force_next R h 2 (by decide) [4,2,8,8,10] [12,6,10,16,9] hA (by rfl)
  exact exclude_3_041 R h hnext

private theorem exclude_2_064 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[4,11,0,13,10]) : False := by
  have hnext : R 3=[12,6,2,4,5] :=
    force_next R h 2 (by decide) [4,11,0,13,10] [12,6,2,4,5] hA (by rfl)
  exact exclude_3_038 R h hnext

private theorem exclude_2_065 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[4,11,4,17,10]) : False := by
  have hnext : R 3=[12,6,6,12,9] :=
    force_next R h 2 (by decide) [4,11,4,17,10] [12,6,6,12,9] hA (by rfl)
  exact exclude_3_040 R h hnext

private theorem exclude_2_066 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,3,9,2,11]) : False := by
  have hw := (h 2 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 3=(([16,16]++R 3)++[2]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_2_067 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,4,14,16,10]) : False := by
  have hnext : R 3=[16,12,9,12,8] :=
    force_next R h 2 (by decide) [8,4,14,16,10] [16,12,9,12,8] hA (by rfl)
  exact exclude_3_048 R h hnext

private theorem exclude_2_068 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,5,9,0,11]) : False := by
  have hw := (h 2 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 3=(([16,16]++R 3)++[2]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_2_069 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,8,3,2,11]) : False := by
  have hw := (h 2 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 3=(([16,16]++R 3)++[2]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_2_070 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,8,4,2,10]) : False := by
  have hnext : R 3=[16,16,12,6,3] :=
    force_next R h 2 (by decide) [8,8,4,2,10] [16,16,12,6,3] hA (by rfl)
  exact exclude_3_054 R h hnext

private theorem exclude_2_071 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,8,8,6,10]) : False := by
  have hnext : R 3=[16,16,16,14,7] :=
    force_next R h 2 (by decide) [8,8,8,6,10] [16,16,16,14,7] hA (by rfl)
  exact exclude_3_057 R h hnext

private theorem exclude_2_072 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,8,12,10,10]) : False := by
  have hnext : R 3=[16,16,11,4,2] :=
    force_next R h 2 (by decide) [8,8,12,10,10] [16,16,11,4,2] hA (by rfl)
  exact exclude_3_053 R h hnext

private theorem exclude_2_073 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,8,18,16,10]) : False := by
  have hnext : R 3=[16,16,17,16,8] :=
    force_next R h 2 (by decide) [8,8,18,16,10] [16,16,17,16,8] hA (by rfl)
  exact exclude_3_058 R h hnext

private theorem exclude_2_074 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,9,3,1,11]) : False := by
  have hw := (h 2 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 3=(([16,16]++R 3)++[2]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_2_075 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,9,4,1,10]) : False := by
  have hnext : R 3=[16,17,13,5,2] :=
    force_next R h 2 (by decide) [8,9,4,1,10] [16,17,13,5,2] hA (by rfl)
  exact exclude_3_059 R h hnext

private theorem exclude_2_076 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,13,0,15,10]) : False := by
  have hnext : R 3=[16,12,4,6,7] :=
    force_next R h 2 (by decide) [8,13,0,15,10] [16,12,4,6,7] hA (by rfl)
  exact exclude_3_046 R h hnext

private theorem exclude_2_077 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,14,12,4,10]) : False := by
  have hnext : R 3=[16,13,8,7,5] :=
    force_next R h 2 (by decide) [8,14,12,4,10] [16,13,8,7,5] hA (by rfl)
  exact exclude_3_050 R h hnext

private theorem exclude_2_078 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,17,0,11,10]) : False := by
  have hnext : R 3=[16,16,8,2,3] :=
    force_next R h 2 (by decide) [8,17,0,11,10] [16,16,8,2,3] hA (by rfl)
  exact exclude_3_052 R h hnext

private theorem exclude_2_079 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,17,4,15,10]) : False := by
  have hnext : R 3=[16,16,12,10,7] :=
    force_next R h 2 (by decide) [8,17,4,15,10] [16,16,12,10,7] hA (by rfl)
  exact exclude_3_055 R h hnext

private theorem exclude_2_080 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[8,17,8,9,11]) : False := by
  have hw := (h 2 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 3=(([16,16]++R 3)++[2]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_2_081 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[13,0,13,2,10]) : False := by
  have hnext : R 3=[12,4,4,6,3] :=
    force_next R h 2 (by decide) [13,0,13,2,10] [12,4,4,6,3] hA (by rfl)
  exact exclude_3_034 R h hnext

private theorem exclude_2_082 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[13,0,17,6,10]) : False := by
  have hnext : R 3=[12,4,8,14,7] :=
    force_next R h 2 (by decide) [13,0,17,6,10] [12,4,8,14,7] hA (by rfl)
  exact exclude_3_036 R h hnext

private theorem exclude_2_083 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[13,3,1,9,10]) : False := by
  have hnext : R 3=[12,7,4,11,0] :=
    force_next R h 2 (by decide) [13,3,1,9,10] [12,7,4,11,0] hA (by rfl)
  exact exclude_3_042 R h hnext

private theorem exclude_2_084 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[13,3,5,13,10]) : False := by
  have hnext : R 3=[12,7,8,9,5] :=
    force_next R h 2 (by decide) [13,3,5,13,10] [12,7,8,9,5] hA (by rfl)
  exact exclude_3_043 R h hnext

private theorem exclude_2_085 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[13,5,1,7,10]) : False := by
  have hnext : R 3=[12,9,6,8,8] :=
    force_next R h 2 (by decide) [13,5,1,7,10] [12,9,6,8,8] hA (by rfl)
  exact exclude_3_044 R h hnext

private theorem exclude_2_086 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[13,5,9,15,10]) : False := by
  have hnext : R 3=[12,9,15,5,7] :=
    force_next R h 2 (by decide) [13,5,9,15,10] [12,9,15,5,7] hA (by rfl)
  exact exclude_3_045 R h hnext

private theorem exclude_2_087 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[17,4,12,2,11]) : False := by
  have hw := (h 2 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 3=(([16,16]++R 3)++[2]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_2_088 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[17,4,13,2,10]) : False := by
  have hnext : R 3=[16,12,8,6,3] :=
    force_next R h 2 (by decide) [17,4,13,2,10] [16,12,8,6,3] hA (by rfl)
  exact exclude_3_047 R h hnext

private theorem exclude_2_089 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[17,4,17,6,10]) : False := by
  have hnext : R 3=[16,12,12,14,7] :=
    force_next R h 2 (by decide) [17,4,17,6,10] [16,12,12,14,7] hA (by rfl)
  exact exclude_3_049 R h hnext

private theorem exclude_2_090 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[17,5,12,1,11]) : False := by
  have hw := (h 2 (by decide)).2.2.1
  rw [hA] at hw
  have he := congrArg (fun W : List Nat => W.getLastD 0) hw
  change 3=(([16,16]++R 3)++[2]).getLastD 0 at he
  rw [List.getLastD_concat] at he
  omega

private theorem exclude_2_091 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[17,5,13,1,10]) : False := by
  have hnext : R 3=[16,13,9,5,2] :=
    force_next R h 2 (by decide) [17,5,13,1,10] [16,13,9,5,2] hA (by rfl)
  exact exclude_3_051 R h hnext

private theorem exclude_2_092 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 2=[17,8,17,2,10]) : False := by
  have hnext : R 3=[16,16,16,10,3] :=
    force_next R h 2 (by decide) [17,8,17,2,10] [16,16,16,10,3] hA (by rfl)
  exact exclude_3_056 R h hnext

private theorem exclude_1_093 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[2,0,2,3,5]) : False := by
  have hnext : R 2=[4,0,4,6,10] :=
    force_next R h 1 (by decide) [2,0,2,3,5] [4,0,4,6,10] hA (by rfl)
  exact exclude_2_060 R h hnext

private theorem exclude_1_094 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[2,0,10,0,5]) : False := by
  have hnext : R 2=[4,1,0,1,10] :=
    force_next R h 1 (by decide) [2,0,10,0,5] [4,1,0,1,10] hA (by rfl)
  exact exclude_2_061 R h hnext

private theorem exclude_1_095 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[2,1,2,2,5]) : False := by
  have hnext : R 2=[4,2,4,4,10] :=
    force_next R h 1 (by decide) [2,1,2,2,5] [4,2,4,4,10] hA (by rfl)
  exact exclude_2_062 R h hnext

private theorem exclude_1_096 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[2,1,4,4,5]) : False := by
  have hnext : R 2=[4,2,8,8,10] :=
    force_next R h 1 (by decide) [2,1,4,4,5] [4,2,8,8,10] hA (by rfl)
  exact exclude_2_063 R h hnext

private theorem exclude_1_097 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[2,5,10,6,5]) : False := by
  have hnext : R 2=[4,11,0,13,10] :=
    force_next R h 1 (by decide) [2,5,10,6,5] [4,11,0,13,10] hA (by rfl)
  exact exclude_2_064 R h hnext

private theorem exclude_1_098 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[2,5,12,8,5]) : False := by
  have hnext : R 2=[4,11,4,17,10] :=
    force_next R h 1 (by decide) [2,5,12,8,5] [4,11,4,17,10] hA (by rfl)
  exact exclude_2_065 R h hnext

private theorem exclude_1_099 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,1,9,11,5]) : False := by
  have hnext : R 2=[8,3,9,2,11] :=
    force_next R h 1 (by decide) [4,1,9,11,5] [8,3,9,2,11] hA (by rfl)
  exact exclude_2_066 R h hnext

private theorem exclude_1_100 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,2,7,8,5]) : False := by
  have hnext : R 2=[8,4,14,16,10] :=
    force_next R h 1 (by decide) [4,2,7,8,5] [8,4,14,16,10] hA (by rfl)
  exact exclude_2_067 R h hnext

private theorem exclude_1_101 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,2,9,10,5]) : False := by
  have hnext : R 2=[8,5,9,0,11] :=
    force_next R h 1 (by decide) [4,2,9,10,5] [8,5,9,0,11] hA (by rfl)
  exact exclude_2_068 R h hnext

private theorem exclude_1_102 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,4,1,11,5]) : False := by
  have hnext : R 2=[8,8,3,2,11] :=
    force_next R h 1 (by decide) [4,4,1,11,5] [8,8,3,2,11] hA (by rfl)
  exact exclude_2_069 R h hnext

private theorem exclude_1_103 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,4,2,1,5]) : False := by
  have hnext : R 2=[8,8,4,2,10] :=
    force_next R h 1 (by decide) [4,4,2,1,5] [8,8,4,2,10] hA (by rfl)
  exact exclude_2_070 R h hnext

private theorem exclude_1_104 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,4,4,3,5]) : False := by
  have hnext : R 2=[8,8,8,6,10] :=
    force_next R h 1 (by decide) [4,4,4,3,5] [8,8,8,6,10] hA (by rfl)
  exact exclude_2_071 R h hnext

private theorem exclude_1_105 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,4,6,5,5]) : False := by
  have hnext : R 2=[8,8,12,10,10] :=
    force_next R h 1 (by decide) [4,4,6,5,5] [8,8,12,10,10] hA (by rfl)
  exact exclude_2_072 R h hnext

private theorem exclude_1_106 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,4,9,8,5]) : False := by
  have hnext : R 2=[8,8,18,16,10] :=
    force_next R h 1 (by decide) [4,4,9,8,5] [8,8,18,16,10] hA (by rfl)
  exact exclude_2_073 R h hnext

private theorem exclude_1_107 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,4,11,10,5]) : False := by
  have hnext : R 2=[8,9,3,1,11] :=
    force_next R h 1 (by decide) [4,4,11,10,5] [8,9,3,1,11] hA (by rfl)
  exact exclude_2_074 R h hnext

private theorem exclude_1_108 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,4,12,0,5]) : False := by
  have hnext : R 2=[8,9,4,1,10] :=
    force_next R h 1 (by decide) [4,4,12,0,5] [8,9,4,1,10] hA (by rfl)
  exact exclude_2_075 R h hnext

private theorem exclude_1_109 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,6,10,7,5]) : False := by
  have hnext : R 2=[8,13,0,15,10] :=
    force_next R h 1 (by decide) [4,6,10,7,5] [8,13,0,15,10] hA (by rfl)
  exact exclude_2_076 R h hnext

private theorem exclude_1_110 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,7,6,2,5]) : False := by
  have hnext : R 2=[8,14,12,4,10] :=
    force_next R h 1 (by decide) [4,7,6,2,5] [8,14,12,4,10] hA (by rfl)
  exact exclude_2_077 R h hnext

private theorem exclude_1_111 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,8,10,5,5]) : False := by
  have hnext : R 2=[8,17,0,11,10] :=
    force_next R h 1 (by decide) [4,8,10,5,5] [8,17,0,11,10] hA (by rfl)
  exact exclude_2_078 R h hnext

private theorem exclude_1_112 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,8,12,7,5]) : False := by
  have hnext : R 2=[8,17,4,15,10] :=
    force_next R h 1 (by decide) [4,8,12,7,5] [8,17,4,15,10] hA (by rfl)
  exact exclude_2_079 R h hnext

private theorem exclude_1_113 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[4,8,14,9,5]) : False := by
  have hnext : R 2=[8,17,8,9,11] :=
    force_next R h 1 (by decide) [4,8,14,9,5] [8,17,8,9,11] hA (by rfl)
  exact exclude_2_080 R h hnext

private theorem exclude_1_114 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[6,10,6,1,5]) : False := by
  have hnext : R 2=[13,0,13,2,10] :=
    force_next R h 1 (by decide) [6,10,6,1,5] [13,0,13,2,10] hA (by rfl)
  exact exclude_2_081 R h hnext

private theorem exclude_1_115 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[6,10,8,3,5]) : False := by
  have hnext : R 2=[13,0,17,6,10] :=
    force_next R h 1 (by decide) [6,10,8,3,5] [13,0,17,6,10] hA (by rfl)
  exact exclude_2_082 R h hnext

private theorem exclude_1_116 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[6,11,10,4,5]) : False := by
  have hnext : R 2=[13,3,1,9,10] :=
    force_next R h 1 (by decide) [6,11,10,4,5] [13,3,1,9,10] hA (by rfl)
  exact exclude_2_083 R h hnext

private theorem exclude_1_117 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[6,11,12,6,5]) : False := by
  have hnext : R 2=[13,3,5,13,10] :=
    force_next R h 1 (by decide) [6,11,12,6,5] [13,3,5,13,10] hA (by rfl)
  exact exclude_2_084 R h hnext

private theorem exclude_1_118 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[6,12,10,3,5]) : False := by
  have hnext : R 2=[13,5,1,7,10] :=
    force_next R h 1 (by decide) [6,12,10,3,5] [13,5,1,7,10] hA (by rfl)
  exact exclude_2_085 R h hnext

private theorem exclude_1_119 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[6,12,14,7,5]) : False := by
  have hnext : R 2=[13,5,9,15,10] :=
    force_next R h 1 (by decide) [6,12,14,7,5] [13,5,9,15,10] hA (by rfl)
  exact exclude_2_086 R h hnext

private theorem exclude_1_120 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[8,12,5,11,5]) : False := by
  have hnext : R 2=[17,4,12,2,11] :=
    force_next R h 1 (by decide) [8,12,5,11,5] [17,4,12,2,11] hA (by rfl)
  exact exclude_2_087 R h hnext

private theorem exclude_1_121 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[8,12,6,1,5]) : False := by
  have hnext : R 2=[17,4,13,2,10] :=
    force_next R h 1 (by decide) [8,12,6,1,5] [17,4,13,2,10] hA (by rfl)
  exact exclude_2_088 R h hnext

private theorem exclude_1_122 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[8,12,8,3,5]) : False := by
  have hnext : R 2=[17,4,17,6,10] :=
    force_next R h 1 (by decide) [8,12,8,3,5] [17,4,17,6,10] hA (by rfl)
  exact exclude_2_089 R h hnext

private theorem exclude_1_123 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[8,12,15,10,5]) : False := by
  have hnext : R 2=[17,5,12,1,11] :=
    force_next R h 1 (by decide) [8,12,15,10,5] [17,5,12,1,11] hA (by rfl)
  exact exclude_2_090 R h hnext

private theorem exclude_1_124 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[8,12,16,0,5]) : False := by
  have hnext : R 2=[17,5,13,1,10] :=
    force_next R h 1 (by decide) [8,12,16,0,5] [17,5,13,1,10] hA (by rfl)
  exact exclude_2_091 R h hnext

private theorem exclude_1_125 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 1=[8,14,8,1,5]) : False := by
  have hnext : R 2=[17,8,17,2,10] :=
    force_next R h 1 (by decide) [8,14,8,1,5] [17,8,17,2,10] hA (by rfl)
  exact exclude_2_092 R h hnext

private theorem exclude_0_126 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[0,0,9,10,4]) : False := by
  have hnext : R 1=[2,0,10,0,5] :=
    force_next R h 0 (by decide) [0,0,9,10,4] [2,0,10,0,5] hA (by rfl)
  exact exclude_1_094 R h hnext

private theorem exclude_0_127 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[0,0,11,1,4]) : False := by
  have hnext : R 1=[2,0,2,3,5] :=
    force_next R h 0 (by decide) [0,0,11,1,4] [2,0,2,3,5] hA (by rfl)
  exact exclude_1_093 R h hnext

private theorem exclude_0_128 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[0,1,1,1,4]) : False := by
  have hnext : R 1=[2,1,2,2,5] :=
    force_next R h 0 (by decide) [0,1,1,1,4] [2,1,2,2,5] hA (by rfl)
  exact exclude_1_095 R h hnext

private theorem exclude_0_129 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[0,1,10,10,4]) : False := by
  have hnext : R 1=[2,1,2,2,5] :=
    force_next R h 0 (by decide) [0,1,10,10,4] [2,1,2,2,5] hA (by rfl)
  exact exclude_1_095 R h hnext

private theorem exclude_0_130 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[0,1,12,1,4]) : False := by
  have hnext : R 1=[2,1,4,4,5] :=
    force_next R h 0 (by decide) [0,1,12,1,4] [2,1,4,4,5] hA (by rfl)
  exact exclude_1_096 R h hnext

private theorem exclude_0_131 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[0,5,5,1,4]) : False := by
  have hnext : R 1=[2,5,10,6,5] :=
    force_next R h 0 (by decide) [0,5,5,1,4] [2,5,10,6,5] hA (by rfl)
  exact exclude_1_097 R h hnext

private theorem exclude_0_132 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[0,5,14,10,4]) : False := by
  have hnext : R 1=[2,5,10,6,5] :=
    force_next R h 0 (by decide) [0,5,14,10,4] [2,5,10,6,5] hA (by rfl)
  exact exclude_1_097 R h hnext

private theorem exclude_0_133 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[0,5,16,1,4]) : False := by
  have hnext : R 1=[2,5,12,8,5] :=
    force_next R h 0 (by decide) [0,5,16,1,4] [2,5,12,8,5] hA (by rfl)
  exact exclude_1_098 R h hnext

private theorem exclude_0_134 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,0,7,10,4]) : False := by
  have hnext : R 1=[4,2,7,8,5] :=
    force_next R h 0 (by decide) [2,0,7,10,4] [4,2,7,8,5] hA (by rfl)
  exact exclude_1_100 R h hnext

private theorem exclude_0_135 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,0,9,1,4]) : False := by
  have hnext : R 1=[4,2,9,10,5] :=
    force_next R h 0 (by decide) [2,0,9,1,4] [4,2,9,10,5] hA (by rfl)
  exact exclude_1_101 R h hnext

private theorem exclude_0_136 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,0,18,10,4]) : False := by
  have hnext : R 1=[4,2,9,10,5] :=
    force_next R h 0 (by decide) [2,0,18,10,4] [4,2,9,10,5] hA (by rfl)
  exact exclude_1_101 R h hnext

private theorem exclude_0_137 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,2,0,1,4]) : False := by
  have hnext : R 1=[4,4,2,1,5] :=
    force_next R h 0 (by decide) [2,2,0,1,4] [4,4,2,1,5] hA (by rfl)
  exact exclude_1_103 R h hnext

private theorem exclude_0_138 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,2,9,10,4]) : False := by
  have hnext : R 1=[4,4,12,0,5] :=
    force_next R h 0 (by decide) [2,2,9,10,4] [4,4,12,0,5] hA (by rfl)
  exact exclude_1_108 R h hnext

private theorem exclude_0_139 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,2,11,1,4]) : False := by
  have hnext : R 1=[4,4,4,3,5] :=
    force_next R h 0 (by decide) [2,2,11,1,4] [4,4,4,3,5] hA (by rfl)
  exact exclude_1_104 R h hnext

private theorem exclude_0_140 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,5,1,10,4]) : False := by
  have hnext : R 1=[4,7,6,2,5] :=
    force_next R h 0 (by decide) [2,5,1,10,4] [4,7,6,2,5] hA (by rfl)
  exact exclude_1_110 R h hnext

private theorem exclude_0_141 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,6,4,1,4]) : False := by
  have hnext : R 1=[4,8,10,5,5] :=
    force_next R h 0 (by decide) [2,6,4,1,4] [4,8,10,5,5] hA (by rfl)
  exact exclude_1_111 R h hnext

private theorem exclude_0_142 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,6,13,10,4]) : False := by
  have hnext : R 1=[4,8,10,5,5] :=
    force_next R h 0 (by decide) [2,6,13,10,4] [4,8,10,5,5] hA (by rfl)
  exact exclude_1_111 R h hnext

private theorem exclude_0_143 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,6,15,1,4]) : False := by
  have hnext : R 1=[4,8,12,7,5] :=
    force_next R h 0 (by decide) [2,6,15,1,4] [4,8,12,7,5] hA (by rfl)
  exact exclude_1_112 R h hnext

private theorem exclude_0_144 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,11,7,10,4]) : False := by
  have hnext : R 1=[4,4,9,8,5] :=
    force_next R h 0 (by decide) [2,11,7,10,4] [4,4,9,8,5] hA (by rfl)
  exact exclude_1_106 R h hnext

private theorem exclude_0_145 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,11,9,1,4]) : False := by
  have hnext : R 1=[4,4,1,11,5] :=
    force_next R h 0 (by decide) [2,11,9,1,4] [4,4,1,11,5] hA (by rfl)
  exact exclude_1_102 R h hnext

private theorem exclude_0_146 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[2,11,18,10,4]) : False := by
  have hnext : R 1=[4,4,11,10,5] :=
    force_next R h 0 (by decide) [2,11,18,10,4] [4,4,11,10,5] hA (by rfl)
  exact exclude_1_107 R h hnext

private theorem exclude_0_147 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[4,6,0,10,4]) : False := by
  have hnext : R 1=[6,10,6,1,5] :=
    force_next R h 0 (by decide) [4,6,0,10,4] [6,10,6,1,5] hA (by rfl)
  exact exclude_1_114 R h hnext

private theorem exclude_0_148 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[4,6,2,1,4]) : False := by
  have hnext : R 1=[6,10,8,3,5] :=
    force_next R h 0 (by decide) [4,6,2,1,4] [6,10,8,3,5] hA (by rfl)
  exact exclude_1_115 R h hnext

private theorem exclude_0_149 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[4,6,11,10,4]) : False := by
  have hnext : R 1=[6,10,8,3,5] :=
    force_next R h 0 (by decide) [4,6,11,10,4] [6,10,8,3,5] hA (by rfl)
  exact exclude_1_115 R h hnext

private theorem exclude_0_150 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[4,7,3,1,4]) : False := by
  have hnext : R 1=[6,11,10,4,5] :=
    force_next R h 0 (by decide) [4,7,3,1,4] [6,11,10,4,5] hA (by rfl)
  exact exclude_1_116 R h hnext

private theorem exclude_0_151 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[4,7,12,10,4]) : False := by
  have hnext : R 1=[6,11,10,4,5] :=
    force_next R h 0 (by decide) [4,7,12,10,4] [6,11,10,4,5] hA (by rfl)
  exact exclude_1_116 R h hnext

private theorem exclude_0_152 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[4,7,14,1,4]) : False := by
  have hnext : R 1=[6,11,12,6,5] :=
    force_next R h 0 (by decide) [4,7,14,1,4] [6,11,12,6,5] hA (by rfl)
  exact exclude_1_117 R h hnext

private theorem exclude_0_153 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[4,8,2,10,4]) : False := by
  have hnext : R 1=[6,12,10,3,5] :=
    force_next R h 0 (by decide) [4,8,2,10,4] [6,12,10,3,5] hA (by rfl)
  exact exclude_1_118 R h hnext

private theorem exclude_0_154 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[4,8,15,1,4]) : False := by
  have hnext : R 1=[6,12,14,7,5] :=
    force_next R h 0 (by decide) [4,8,15,1,4] [6,12,14,7,5] hA (by rfl)
  exact exclude_1_119 R h hnext

private theorem exclude_0_155 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[6,6,0,1,4]) : False := by
  have hnext : R 1=[8,12,6,1,5] :=
    force_next R h 0 (by decide) [6,6,0,1,4] [8,12,6,1,5] hA (by rfl)
  exact exclude_1_121 R h hnext

private theorem exclude_0_156 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[6,6,9,10,4]) : False := by
  have hnext : R 1=[8,12,16,0,5] :=
    force_next R h 0 (by decide) [6,6,9,10,4] [8,12,16,0,5] hA (by rfl)
  exact exclude_1_124 R h hnext

private theorem exclude_0_157 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[6,6,11,1,4]) : False := by
  have hnext : R 1=[8,12,8,3,5] :=
    force_next R h 0 (by decide) [6,6,11,1,4] [8,12,8,3,5] hA (by rfl)
  exact exclude_1_122 R h hnext

private theorem exclude_0_158 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[6,8,0,10,4]) : False := by
  have hnext : R 1=[8,14,8,1,5] :=
    force_next R h 0 (by decide) [6,8,0,10,4] [8,14,8,1,5] hA (by rfl)
  exact exclude_1_125 R h hnext

private theorem exclude_0_159 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[6,15,9,1,4]) : False := by
  have hnext : R 1=[8,12,5,11,5] :=
    force_next R h 0 (by decide) [6,15,9,1,4] [8,12,5,11,5] hA (by rfl)
  exact exclude_1_120 R h hnext

private theorem exclude_0_160 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[6,15,18,10,4]) : False := by
  have hnext : R 1=[8,12,15,10,5] :=
    force_next R h 0 (by decide) [6,15,18,10,4] [8,12,15,10,5] hA (by rfl)
  exact exclude_1_123 R h hnext

private theorem exclude_0_161 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,2,0,10,4]) : False := by
  have hnext : R 1=[4,4,2,1,5] :=
    force_next R h 0 (by decide) [11,2,0,10,4] [4,4,2,1,5] hA (by rfl)
  exact exclude_1_103 R h hnext

private theorem exclude_0_162 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,2,2,1,4]) : False := by
  have hnext : R 1=[4,4,4,3,5] :=
    force_next R h 0 (by decide) [11,2,2,1,4] [4,4,4,3,5] hA (by rfl)
  exact exclude_1_104 R h hnext

private theorem exclude_0_163 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,2,11,10,4]) : False := by
  have hnext : R 1=[4,4,4,3,5] :=
    force_next R h 0 (by decide) [11,2,11,10,4] [4,4,4,3,5] hA (by rfl)
  exact exclude_1_104 R h hnext

private theorem exclude_0_164 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,2,13,1,4]) : False := by
  have hnext : R 1=[4,4,6,5,5] :=
    force_next R h 0 (by decide) [11,2,13,1,4] [4,4,6,5,5] hA (by rfl)
  exact exclude_1_105 R h hnext

private theorem exclude_0_165 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,4,15,1,4]) : False := by
  have hnext : R 1=[4,6,10,7,5] :=
    force_next R h 0 (by decide) [11,4,15,1,4] [4,6,10,7,5] hA (by rfl)
  exact exclude_1_109 R h hnext

private theorem exclude_0_166 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,6,4,10,4]) : False := by
  have hnext : R 1=[4,8,10,5,5] :=
    force_next R h 0 (by decide) [11,6,4,10,4] [4,8,10,5,5] hA (by rfl)
  exact exclude_1_111 R h hnext

private theorem exclude_0_167 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,6,6,1,4]) : False := by
  have hnext : R 1=[4,8,12,7,5] :=
    force_next R h 0 (by decide) [11,6,6,1,4] [4,8,12,7,5] hA (by rfl)
  exact exclude_1_112 R h hnext

private theorem exclude_0_168 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,6,15,10,4]) : False := by
  have hnext : R 1=[4,8,12,7,5] :=
    force_next R h 0 (by decide) [11,6,15,10,4] [4,8,12,7,5] hA (by rfl)
  exact exclude_1_112 R h hnext

private theorem exclude_0_169 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,6,17,1,4]) : False := by
  have hnext : R 1=[4,8,14,9,5] :=
    force_next R h 0 (by decide) [11,6,17,1,4] [4,8,14,9,5] hA (by rfl)
  exact exclude_1_113 R h hnext

private theorem exclude_0_170 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,9,9,1,4]) : False := by
  have hnext : R 1=[4,1,9,11,5] :=
    force_next R h 0 (by decide) [11,9,9,1,4] [4,1,9,11,5] hA (by rfl)
  exact exclude_1_099 R h hnext

private theorem exclude_0_171 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,9,18,10,4]) : False := by
  have hnext : R 1=[4,2,9,10,5] :=
    force_next R h 0 (by decide) [11,9,18,10,4] [4,2,9,10,5] hA (by rfl)
  exact exclude_1_101 R h hnext

private theorem exclude_0_172 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,11,0,1,4]) : False := by
  have hnext : R 1=[4,4,2,1,5] :=
    force_next R h 0 (by decide) [11,11,0,1,4] [4,4,2,1,5] hA (by rfl)
  exact exclude_1_103 R h hnext

private theorem exclude_0_173 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,11,9,10,4]) : False := by
  have hnext : R 1=[4,4,2,1,5] :=
    force_next R h 0 (by decide) [11,11,9,10,4] [4,4,2,1,5] hA (by rfl)
  exact exclude_1_103 R h hnext

private theorem exclude_0_174 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,11,11,1,4]) : False := by
  have hnext : R 1=[4,4,4,3,5] :=
    force_next R h 0 (by decide) [11,11,11,1,4] [4,4,4,3,5] hA (by rfl)
  exact exclude_1_104 R h hnext

private theorem exclude_0_175 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,14,1,10,4]) : False := by
  have hnext : R 1=[4,7,6,2,5] :=
    force_next R h 0 (by decide) [11,14,1,10,4] [4,7,6,2,5] hA (by rfl)
  exact exclude_1_110 R h hnext

private theorem exclude_0_176 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,15,4,1,4]) : False := by
  have hnext : R 1=[4,8,10,5,5] :=
    force_next R h 0 (by decide) [11,15,4,1,4] [4,8,10,5,5] hA (by rfl)
  exact exclude_1_111 R h hnext

private theorem exclude_0_177 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,15,13,10,4]) : False := by
  have hnext : R 1=[4,8,10,5,5] :=
    force_next R h 0 (by decide) [11,15,13,10,4] [4,8,10,5,5] hA (by rfl)
  exact exclude_1_111 R h hnext

private theorem exclude_0_178 (R : Nat → List Nat) (h : Right228 R 0)
    (hA : R 0=[11,15,15,1,4]) : False := by
  have hnext : R 1=[4,8,12,7,5] :=
    force_next R h 0 (by decide) [11,15,15,1,4] [4,8,12,7,5] hA (by rfl)
  exact exclude_1_112 R h hnext

def candidateRoots : List (List Nat) := [
  [2,2,0,1,4],
  [11,2,0,10,4],
  [4,6,0,10,4],
  [6,6,0,1,4],
  [6,8,0,10,4],
  [11,11,0,1,4],
  [0,1,1,1,4],
  [2,5,1,10,4],
  [11,14,1,10,4],
  [11,2,2,1,4],
  [4,6,2,1,4],
  [4,8,2,10,4],
  [4,7,3,1,4],
  [2,6,4,1,4],
  [11,6,4,10,4],
  [11,15,4,1,4],
  [0,5,5,1,4],
  [11,6,6,1,4],
  [2,0,7,10,4],
  [2,11,7,10,4],
  [0,0,9,10,4],
  [2,0,9,1,4],
  [2,2,9,10,4],
  [6,6,9,10,4],
  [11,9,9,1,4],
  [2,11,9,1,4],
  [11,11,9,10,4],
  [6,15,9,1,4],
  [0,1,10,10,4],
  [0,0,11,1,4],
  [2,2,11,1,4],
  [11,2,11,10,4],
  [4,6,11,10,4],
  [6,6,11,1,4],
  [11,11,11,1,4],
  [0,1,12,1,4],
  [4,7,12,10,4],
  [11,2,13,1,4],
  [2,6,13,10,4],
  [11,15,13,10,4],
  [0,5,14,10,4],
  [4,7,14,1,4],
  [11,4,15,1,4],
  [2,6,15,1,4],
  [11,6,15,10,4],
  [4,8,15,1,4],
  [11,15,15,1,4],
  [0,5,16,1,4],
  [11,6,17,1,4],
  [2,0,18,10,4],
  [11,9,18,10,4],
  [2,11,18,10,4],
  [6,15,18,10,4]]

/-- These53 explicit words cannot be roots of an original Right228 cap.
Actual width5 coverage is proved by the separate arithmetic/root adapter. -/
theorem right228_fifty_three_width_five_roots_excluded (R : Nat → List Nat)
    (h : Right228 R 0) : R 0 ∉ candidateRoots := by
  intro hm
  simp only [candidateRoots,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31 | h32 | h33 | h34 | h35 | h36 | h37 | h38 | h39 | h40 | h41 | h42 | h43 | h44 | h45 | h46 | h47 | h48 | h49 | h50 | h51 | h52
  · exact exclude_0_137 R h h0
  · exact exclude_0_161 R h h1
  · exact exclude_0_147 R h h2
  · exact exclude_0_155 R h h3
  · exact exclude_0_158 R h h4
  · exact exclude_0_172 R h h5
  · exact exclude_0_128 R h h6
  · exact exclude_0_140 R h h7
  · exact exclude_0_175 R h h8
  · exact exclude_0_162 R h h9
  · exact exclude_0_148 R h h10
  · exact exclude_0_153 R h h11
  · exact exclude_0_150 R h h12
  · exact exclude_0_141 R h h13
  · exact exclude_0_166 R h h14
  · exact exclude_0_176 R h h15
  · exact exclude_0_131 R h h16
  · exact exclude_0_167 R h h17
  · exact exclude_0_134 R h h18
  · exact exclude_0_144 R h h19
  · exact exclude_0_126 R h h20
  · exact exclude_0_135 R h h21
  · exact exclude_0_138 R h h22
  · exact exclude_0_156 R h h23
  · exact exclude_0_170 R h h24
  · exact exclude_0_145 R h h25
  · exact exclude_0_173 R h h26
  · exact exclude_0_159 R h h27
  · exact exclude_0_129 R h h28
  · exact exclude_0_127 R h h29
  · exact exclude_0_139 R h h30
  · exact exclude_0_163 R h h31
  · exact exclude_0_149 R h h32
  · exact exclude_0_157 R h h33
  · exact exclude_0_174 R h h34
  · exact exclude_0_130 R h h35
  · exact exclude_0_151 R h h36
  · exact exclude_0_164 R h h37
  · exact exclude_0_142 R h h38
  · exact exclude_0_177 R h h39
  · exact exclude_0_132 R h h40
  · exact exclude_0_152 R h h41
  · exact exclude_0_165 R h h42
  · exact exclude_0_143 R h h43
  · exact exclude_0_168 R h h44
  · exact exclude_0_154 R h h45
  · exact exclude_0_178 R h h46
  · exact exclude_0_133 R h h47
  · exact exclude_0_169 R h h48
  · exact exclude_0_136 R h h49
  · exact exclude_0_171 R h h50
  · exact exclude_0_146 R h h51
  · exact exclude_0_160 R h h52

#print axioms right228_fifty_three_width_five_roots_excluded
end N76RightWidthFiveLiteral
