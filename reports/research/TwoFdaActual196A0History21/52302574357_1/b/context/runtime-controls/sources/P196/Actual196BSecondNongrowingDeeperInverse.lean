import P196.Direct196Overflow.ZeroGapASecondActual
import P196.Agent117P2641.Agent124FastPred

/-!
# Further genuine predecessors for 884 nine-column prefixes

The lists retain 866 prefixes first excluded after four inverse steps and
18 first excluded after five steps. Their full correlated row histories
remain in the saved DATA packets. The 204 surviving prefixes are outside
this conclusion; finite survival does not establish actual occurrence.

The one-step canonical selector is copied exactly from the existing
nine-column inverse source. The generic induction retains that same
canonical predecessor at every step. The late-width specialization uses
the existing numeric196_width_bounds theorem and canonical uniqueness.
Independent review and strict compilation remain pending.
-/
namespace Actual196BSecondNongrowingDeeperInverse
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem prefix_nine (q : Nat → Nat) :
    wordPrefix q 9=[q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7,q 8] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem previous_nine (t L : Nat) (d : Nat → Nat)
    (ht : 0<t) (hL : 10≤L) (hd : Canonical (orbit 196 t) d L) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      L≤K+1 ∧ wordPrefix (columnSum e K) 9 ∈
        pred2 (wordPrefix (columnSum d L) 9) := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  have hmax : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hbound : L≤K+1 := by omega
  have hK : 9≤K := by omega
  have hactual := actual_longCompatible (columnSum e K) K 9
    (canonical_admissible _ _ _ he) (by decide) hK
  have himage : wordPrefix (nextColumns (columnSum e K) K) 9 =
      wordPrefix (columnSum d L) 9 := by
    rw [prefix_nine,prefix_nine,
      hcols 0 (by omega),hcols 1 (by omega),
      hcols 2 (by omega),hcols 3 (by omega),
      hcols 4 (by omega),hcols 5 (by omega),
      hcols 6 (by omega),hcols 7 (by omega),
      hcols 8 (by omega)]
  rw [himage] at hactual
  exact ⟨e,K,he,hbound,longCompatible_mem_pred2 hactual⟩

def Dead : Nat → List Nat → Bool
  | 0, _ => false
  | n+1, w => (pred2 w).all (Dead n)

theorem actual_dead_nine_impossible
    (depth t L : Nat) (d : Nat → Nat)
    (ht : depth≤t) (hL : 9+depth≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hdead : Dead depth (wordPrefix (columnSum d L) 9)=true) : False := by
  induction depth generalizing t L d with
  | zero =>
      change (false : Bool)=true at hdead
      cases hdead
  | succ depth ih =>
      obtain ⟨e,K,he,hLK,hemem⟩ :=
        previous_nine t L d (by omega) (by omega) hd
      have hcheck :
          (pred2 (wordPrefix (columnSum d L) 9)).all (Dead depth)=true := hdead
      have hnext : Dead depth (wordPrefix (columnSum e K) 9)=true :=
        (List.all_eq_true.mp hcheck) _ hemem
      exact ih (t-1) K e (by omega) (by omega) he hnext

private theorem dead_all_cons {n : Nat} {w : List Nat}
    {rows : List (List Nat)}
    (hw : Dead n w = true) (hrows : rows.all (Dead n) = true) :
    (w :: rows).all (Dead n) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  rcases List.mem_cons.mp hv with heq | hmem
  · subst v
    exact hw
  · exact (List.all_eq_true.mp hrows) v hmem

private theorem dead_succ_of_cover (n : Nat) (w : List Nat)
    (rows : List (List Nat))
    (hcover : (pred2 w).all (fun v => decide (v ∈ rows)) = true)
    (hrows : rows.all (Dead n) = true) : Dead (n+1) w = true := by
  change (pred2 w).all (Dead n) = true
  apply List.all_eq_true.mpr
  intro v hv
  have hmem : v ∈ rows :=
    of_decide_eq_true ((List.all_eq_true.mp hcover) v hv)
  exact (List.all_eq_true.mp hrows) v hmem

/- Each closed check below evaluates one saved predecessor query.
Recursive death is assembled from opaque earlier theorem constants.
The original lists, public statements, and resource settings are unchanged. -/
attribute [local irreducible] Dead

private theorem checkedNode0000 :
    Dead 1 [1,5,10,4,17,9,17,4,12] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,4,12] []
    (by decide +kernel) rfl

private theorem checkedNode0001 :
    Dead 2 [2,11,0,10,15,0,15,10,4] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,10,4] [[1,5,10,4,17,9,17,4,12]]
    (by decide +kernel) (dead_all_cons checkedNode0000 rfl)

private theorem checkedNode0002 :
    Dead 3 [5,2,2,1,11,2,11,1,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,1,10] [[2,11,0,10,15,0,15,10,4]]
    (by decide +kernel) (dead_all_cons checkedNode0001 rfl)

private theorem checkedNode0003 :
    Dead 4 [10,4,4,3,2,6,2,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,4,1] [[5,2,2,1,11,2,11,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode0002 rfl)

private theorem checkedNode0004 :
    Dead 2 [2,11,0,10,15,0,15,10,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,10,5] [[1,5,10,4,17,9,17,4,12]]
    (by decide +kernel) (dead_all_cons checkedNode0000 rfl)

private theorem checkedNode0005 :
    Dead 3 [5,2,2,1,11,2,11,1,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,1,11] [[2,11,0,10,15,0,15,10,5]]
    (by decide +kernel) (dead_all_cons checkedNode0004 rfl)

private theorem checkedNode0006 :
    Dead 4 [10,4,4,3,2,6,2,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,4,2] [[5,2,2,1,11,2,11,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode0005 rfl)

private theorem checkedNode0007 :
    Dead 1 [1,5,10,4,17,9,17,4,13] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,4,13] []
    (by decide +kernel) rfl

private theorem checkedNode0008 :
    Dead 2 [2,11,0,10,15,0,15,10,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,10,7] [[1,5,10,4,17,9,17,4,13]]
    (by decide +kernel) (dead_all_cons checkedNode0007 rfl)

private theorem checkedNode0009 :
    Dead 3 [5,2,2,1,11,2,11,1,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,1,15] [[2,11,0,10,15,0,15,10,7]]
    (by decide +kernel) (dead_all_cons checkedNode0008 rfl)

private theorem checkedNode0010 :
    Dead 4 [10,4,4,3,2,6,2,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,4,10] [[5,2,2,1,11,2,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode0009 rfl)

private theorem checkedNode0011 :
    Dead 4 [10,4,4,3,2,6,2,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,4,11] [[5,2,2,1,11,2,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode0009 rfl)

private theorem checkedNode0012 :
    Dead 1 [1,5,10,4,17,9,17,5,2] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,5,2] []
    (by decide +kernel) rfl

private theorem checkedNode0013 :
    Dead 2 [2,11,0,10,15,0,15,11,4] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,11,4] [[1,5,10,4,17,9,17,5,2]]
    (by decide +kernel) (dead_all_cons checkedNode0012 rfl)

private theorem checkedNode0014 :
    Dead 3 [5,2,2,1,11,2,11,3,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,3,10] [[2,11,0,10,15,0,15,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode0013 rfl)

private theorem checkedNode0015 :
    Dead 4 [10,4,4,3,2,6,2,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,8,1] [[5,2,2,1,11,2,11,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode0014 rfl)

private theorem checkedNode0016 :
    Dead 2 [2,11,0,10,15,0,15,11,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,11,5] [[1,5,10,4,17,9,17,5,2]]
    (by decide +kernel) (dead_all_cons checkedNode0012 rfl)

private theorem checkedNode0017 :
    Dead 3 [5,2,2,1,11,2,11,3,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,3,11] [[2,11,0,10,15,0,15,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode0016 rfl)

private theorem checkedNode0018 :
    Dead 4 [10,4,4,3,2,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,8,2] [[5,2,2,1,11,2,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0017 rfl)

private theorem checkedNode0019 :
    Dead 4 [10,4,4,3,2,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,8,3] [[5,2,2,1,11,2,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0017 rfl)

private theorem checkedNode0020 :
    Dead 1 [1,5,10,4,17,9,17,5,3] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,5,3] []
    (by decide +kernel) rfl

private theorem checkedNode0021 :
    Dead 2 [2,11,0,10,15,0,15,11,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,11,7] [[1,5,10,4,17,9,17,5,3]]
    (by decide +kernel) (dead_all_cons checkedNode0020 rfl)

private theorem checkedNode0022 :
    Dead 3 [5,2,2,1,11,2,11,3,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,3,15] [[2,11,0,10,15,0,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0021 rfl)

private theorem checkedNode0023 :
    Dead 4 [10,4,4,3,2,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,8,10] [[5,2,2,1,11,2,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0022 rfl)

private theorem checkedNode0024 :
    Dead 4 [10,4,4,3,2,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,8,11] [[5,2,2,1,11,2,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0022 rfl)

private theorem checkedNode0025 :
    Dead 3 [5,2,2,1,11,2,11,3,16] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,3,16] [[2,11,0,10,15,0,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0021 rfl)

private theorem checkedNode0026 :
    Dead 4 [10,4,4,3,2,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,8,12] [[5,2,2,1,11,2,11,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode0025 rfl)

private theorem checkedNode0027 :
    Dead 1 [1,5,10,4,17,9,17,5,5] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,5,5] []
    (by decide +kernel) rfl

private theorem checkedNode0028 :
    Dead 2 [2,11,0,10,15,0,15,11,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,11,10] [[1,5,10,4,17,9,17,5,5]]
    (by decide +kernel) (dead_all_cons checkedNode0027 rfl)

private theorem checkedNode0029 :
    Dead 3 [5,2,2,1,11,2,11,4,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,4,1] [[2,11,0,10,15,0,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0028 rfl)

private theorem checkedNode0030 :
    Dead 1 [1,5,10,4,17,9,17,6,10] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,6,10] []
    (by decide +kernel) rfl

private theorem checkedNode0031 :
    Dead 2 [2,11,0,10,15,0,15,14,0] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,14,0] [[1,5,10,4,17,9,17,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode0030 rfl)

private theorem checkedNode0032 :
    Dead 3 [5,2,2,1,11,2,11,9,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,9,1] [[2,11,0,10,15,0,15,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode0031 rfl)

private theorem checkedNode0033 :
    Dead 4 [10,4,4,3,2,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,9,3] [[5,2,2,1,11,2,11,4,1],[5,2,2,1,11,2,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0029 (dead_all_cons checkedNode0032 rfl))

private theorem checkedNode0034 :
    Dead 3 [5,2,2,1,11,2,11,4,2] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,4,2] [[2,11,0,10,15,0,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0028 rfl)

private theorem checkedNode0035 :
    Dead 4 [10,4,4,3,2,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,9,4] [[5,2,2,1,11,2,11,4,2],[5,2,2,1,11,2,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0034 (dead_all_cons checkedNode0032 rfl))

private theorem checkedNode0036 :
    Dead 1 [1,5,10,4,17,9,17,5,9] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,5,9] []
    (by decide +kernel) rfl

private theorem checkedNode0037 :
    Dead 1 [1,5,10,4,17,9,17,5,14] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,5,14] []
    (by decide +kernel) rfl

private theorem checkedNode0038 :
    Dead 2 [2,11,0,10,15,0,15,12,9] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,12,9] [[1,5,10,4,17,9,17,5,9],[1,5,10,4,17,9,17,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode0036 (dead_all_cons checkedNode0037 rfl))

private theorem checkedNode0039 :
    Dead 3 [5,2,2,1,11,2,11,6,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,6,0] [[2,11,0,10,15,0,15,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode0038 rfl)

private theorem checkedNode0040 :
    Dead 4 [10,4,4,3,2,6,2,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,13,1] [[5,2,2,1,11,2,11,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode0039 rfl)

private theorem checkedNode0041 :
    Dead 1 [1,5,10,4,17,9,17,5,15] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,5,15] []
    (by decide +kernel) rfl

private theorem checkedNode0042 :
    Dead 2 [2,11,0,10,15,0,15,12,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,12,10] [[1,5,10,4,17,9,17,5,15]]
    (by decide +kernel) (dead_all_cons checkedNode0041 rfl)

private theorem checkedNode0043 :
    Dead 3 [5,2,2,1,11,2,11,6,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,6,1] [[2,11,0,10,15,0,15,12,10]]
    (by decide +kernel) (dead_all_cons checkedNode0042 rfl)

private theorem checkedNode0044 :
    Dead 4 [10,4,4,3,2,6,2,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,13,2] [[5,2,2,1,11,2,11,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode0043 rfl)

private theorem checkedNode0045 :
    Dead 1 [1,5,10,4,17,9,17,5,16] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,5,16] []
    (by decide +kernel) rfl

private theorem checkedNode0046 :
    Dead 2 [2,11,0,10,15,0,15,12,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,12,12] [[1,5,10,4,17,9,17,5,16]]
    (by decide +kernel) (dead_all_cons checkedNode0045 rfl)

private theorem checkedNode0047 :
    Dead 3 [5,2,2,1,11,2,11,6,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,6,5] [[2,11,0,10,15,0,15,12,12]]
    (by decide +kernel) (dead_all_cons checkedNode0046 rfl)

private theorem checkedNode0048 :
    Dead 4 [10,4,4,3,2,6,2,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,13,10] [[5,2,2,1,11,2,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0047 rfl)

private theorem checkedNode0049 :
    Dead 4 [10,4,4,3,2,6,2,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,13,11] [[5,2,2,1,11,2,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0047 rfl)

private theorem checkedNode0050 :
    Dead 1 [1,5,10,4,17,9,17,6,4] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,6,4] []
    (by decide +kernel) rfl

private theorem checkedNode0051 :
    Dead 2 [2,11,0,10,15,0,15,13,9] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,13,9] [[1,5,10,4,17,9,17,6,4]]
    (by decide +kernel) (dead_all_cons checkedNode0050 rfl)

private theorem checkedNode0052 :
    Dead 3 [5,2,2,1,11,2,11,8,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,8,0] [[2,11,0,10,15,0,15,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode0051 rfl)

private theorem checkedNode0053 :
    Dead 4 [10,4,4,3,2,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,17,1] [[5,2,2,1,11,2,11,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode0052 rfl)

private theorem checkedNode0054 :
    Dead 1 [1,5,10,4,17,9,17,6,5] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,6,5] []
    (by decide +kernel) rfl

private theorem checkedNode0055 :
    Dead 2 [2,11,0,10,15,0,15,13,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,13,10] [[1,5,10,4,17,9,17,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0054 rfl)

private theorem checkedNode0056 :
    Dead 3 [5,2,2,1,11,2,11,8,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,8,1] [[2,11,0,10,15,0,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0055 rfl)

private theorem checkedNode0057 :
    Dead 4 [10,4,4,3,2,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,17,2] [[5,2,2,1,11,2,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0056 rfl)

private theorem checkedNode0058 :
    Dead 4 [10,4,4,3,2,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,17,3] [[5,2,2,1,11,2,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0056 rfl)

private theorem checkedNode0059 :
    Dead 1 [1,5,10,4,17,9,17,6,6] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,6,6] []
    (by decide +kernel) rfl

private theorem checkedNode0060 :
    Dead 2 [2,11,0,10,15,0,15,13,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,13,12] [[1,5,10,4,17,9,17,6,6]]
    (by decide +kernel) (dead_all_cons checkedNode0059 rfl)

private theorem checkedNode0061 :
    Dead 3 [5,2,2,1,11,2,11,8,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,8,5] [[2,11,0,10,15,0,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0060 rfl)

private theorem checkedNode0062 :
    Dead 4 [10,4,4,3,2,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,17,10] [[5,2,2,1,11,2,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0061 rfl)

private theorem checkedNode0063 :
    Dead 4 [10,4,4,3,2,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,17,11] [[5,2,2,1,11,2,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0061 rfl)

private theorem checkedNode0064 :
    Dead 3 [5,2,2,1,11,2,11,8,6] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,8,6] [[2,11,0,10,15,0,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0060 rfl)

private theorem checkedNode0065 :
    Dead 4 [10,4,4,3,2,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,17,12] [[5,2,2,1,11,2,11,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode0064 rfl)

private theorem checkedNode0066 :
    Dead 1 [1,5,10,4,17,9,17,6,7] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,6,7] []
    (by decide +kernel) rfl

private theorem checkedNode0067 :
    Dead 2 [2,11,0,10,15,0,15,13,15] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,13,15] [[1,5,10,4,17,9,17,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode0066 rfl)

private theorem checkedNode0068 :
    Dead 3 [5,2,2,1,11,2,11,8,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,8,11] [[2,11,0,10,15,0,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0067 rfl)

private theorem checkedNode0069 :
    Dead 4 [10,4,4,3,2,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,18,3] [[5,2,2,1,11,2,11,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0068 rfl)

private theorem checkedNode0070 :
    Dead 3 [5,2,2,1,11,2,11,8,12] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,8,12] [[2,11,0,10,15,0,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0067 rfl)

private theorem checkedNode0071 :
    Dead 4 [10,4,4,3,2,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,18,4] [[5,2,2,1,11,2,11,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode0070 rfl)

private theorem checkedNode0072 :
    Dead 1 [1,5,10,4,17,9,17,6,8] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,17,6,8] []
    (by decide +kernel) rfl

private theorem checkedNode0073 :
    Dead 2 [2,11,0,10,15,0,15,13,17] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,15,13,17] [[1,5,10,4,17,9,17,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode0072 rfl)

private theorem checkedNode0074 :
    Dead 3 [5,2,2,1,11,2,11,8,16] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,11,8,16] [[2,11,0,10,15,0,15,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode0073 rfl)

private theorem checkedNode0075 :
    Dead 4 [10,4,4,3,2,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,18,12] [[5,2,2,1,11,2,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0074 rfl)

private theorem checkedNode0076 :
    Dead 4 [10,4,4,3,2,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,2,18,13] [[5,2,2,1,11,2,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0074 rfl)

private theorem checkedNode0077 :
    Dead 1 [1,5,10,4,17,9,18,7,2] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,7,2] []
    (by decide +kernel) rfl

private theorem checkedNode0078 :
    Dead 2 [2,11,0,10,15,0,17,15,4] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,15,4] [[1,5,10,4,17,9,18,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode0077 rfl)

private theorem checkedNode0079 :
    Dead 3 [5,2,2,1,11,2,15,11,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,11,10] [[2,11,0,10,15,0,17,15,4]]
    (by decide +kernel) (dead_all_cons checkedNode0078 rfl)

private theorem checkedNode0080 :
    Dead 4 [10,4,4,3,2,6,11,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,4,1] [[5,2,2,1,11,2,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0079 rfl)

private theorem checkedNode0081 :
    Dead 4 [10,4,4,3,2,6,11,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,4,2] [[5,2,2,1,11,2,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0079 rfl)

private theorem checkedNode0082 :
    Dead 1 [1,5,10,4,17,9,18,7,3] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,7,3] []
    (by decide +kernel) rfl

private theorem checkedNode0083 :
    Dead 2 [2,11,0,10,15,0,17,15,6] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,15,6] [[1,5,10,4,17,9,18,7,3]]
    (by decide +kernel) (dead_all_cons checkedNode0082 rfl)

private theorem checkedNode0084 :
    Dead 3 [5,2,2,1,11,2,15,11,14] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,11,14] [[2,11,0,10,15,0,17,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode0083 rfl)

private theorem checkedNode0085 :
    Dead 4 [10,4,4,3,2,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,4,10] [[5,2,2,1,11,2,15,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode0084 rfl)

private theorem checkedNode0086 :
    Dead 2 [2,11,0,10,15,0,17,15,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,15,7] [[1,5,10,4,17,9,18,7,3]]
    (by decide +kernel) (dead_all_cons checkedNode0082 rfl)

private theorem checkedNode0087 :
    Dead 3 [5,2,2,1,11,2,15,11,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,11,15] [[2,11,0,10,15,0,17,15,7]]
    (by decide +kernel) (dead_all_cons checkedNode0086 rfl)

private theorem checkedNode0088 :
    Dead 4 [10,4,4,3,2,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,4,11] [[5,2,2,1,11,2,15,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode0087 rfl)

private theorem checkedNode0089 :
    Dead 1 [1,5,10,4,17,9,18,7,12] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,7,12] []
    (by decide +kernel) rfl

private theorem checkedNode0090 :
    Dead 2 [2,11,0,10,15,0,17,16,4] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,16,4] [[1,5,10,4,17,9,18,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode0089 rfl)

private theorem checkedNode0091 :
    Dead 3 [5,2,2,1,11,2,15,13,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,13,10] [[2,11,0,10,15,0,17,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0090 rfl)

private theorem checkedNode0092 :
    Dead 4 [10,4,4,3,2,6,11,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,8,1] [[5,2,2,1,11,2,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0091 rfl)

private theorem checkedNode0093 :
    Dead 4 [10,4,4,3,2,6,11,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,8,2] [[5,2,2,1,11,2,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0091 rfl)

private theorem checkedNode0094 :
    Dead 2 [2,11,0,10,15,0,17,16,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,16,5] [[1,5,10,4,17,9,18,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode0089 rfl)

private theorem checkedNode0095 :
    Dead 3 [5,2,2,1,11,2,15,13,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,13,11] [[2,11,0,10,15,0,17,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode0094 rfl)

private theorem checkedNode0096 :
    Dead 4 [10,4,4,3,2,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,8,3] [[5,2,2,1,11,2,15,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode0095 rfl)

private theorem checkedNode0097 :
    Dead 1 [1,5,10,4,17,9,18,7,13] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,7,13] []
    (by decide +kernel) rfl

private theorem checkedNode0098 :
    Dead 2 [2,11,0,10,15,0,17,16,6] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,16,6] [[1,5,10,4,17,9,18,7,13]]
    (by decide +kernel) (dead_all_cons checkedNode0097 rfl)

private theorem checkedNode0099 :
    Dead 3 [5,2,2,1,11,2,15,13,14] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,13,14] [[2,11,0,10,15,0,17,16,6]]
    (by decide +kernel) (dead_all_cons checkedNode0098 rfl)

private theorem checkedNode0100 :
    Dead 4 [10,4,4,3,2,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,8,10] [[5,2,2,1,11,2,15,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode0099 rfl)

private theorem checkedNode0101 :
    Dead 2 [2,11,0,10,15,0,17,16,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,16,7] [[1,5,10,4,17,9,18,7,13]]
    (by decide +kernel) (dead_all_cons checkedNode0097 rfl)

private theorem checkedNode0102 :
    Dead 3 [5,2,2,1,11,2,15,13,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,13,15] [[2,11,0,10,15,0,17,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode0101 rfl)

private theorem checkedNode0103 :
    Dead 4 [10,4,4,3,2,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,8,11] [[5,2,2,1,11,2,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0102 rfl)

private theorem checkedNode0104 :
    Dead 4 [10,4,4,3,2,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,8,12] [[5,2,2,1,11,2,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0102 rfl)

private theorem checkedNode0105 :
    Dead 1 [1,5,10,4,17,9,18,8,4] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,4] []
    (by decide +kernel) rfl

private theorem checkedNode0106 :
    Dead 2 [2,11,0,10,15,0,17,17,9] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,17,9] [[1,5,10,4,17,9,18,8,4]]
    (by decide +kernel) (dead_all_cons checkedNode0105 rfl)

private theorem checkedNode0107 :
    Dead 3 [5,2,2,1,11,2,15,16,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,16,0] [[2,11,0,10,15,0,17,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode0106 rfl)

private theorem checkedNode0108 :
    Dead 4 [10,4,4,3,2,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,13,1] [[5,2,2,1,11,2,15,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode0107 rfl)

private theorem checkedNode0109 :
    Dead 4 [10,4,4,3,2,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,13,2] [[5,2,2,1,11,2,15,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode0107 rfl)

private theorem checkedNode0110 :
    Dead 1 [1,5,10,4,17,9,18,8,5] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,5] []
    (by decide +kernel) rfl

private theorem checkedNode0111 :
    Dead 2 [2,11,0,10,15,0,17,17,11] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,17,11] [[1,5,10,4,17,9,18,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0110 rfl)

private theorem checkedNode0112 :
    Dead 3 [5,2,2,1,11,2,15,16,4] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,16,4] [[2,11,0,10,15,0,17,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode0111 rfl)

private theorem checkedNode0113 :
    Dead 4 [10,4,4,3,2,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,13,10] [[5,2,2,1,11,2,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0112 rfl)

private theorem checkedNode0114 :
    Dead 1 [1,5,10,4,17,9,18,8,6] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,6] []
    (by decide +kernel) rfl

private theorem checkedNode0115 :
    Dead 2 [2,11,0,10,15,0,17,17,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,17,12] [[1,5,10,4,17,9,18,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode0114 rfl)

private theorem checkedNode0116 :
    Dead 3 [5,2,2,1,11,2,15,16,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,16,5] [[2,11,0,10,15,0,17,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode0115 rfl)

private theorem checkedNode0117 :
    Dead 4 [10,4,4,3,2,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,13,11] [[5,2,2,1,11,2,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode0116 rfl)

private theorem checkedNode0118 :
    Dead 1 [1,5,10,4,17,9,18,8,9] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,9] []
    (by decide +kernel) rfl

private theorem checkedNode0119 :
    Dead 1 [1,5,10,4,17,9,18,8,14] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,14] []
    (by decide +kernel) rfl

private theorem checkedNode0120 :
    Dead 2 [2,11,0,10,15,0,17,18,9] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,18,9] [[1,5,10,4,17,9,18,8,9],[1,5,10,4,17,9,18,8,14]]
    (by decide +kernel) (dead_all_cons checkedNode0118 (dead_all_cons checkedNode0119 rfl))

private theorem checkedNode0121 :
    Dead 3 [5,2,2,1,11,2,15,18,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,18,0] [[2,11,0,10,15,0,17,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode0120 rfl)

private theorem checkedNode0122 :
    Dead 4 [10,4,4,3,2,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,17,1] [[5,2,2,1,11,2,15,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0121 rfl)

private theorem checkedNode0123 :
    Dead 4 [10,4,4,3,2,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,17,2] [[5,2,2,1,11,2,15,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0121 rfl)

private theorem checkedNode0124 :
    Dead 1 [1,5,10,4,17,9,18,8,15] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,15] []
    (by decide +kernel) rfl

private theorem checkedNode0125 :
    Dead 2 [2,11,0,10,15,0,17,18,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,18,10] [[1,5,10,4,17,9,18,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0124 rfl)

private theorem checkedNode0126 :
    Dead 3 [5,2,2,1,11,2,15,18,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,18,1] [[2,11,0,10,15,0,17,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0125 rfl)

private theorem checkedNode0127 :
    Dead 4 [10,4,4,3,2,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,17,3] [[5,2,2,1,11,2,15,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode0126 rfl)

private theorem checkedNode0128 :
    Dead 2 [2,11,0,10,15,0,17,18,11] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,18,11] [[1,5,10,4,17,9,18,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0124 rfl)

private theorem checkedNode0129 :
    Dead 3 [5,2,2,1,11,2,15,18,4] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,18,4] [[2,11,0,10,15,0,17,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0128 rfl)

private theorem checkedNode0130 :
    Dead 4 [10,4,4,3,2,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,17,10] [[5,2,2,1,11,2,15,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode0129 rfl)

private theorem checkedNode0131 :
    Dead 1 [1,5,10,4,17,9,18,8,16] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,16] []
    (by decide +kernel) rfl

private theorem checkedNode0132 :
    Dead 2 [2,11,0,10,15,0,17,18,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,18,12] [[1,5,10,4,17,9,18,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0131 rfl)

private theorem checkedNode0133 :
    Dead 3 [5,2,2,1,11,2,15,18,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,18,5] [[2,11,0,10,15,0,17,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode0132 rfl)

private theorem checkedNode0134 :
    Dead 4 [10,4,4,3,2,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,17,11] [[5,2,2,1,11,2,15,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0133 rfl)

private theorem checkedNode0135 :
    Dead 4 [10,4,4,3,2,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,17,12] [[5,2,2,1,11,2,15,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0133 rfl)

private theorem checkedNode0136 :
    Dead 1 [1,5,10,4,17,9,18,8,17] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,17] []
    (by decide +kernel) rfl

private theorem checkedNode0137 :
    Dead 2 [2,11,0,10,15,0,17,18,15] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,18,15] [[1,5,10,4,17,9,18,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode0136 rfl)

private theorem checkedNode0138 :
    Dead 3 [5,2,2,1,11,2,15,18,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,18,11] [[2,11,0,10,15,0,17,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0137 rfl)

private theorem checkedNode0139 :
    Dead 4 [10,4,4,3,2,6,11,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,18,3] [[5,2,2,1,11,2,15,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0138 rfl)

private theorem checkedNode0140 :
    Dead 4 [10,4,4,3,2,6,11,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,18,4] [[5,2,2,1,11,2,15,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0138 rfl)

private theorem checkedNode0141 :
    Dead 1 [1,5,10,4,17,9,18,8,18] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,9,18,8,18] []
    (by decide +kernel) rfl

private theorem checkedNode0142 :
    Dead 2 [2,11,0,10,15,0,17,18,17] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,0,17,18,17] [[1,5,10,4,17,9,18,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode0141 rfl)

private theorem checkedNode0143 :
    Dead 3 [5,2,2,1,11,2,15,18,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,18,15] [[2,11,0,10,15,0,17,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode0142 rfl)

private theorem checkedNode0144 :
    Dead 4 [10,4,4,3,2,6,11,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,18,12] [[5,2,2,1,11,2,15,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0143 rfl)

private theorem checkedNode0145 :
    Dead 3 [5,2,2,1,11,2,15,18,16] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,2,15,18,16] [[2,11,0,10,15,0,17,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode0142 rfl)

private theorem checkedNode0146 :
    Dead 4 [10,4,4,3,2,6,11,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,6,11,18,13] [[5,2,2,1,11,2,15,18,16]]
    (by decide +kernel) (dead_all_cons checkedNode0145 rfl)

private theorem checkedNode0147 :
    Dead 1 [1,5,10,4,17,11,0,18,0] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,11,0,18,0] []
    (by decide +kernel) rfl

private theorem checkedNode0148 :
    Dead 2 [2,11,0,10,15,3,2,16,1] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,3,2,16,1] [[1,5,10,4,17,11,0,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0147 rfl)

private theorem checkedNode0149 :
    Dead 3 [5,2,2,1,11,7,5,12,4] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,7,5,12,4] [[2,11,0,10,15,3,2,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode0148 rfl)

private theorem checkedNode0150 :
    Dead 4 [10,4,4,3,2,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,15,11,4,10] [[5,2,2,1,11,7,5,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode0149 rfl)

private theorem checkedNode0151 :
    Dead 2 [2,11,0,10,15,3,2,16,2] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,3,2,16,2] [[1,5,10,4,17,11,0,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0147 rfl)

private theorem checkedNode0152 :
    Dead 3 [5,2,2,1,11,7,5,12,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,7,5,12,5] [[2,11,0,10,15,3,2,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode0151 rfl)

private theorem checkedNode0153 :
    Dead 4 [10,4,4,3,2,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,15,11,4,11] [[5,2,2,1,11,7,5,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode0152 rfl)

private theorem checkedNode0154 :
    Dead 1 [1,5,10,4,17,11,0,18,9] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,11,0,18,9] []
    (by decide +kernel) rfl

private theorem checkedNode0155 :
    Dead 2 [2,11,0,10,15,3,2,17,0] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,3,2,17,0] [[1,5,10,4,17,11,0,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode0154 rfl)

private theorem checkedNode0156 :
    Dead 3 [5,2,2,1,11,7,5,14,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,7,5,14,1] [[2,11,0,10,15,3,2,17,0]]
    (by decide +kernel) (dead_all_cons checkedNode0155 rfl)

private theorem checkedNode0157 :
    Dead 4 [10,4,4,3,2,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,15,11,8,3] [[5,2,2,1,11,7,5,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode0156 rfl)

private theorem checkedNode0158 :
    Dead 1 [1,5,10,4,17,11,0,18,10] = true :=
  dead_succ_of_cover 0 [1,5,10,4,17,11,0,18,10] []
    (by decide +kernel) rfl

private theorem checkedNode0159 :
    Dead 2 [2,11,0,10,15,3,2,17,1] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,3,2,17,1] [[1,5,10,4,17,11,0,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0158 rfl)

private theorem checkedNode0160 :
    Dead 3 [5,2,2,1,11,7,5,14,4] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,7,5,14,4] [[2,11,0,10,15,3,2,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode0159 rfl)

private theorem checkedNode0161 :
    Dead 4 [10,4,4,3,2,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,15,11,8,10] [[5,2,2,1,11,7,5,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode0160 rfl)

private theorem checkedNode0162 :
    Dead 2 [2,11,0,10,15,3,2,17,2] = true :=
  dead_succ_of_cover 1 [2,11,0,10,15,3,2,17,2] [[1,5,10,4,17,11,0,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0158 rfl)

private theorem checkedNode0163 :
    Dead 3 [5,2,2,1,11,7,5,14,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,11,7,5,14,5] [[2,11,0,10,15,3,2,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode0162 rfl)

private theorem checkedNode0164 :
    Dead 4 [10,4,4,3,2,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,15,11,8,11] [[5,2,2,1,11,7,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode0163 rfl)

private theorem checkedNode0165 :
    Dead 4 [10,4,4,3,2,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,2,15,11,8,12] [[5,2,2,1,11,7,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode0163 rfl)

private theorem checkedNode0166 :
    Dead 1 [1,5,10,4,18,12,7,2,12] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,2,12] []
    (by decide +kernel) rfl

private theorem checkedNode0167 :
    Dead 2 [2,11,0,10,17,5,15,5,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,5,5] [[1,5,10,4,18,12,7,2,12]]
    (by decide +kernel) (dead_all_cons checkedNode0166 rfl)

private theorem checkedNode0168 :
    Dead 3 [5,2,2,1,15,12,10,11,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,11,10] [[2,11,0,10,17,5,15,5,5]]
    (by decide +kernel) (dead_all_cons checkedNode0167 rfl)

private theorem checkedNode0169 :
    Dead 4 [10,4,4,3,11,6,2,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,4,1] [[5,2,2,1,15,12,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0168 rfl)

private theorem checkedNode0170 :
    Dead 4 [10,4,4,3,11,6,2,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,4,2] [[5,2,2,1,15,12,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0168 rfl)

private theorem checkedNode0171 :
    Dead 1 [1,5,10,4,18,12,7,2,13] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,2,13] []
    (by decide +kernel) rfl

private theorem checkedNode0172 :
    Dead 2 [2,11,0,10,17,5,15,5,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,5,7] [[1,5,10,4,18,12,7,2,13]]
    (by decide +kernel) (dead_all_cons checkedNode0171 rfl)

private theorem checkedNode0173 :
    Dead 3 [5,2,2,1,15,12,10,11,14] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,11,14] [[2,11,0,10,17,5,15,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode0172 rfl)

private theorem checkedNode0174 :
    Dead 4 [10,4,4,3,11,6,2,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,4,10] [[5,2,2,1,15,12,10,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode0173 rfl)

private theorem checkedNode0175 :
    Dead 3 [5,2,2,1,15,12,10,11,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,11,15] [[2,11,0,10,17,5,15,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode0172 rfl)

private theorem checkedNode0176 :
    Dead 4 [10,4,4,3,11,6,2,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,4,11] [[5,2,2,1,15,12,10,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode0175 rfl)

private theorem checkedNode0177 :
    Dead 1 [1,5,10,4,18,12,7,3,2] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,3,2] []
    (by decide +kernel) rfl

private theorem checkedNode0178 :
    Dead 2 [2,11,0,10,17,5,15,6,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,6,5] [[1,5,10,4,18,12,7,3,2]]
    (by decide +kernel) (dead_all_cons checkedNode0177 rfl)

private theorem checkedNode0179 :
    Dead 3 [5,2,2,1,15,12,10,13,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,13,10] [[2,11,0,10,17,5,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0178 rfl)

private theorem checkedNode0180 :
    Dead 4 [10,4,4,3,11,6,2,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,8,1] [[5,2,2,1,15,12,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0179 rfl)

private theorem checkedNode0181 :
    Dead 4 [10,4,4,3,11,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,8,2] [[5,2,2,1,15,12,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0179 rfl)

private theorem checkedNode0182 :
    Dead 3 [5,2,2,1,15,12,10,13,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,13,11] [[2,11,0,10,17,5,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0178 rfl)

private theorem checkedNode0183 :
    Dead 4 [10,4,4,3,11,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,8,3] [[5,2,2,1,15,12,10,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode0182 rfl)

private theorem checkedNode0184 :
    Dead 1 [1,5,10,4,18,12,7,3,3] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,3,3] []
    (by decide +kernel) rfl

private theorem checkedNode0185 :
    Dead 2 [2,11,0,10,17,5,15,6,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,6,7] [[1,5,10,4,18,12,7,3,3]]
    (by decide +kernel) (dead_all_cons checkedNode0184 rfl)

private theorem checkedNode0186 :
    Dead 3 [5,2,2,1,15,12,10,13,14] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,13,14] [[2,11,0,10,17,5,15,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode0185 rfl)

private theorem checkedNode0187 :
    Dead 4 [10,4,4,3,11,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,8,10] [[5,2,2,1,15,12,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode0186 rfl)

private theorem checkedNode0188 :
    Dead 3 [5,2,2,1,15,12,10,13,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,13,15] [[2,11,0,10,17,5,15,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode0185 rfl)

private theorem checkedNode0189 :
    Dead 4 [10,4,4,3,11,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,8,11] [[5,2,2,1,15,12,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0188 rfl)

private theorem checkedNode0190 :
    Dead 4 [10,4,4,3,11,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,8,12] [[5,2,2,1,15,12,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0188 rfl)

private theorem checkedNode0191 :
    Dead 1 [1,5,10,4,18,12,7,3,5] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,3,5] []
    (by decide +kernel) rfl

private theorem checkedNode0192 :
    Dead 2 [2,11,0,10,17,5,15,6,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,6,10] [[1,5,10,4,18,12,7,3,5]]
    (by decide +kernel) (dead_all_cons checkedNode0191 rfl)

private theorem checkedNode0193 :
    Dead 3 [5,2,2,1,15,12,10,14,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,14,1] [[2,11,0,10,17,5,15,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode0192 rfl)

private theorem checkedNode0194 :
    Dead 4 [10,4,4,3,11,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,9,3] [[5,2,2,1,15,12,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode0193 rfl)

private theorem checkedNode0195 :
    Dead 4 [10,4,4,3,11,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,9,4] [[5,2,2,1,15,12,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode0193 rfl)

private theorem checkedNode0196 :
    Dead 1 [1,5,10,4,18,12,7,3,15] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,3,15] []
    (by decide +kernel) rfl

private theorem checkedNode0197 :
    Dead 2 [2,11,0,10,17,5,15,7,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,7,10] [[1,5,10,4,18,12,7,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0196 rfl)

private theorem checkedNode0198 :
    Dead 3 [5,2,2,1,15,12,10,16,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,16,0] [[2,11,0,10,17,5,15,7,10]]
    (by decide +kernel) (dead_all_cons checkedNode0197 rfl)

private theorem checkedNode0199 :
    Dead 4 [10,4,4,3,11,6,2,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,13,1] [[5,2,2,1,15,12,10,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode0198 rfl)

private theorem checkedNode0200 :
    Dead 4 [10,4,4,3,11,6,2,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,13,2] [[5,2,2,1,15,12,10,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode0198 rfl)

private theorem checkedNode0201 :
    Dead 1 [1,5,10,4,18,12,7,3,16] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,3,16] []
    (by decide +kernel) rfl

private theorem checkedNode0202 :
    Dead 2 [2,11,0,10,17,5,15,7,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,7,12] [[1,5,10,4,18,12,7,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode0201 rfl)

private theorem checkedNode0203 :
    Dead 3 [5,2,2,1,15,12,10,16,4] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,16,4] [[2,11,0,10,17,5,15,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode0202 rfl)

private theorem checkedNode0204 :
    Dead 4 [10,4,4,3,11,6,2,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,13,10] [[5,2,2,1,15,12,10,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0203 rfl)

private theorem checkedNode0205 :
    Dead 3 [5,2,2,1,15,12,10,16,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,16,5] [[2,11,0,10,17,5,15,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode0202 rfl)

private theorem checkedNode0206 :
    Dead 4 [10,4,4,3,11,6,2,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,13,11] [[5,2,2,1,15,12,10,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode0205 rfl)

private theorem checkedNode0207 :
    Dead 1 [1,5,10,4,18,12,7,4,5] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,4,5] []
    (by decide +kernel) rfl

private theorem checkedNode0208 :
    Dead 2 [2,11,0,10,17,5,15,8,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,8,10] [[1,5,10,4,18,12,7,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0207 rfl)

private theorem checkedNode0209 :
    Dead 3 [5,2,2,1,15,12,10,18,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,18,0] [[2,11,0,10,17,5,15,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode0208 rfl)

private theorem checkedNode0210 :
    Dead 4 [10,4,4,3,11,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,17,1] [[5,2,2,1,15,12,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0209 rfl)

private theorem checkedNode0211 :
    Dead 4 [10,4,4,3,11,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,17,2] [[5,2,2,1,15,12,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0209 rfl)

private theorem checkedNode0212 :
    Dead 3 [5,2,2,1,15,12,10,18,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,18,1] [[2,11,0,10,17,5,15,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode0208 rfl)

private theorem checkedNode0213 :
    Dead 4 [10,4,4,3,11,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,17,3] [[5,2,2,1,15,12,10,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode0212 rfl)

private theorem checkedNode0214 :
    Dead 1 [1,5,10,4,18,12,7,4,6] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,4,6] []
    (by decide +kernel) rfl

private theorem checkedNode0215 :
    Dead 2 [2,11,0,10,17,5,15,8,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,8,12] [[1,5,10,4,18,12,7,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode0214 rfl)

private theorem checkedNode0216 :
    Dead 3 [5,2,2,1,15,12,10,18,4] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,18,4] [[2,11,0,10,17,5,15,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode0215 rfl)

private theorem checkedNode0217 :
    Dead 4 [10,4,4,3,11,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,17,10] [[5,2,2,1,15,12,10,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode0216 rfl)

private theorem checkedNode0218 :
    Dead 3 [5,2,2,1,15,12,10,18,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,18,5] [[2,11,0,10,17,5,15,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode0215 rfl)

private theorem checkedNode0219 :
    Dead 4 [10,4,4,3,11,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,17,11] [[5,2,2,1,15,12,10,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0218 rfl)

private theorem checkedNode0220 :
    Dead 4 [10,4,4,3,11,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,17,12] [[5,2,2,1,15,12,10,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0218 rfl)

private theorem checkedNode0221 :
    Dead 1 [1,5,10,4,18,12,7,4,7] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,4,7] []
    (by decide +kernel) rfl

private theorem checkedNode0222 :
    Dead 2 [2,11,0,10,17,5,15,8,15] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,8,15] [[1,5,10,4,18,12,7,4,7]]
    (by decide +kernel) (dead_all_cons checkedNode0221 rfl)

private theorem checkedNode0223 :
    Dead 3 [5,2,2,1,15,12,10,18,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,18,11] [[2,11,0,10,17,5,15,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0222 rfl)

private theorem checkedNode0224 :
    Dead 4 [10,4,4,3,11,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,18,3] [[5,2,2,1,15,12,10,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0223 rfl)

private theorem checkedNode0225 :
    Dead 4 [10,4,4,3,11,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,18,4] [[5,2,2,1,15,12,10,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0223 rfl)

private theorem checkedNode0226 :
    Dead 1 [1,5,10,4,18,12,7,4,8] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,4,8] []
    (by decide +kernel) rfl

private theorem checkedNode0227 :
    Dead 2 [2,11,0,10,17,5,15,8,17] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,8,17] [[1,5,10,4,18,12,7,4,8]]
    (by decide +kernel) (dead_all_cons checkedNode0226 rfl)

private theorem checkedNode0228 :
    Dead 3 [5,2,2,1,15,12,10,18,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,18,15] [[2,11,0,10,17,5,15,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode0227 rfl)

private theorem checkedNode0229 :
    Dead 4 [10,4,4,3,11,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,18,12] [[5,2,2,1,15,12,10,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0228 rfl)

private theorem checkedNode0230 :
    Dead 1 [1,5,10,4,18,12,7,4,9] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,7,4,9] []
    (by decide +kernel) rfl

private theorem checkedNode0231 :
    Dead 2 [2,11,0,10,17,5,15,8,18] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,15,8,18] [[1,5,10,4,18,12,7,4,9]]
    (by decide +kernel) (dead_all_cons checkedNode0230 rfl)

private theorem checkedNode0232 :
    Dead 3 [5,2,2,1,15,12,10,18,16] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,10,18,16] [[2,11,0,10,17,5,15,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode0231 rfl)

private theorem checkedNode0233 :
    Dead 4 [10,4,4,3,11,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,2,18,13] [[5,2,2,1,15,12,10,18,16]]
    (by decide +kernel) (dead_all_cons checkedNode0232 rfl)

private theorem checkedNode0234 :
    Dead 1 [1,5,10,4,18,12,8,5,2] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,5,2] []
    (by decide +kernel) rfl

private theorem checkedNode0235 :
    Dead 2 [2,11,0,10,17,5,17,10,4] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,10,4] [[1,5,10,4,18,12,8,5,2]]
    (by decide +kernel) (dead_all_cons checkedNode0234 rfl)

private theorem checkedNode0236 :
    Dead 3 [5,2,2,1,15,12,15,1,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,1,10] [[2,11,0,10,17,5,17,10,4]]
    (by decide +kernel) (dead_all_cons checkedNode0235 rfl)

private theorem checkedNode0237 :
    Dead 4 [10,4,4,3,11,6,11,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,4,1] [[5,2,2,1,15,12,15,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode0236 rfl)

private theorem checkedNode0238 :
    Dead 2 [2,11,0,10,17,5,17,10,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,10,5] [[1,5,10,4,18,12,8,5,2]]
    (by decide +kernel) (dead_all_cons checkedNode0234 rfl)

private theorem checkedNode0239 :
    Dead 3 [5,2,2,1,15,12,15,1,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,1,11] [[2,11,0,10,17,5,17,10,5]]
    (by decide +kernel) (dead_all_cons checkedNode0238 rfl)

private theorem checkedNode0240 :
    Dead 4 [10,4,4,3,11,6,11,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,4,2] [[5,2,2,1,15,12,15,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode0239 rfl)

private theorem checkedNode0241 :
    Dead 1 [1,5,10,4,18,12,8,5,3] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,5,3] []
    (by decide +kernel) rfl

private theorem checkedNode0242 :
    Dead 2 [2,11,0,10,17,5,17,10,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,10,7] [[1,5,10,4,18,12,8,5,3]]
    (by decide +kernel) (dead_all_cons checkedNode0241 rfl)

private theorem checkedNode0243 :
    Dead 3 [5,2,2,1,15,12,15,1,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,1,15] [[2,11,0,10,17,5,17,10,7]]
    (by decide +kernel) (dead_all_cons checkedNode0242 rfl)

private theorem checkedNode0244 :
    Dead 4 [10,4,4,3,11,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,4,10] [[5,2,2,1,15,12,15,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode0243 rfl)

private theorem checkedNode0245 :
    Dead 4 [10,4,4,3,11,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,4,11] [[5,2,2,1,15,12,15,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode0243 rfl)

private theorem checkedNode0246 :
    Dead 1 [1,5,10,4,18,12,8,5,12] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,5,12] []
    (by decide +kernel) rfl

private theorem checkedNode0247 :
    Dead 2 [2,11,0,10,17,5,17,11,4] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,11,4] [[1,5,10,4,18,12,8,5,12]]
    (by decide +kernel) (dead_all_cons checkedNode0246 rfl)

private theorem checkedNode0248 :
    Dead 3 [5,2,2,1,15,12,15,3,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,3,10] [[2,11,0,10,17,5,17,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode0247 rfl)

private theorem checkedNode0249 :
    Dead 4 [10,4,4,3,11,6,11,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,8,1] [[5,2,2,1,15,12,15,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode0248 rfl)

private theorem checkedNode0250 :
    Dead 2 [2,11,0,10,17,5,17,11,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,11,5] [[1,5,10,4,18,12,8,5,12]]
    (by decide +kernel) (dead_all_cons checkedNode0246 rfl)

private theorem checkedNode0251 :
    Dead 3 [5,2,2,1,15,12,15,3,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,3,11] [[2,11,0,10,17,5,17,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode0250 rfl)

private theorem checkedNode0252 :
    Dead 4 [10,4,4,3,11,6,11,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,8,2] [[5,2,2,1,15,12,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0251 rfl)

private theorem checkedNode0253 :
    Dead 4 [10,4,4,3,11,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,8,3] [[5,2,2,1,15,12,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0251 rfl)

private theorem checkedNode0254 :
    Dead 1 [1,5,10,4,18,12,8,5,13] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,5,13] []
    (by decide +kernel) rfl

private theorem checkedNode0255 :
    Dead 2 [2,11,0,10,17,5,17,11,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,11,7] [[1,5,10,4,18,12,8,5,13]]
    (by decide +kernel) (dead_all_cons checkedNode0254 rfl)

private theorem checkedNode0256 :
    Dead 3 [5,2,2,1,15,12,15,3,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,3,15] [[2,11,0,10,17,5,17,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0255 rfl)

private theorem checkedNode0257 :
    Dead 4 [10,4,4,3,11,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,8,10] [[5,2,2,1,15,12,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0256 rfl)

private theorem checkedNode0258 :
    Dead 4 [10,4,4,3,11,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,8,11] [[5,2,2,1,15,12,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0256 rfl)

private theorem checkedNode0259 :
    Dead 3 [5,2,2,1,15,12,15,3,16] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,3,16] [[2,11,0,10,17,5,17,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0255 rfl)

private theorem checkedNode0260 :
    Dead 4 [10,4,4,3,11,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,8,12] [[5,2,2,1,15,12,15,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode0259 rfl)

private theorem checkedNode0261 :
    Dead 1 [1,5,10,4,18,12,8,6,4] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,4] []
    (by decide +kernel) rfl

private theorem checkedNode0262 :
    Dead 2 [2,11,0,10,17,5,17,12,9] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,12,9] [[1,5,10,4,18,12,8,6,4]]
    (by decide +kernel) (dead_all_cons checkedNode0261 rfl)

private theorem checkedNode0263 :
    Dead 3 [5,2,2,1,15,12,15,6,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,6,0] [[2,11,0,10,17,5,17,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode0262 rfl)

private theorem checkedNode0264 :
    Dead 4 [10,4,4,3,11,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,13,1] [[5,2,2,1,15,12,15,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode0263 rfl)

private theorem checkedNode0265 :
    Dead 1 [1,5,10,4,18,12,8,6,5] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,5] []
    (by decide +kernel) rfl

private theorem checkedNode0266 :
    Dead 2 [2,11,0,10,17,5,17,12,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,12,10] [[1,5,10,4,18,12,8,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0265 rfl)

private theorem checkedNode0267 :
    Dead 3 [5,2,2,1,15,12,15,6,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,6,1] [[2,11,0,10,17,5,17,12,10]]
    (by decide +kernel) (dead_all_cons checkedNode0266 rfl)

private theorem checkedNode0268 :
    Dead 4 [10,4,4,3,11,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,13,2] [[5,2,2,1,15,12,15,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode0267 rfl)

private theorem checkedNode0269 :
    Dead 1 [1,5,10,4,18,12,8,6,6] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,6] []
    (by decide +kernel) rfl

private theorem checkedNode0270 :
    Dead 2 [2,11,0,10,17,5,17,12,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,12,12] [[1,5,10,4,18,12,8,6,6]]
    (by decide +kernel) (dead_all_cons checkedNode0269 rfl)

private theorem checkedNode0271 :
    Dead 3 [5,2,2,1,15,12,15,6,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,6,5] [[2,11,0,10,17,5,17,12,12]]
    (by decide +kernel) (dead_all_cons checkedNode0270 rfl)

private theorem checkedNode0272 :
    Dead 4 [10,4,4,3,11,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,13,10] [[5,2,2,1,15,12,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0271 rfl)

private theorem checkedNode0273 :
    Dead 4 [10,4,4,3,11,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,13,11] [[5,2,2,1,15,12,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0271 rfl)

private theorem checkedNode0274 :
    Dead 1 [1,5,10,4,18,12,8,6,9] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,9] []
    (by decide +kernel) rfl

private theorem checkedNode0275 :
    Dead 1 [1,5,10,4,18,12,8,6,14] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,14] []
    (by decide +kernel) rfl

private theorem checkedNode0276 :
    Dead 2 [2,11,0,10,17,5,17,13,9] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,13,9] [[1,5,10,4,18,12,8,6,9],[1,5,10,4,18,12,8,6,14]]
    (by decide +kernel) (dead_all_cons checkedNode0274 (dead_all_cons checkedNode0275 rfl))

private theorem checkedNode0277 :
    Dead 3 [5,2,2,1,15,12,15,8,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,8,0] [[2,11,0,10,17,5,17,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode0276 rfl)

private theorem checkedNode0278 :
    Dead 4 [10,4,4,3,11,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,17,1] [[5,2,2,1,15,12,15,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode0277 rfl)

private theorem checkedNode0279 :
    Dead 1 [1,5,10,4,18,12,8,6,15] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,15] []
    (by decide +kernel) rfl

private theorem checkedNode0280 :
    Dead 2 [2,11,0,10,17,5,17,13,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,13,10] [[1,5,10,4,18,12,8,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode0279 rfl)

private theorem checkedNode0281 :
    Dead 3 [5,2,2,1,15,12,15,8,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,8,1] [[2,11,0,10,17,5,17,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0280 rfl)

private theorem checkedNode0282 :
    Dead 4 [10,4,4,3,11,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,17,2] [[5,2,2,1,15,12,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0281 rfl)

private theorem checkedNode0283 :
    Dead 4 [10,4,4,3,11,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,17,3] [[5,2,2,1,15,12,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0281 rfl)

private theorem checkedNode0284 :
    Dead 1 [1,5,10,4,18,12,8,6,16] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,16] []
    (by decide +kernel) rfl

private theorem checkedNode0285 :
    Dead 2 [2,11,0,10,17,5,17,13,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,13,12] [[1,5,10,4,18,12,8,6,16]]
    (by decide +kernel) (dead_all_cons checkedNode0284 rfl)

private theorem checkedNode0286 :
    Dead 3 [5,2,2,1,15,12,15,8,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,8,5] [[2,11,0,10,17,5,17,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0285 rfl)

private theorem checkedNode0287 :
    Dead 4 [10,4,4,3,11,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,17,10] [[5,2,2,1,15,12,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0286 rfl)

private theorem checkedNode0288 :
    Dead 4 [10,4,4,3,11,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,17,11] [[5,2,2,1,15,12,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0286 rfl)

private theorem checkedNode0289 :
    Dead 3 [5,2,2,1,15,12,15,8,6] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,8,6] [[2,11,0,10,17,5,17,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0285 rfl)

private theorem checkedNode0290 :
    Dead 4 [10,4,4,3,11,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,17,12] [[5,2,2,1,15,12,15,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode0289 rfl)

private theorem checkedNode0291 :
    Dead 1 [1,5,10,4,18,12,8,6,17] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,17] []
    (by decide +kernel) rfl

private theorem checkedNode0292 :
    Dead 2 [2,11,0,10,17,5,17,13,15] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,13,15] [[1,5,10,4,18,12,8,6,17]]
    (by decide +kernel) (dead_all_cons checkedNode0291 rfl)

private theorem checkedNode0293 :
    Dead 3 [5,2,2,1,15,12,15,8,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,8,11] [[2,11,0,10,17,5,17,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0292 rfl)

private theorem checkedNode0294 :
    Dead 4 [10,4,4,3,11,6,11,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,18,3] [[5,2,2,1,15,12,15,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0293 rfl)

private theorem checkedNode0295 :
    Dead 3 [5,2,2,1,15,12,15,8,12] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,8,12] [[2,11,0,10,17,5,17,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0292 rfl)

private theorem checkedNode0296 :
    Dead 4 [10,4,4,3,11,6,11,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,18,4] [[5,2,2,1,15,12,15,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode0295 rfl)

private theorem checkedNode0297 :
    Dead 1 [1,5,10,4,18,12,8,6,18] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,12,8,6,18] []
    (by decide +kernel) rfl

private theorem checkedNode0298 :
    Dead 2 [2,11,0,10,17,5,17,13,17] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,5,17,13,17] [[1,5,10,4,18,12,8,6,18]]
    (by decide +kernel) (dead_all_cons checkedNode0297 rfl)

private theorem checkedNode0299 :
    Dead 3 [5,2,2,1,15,12,15,8,16] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,12,15,8,16] [[2,11,0,10,17,5,17,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode0298 rfl)

private theorem checkedNode0300 :
    Dead 4 [10,4,4,3,11,6,11,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,18,12] [[5,2,2,1,15,12,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0299 rfl)

private theorem checkedNode0301 :
    Dead 4 [10,4,4,3,11,6,11,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,6,11,18,13] [[5,2,2,1,15,12,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0299 rfl)

private theorem checkedNode0302 :
    Dead 1 [1,5,10,4,18,13,9,12,9] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,12,9] []
    (by decide +kernel) rfl

private theorem checkedNode0303 :
    Dead 2 [2,11,0,10,17,8,0,6,0] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,6,0] [[1,5,10,4,18,13,9,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode0302 rfl)

private theorem checkedNode0304 :
    Dead 3 [5,2,2,1,15,17,0,12,0] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,12,0] [[2,11,0,10,17,8,0,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode0303 rfl)

private theorem checkedNode0305 :
    Dead 4 [10,4,4,3,11,15,2,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,4,1] [[5,2,2,1,15,17,0,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode0304 rfl)

private theorem checkedNode0306 :
    Dead 4 [10,4,4,3,11,15,2,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,4,2] [[5,2,2,1,15,17,0,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode0304 rfl)

private theorem checkedNode0307 :
    Dead 1 [1,5,10,4,18,13,9,12,10] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,12,10] []
    (by decide +kernel) rfl

private theorem checkedNode0308 :
    Dead 2 [2,11,0,10,17,8,0,6,2] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,6,2] [[1,5,10,4,18,13,9,12,10]]
    (by decide +kernel) (dead_all_cons checkedNode0307 rfl)

private theorem checkedNode0309 :
    Dead 3 [5,2,2,1,15,17,0,12,4] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,12,4] [[2,11,0,10,17,8,0,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode0308 rfl)

private theorem checkedNode0310 :
    Dead 4 [10,4,4,3,11,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,4,10] [[5,2,2,1,15,17,0,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode0309 rfl)

private theorem checkedNode0311 :
    Dead 3 [5,2,2,1,15,17,0,12,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,12,5] [[2,11,0,10,17,8,0,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode0308 rfl)

private theorem checkedNode0312 :
    Dead 4 [10,4,4,3,11,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,4,11] [[5,2,2,1,15,17,0,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode0311 rfl)

private theorem checkedNode0313 :
    Dead 1 [1,5,10,4,18,13,9,13,0] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,13,0] []
    (by decide +kernel) rfl

private theorem checkedNode0314 :
    Dead 2 [2,11,0,10,17,8,0,7,2] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,7,2] [[1,5,10,4,18,13,9,13,0]]
    (by decide +kernel) (dead_all_cons checkedNode0313 rfl)

private theorem checkedNode0315 :
    Dead 3 [5,2,2,1,15,17,0,14,4] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,14,4] [[2,11,0,10,17,8,0,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode0314 rfl)

private theorem checkedNode0316 :
    Dead 4 [10,4,4,3,11,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,8,10] [[5,2,2,1,15,17,0,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode0315 rfl)

private theorem checkedNode0317 :
    Dead 3 [5,2,2,1,15,17,0,14,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,14,5] [[2,11,0,10,17,8,0,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode0314 rfl)

private theorem checkedNode0318 :
    Dead 4 [10,4,4,3,11,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,8,11] [[5,2,2,1,15,17,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode0317 rfl)

private theorem checkedNode0319 :
    Dead 4 [10,4,4,3,11,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,8,12] [[5,2,2,1,15,17,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode0317 rfl)

private theorem checkedNode0320 :
    Dead 1 [1,5,10,4,18,13,9,11,17] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,11,17] []
    (by decide +kernel) rfl

private theorem checkedNode0321 :
    Dead 2 [2,11,0,10,17,8,0,4,15] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,4,15] [[1,5,10,4,18,13,9,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode0320 rfl)

private theorem checkedNode0322 :
    Dead 3 [5,2,2,1,15,17,0,9,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,9,11] [[2,11,0,10,17,8,0,4,15]]
    (by decide +kernel) (dead_all_cons checkedNode0321 rfl)

private theorem checkedNode0323 :
    Dead 1 [1,5,10,4,18,13,9,13,2] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,13,2] []
    (by decide +kernel) rfl

private theorem checkedNode0324 :
    Dead 2 [2,11,0,10,17,8,0,7,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,7,5] [[1,5,10,4,18,13,9,13,2]]
    (by decide +kernel) (dead_all_cons checkedNode0323 rfl)

private theorem checkedNode0325 :
    Dead 3 [5,2,2,1,15,17,0,14,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,14,11] [[2,11,0,10,17,8,0,7,5]]
    (by decide +kernel) (dead_all_cons checkedNode0324 rfl)

private theorem checkedNode0326 :
    Dead 4 [10,4,4,3,11,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,9,3] [[5,2,2,1,15,17,0,9,11],[5,2,2,1,15,17,0,14,11]]
    (by decide +kernel) (dead_all_cons checkedNode0322 (dead_all_cons checkedNode0325 rfl))

private theorem checkedNode0327 :
    Dead 2 [2,11,0,10,17,8,0,4,16] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,4,16] [[1,5,10,4,18,13,9,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode0320 rfl)

private theorem checkedNode0328 :
    Dead 3 [5,2,2,1,15,17,0,9,12] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,9,12] [[2,11,0,10,17,8,0,4,16]]
    (by decide +kernel) (dead_all_cons checkedNode0327 rfl)

private theorem checkedNode0329 :
    Dead 4 [10,4,4,3,11,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,9,4] [[5,2,2,1,15,17,0,9,12],[5,2,2,1,15,17,0,14,11]]
    (by decide +kernel) (dead_all_cons checkedNode0328 (dead_all_cons checkedNode0325 rfl))

private theorem checkedNode0330 :
    Dead 1 [1,5,10,4,18,13,9,13,12] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,13,12] []
    (by decide +kernel) rfl

private theorem checkedNode0331 :
    Dead 2 [2,11,0,10,17,8,0,8,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,8,5] [[1,5,10,4,18,13,9,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0330 rfl)

private theorem checkedNode0332 :
    Dead 3 [5,2,2,1,15,17,0,16,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,16,10] [[2,11,0,10,17,8,0,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0331 rfl)

private theorem checkedNode0333 :
    Dead 4 [10,4,4,3,11,15,2,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,13,1] [[5,2,2,1,15,17,0,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode0332 rfl)

private theorem checkedNode0334 :
    Dead 4 [10,4,4,3,11,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,13,2] [[5,2,2,1,15,17,0,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode0332 rfl)

private theorem checkedNode0335 :
    Dead 1 [1,5,10,4,18,13,9,13,13] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,13,13] []
    (by decide +kernel) rfl

private theorem checkedNode0336 :
    Dead 2 [2,11,0,10,17,8,0,8,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,8,7] [[1,5,10,4,18,13,9,13,13]]
    (by decide +kernel) (dead_all_cons checkedNode0335 rfl)

private theorem checkedNode0337 :
    Dead 3 [5,2,2,1,15,17,0,16,14] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,16,14] [[2,11,0,10,17,8,0,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode0336 rfl)

private theorem checkedNode0338 :
    Dead 4 [10,4,4,3,11,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,13,10] [[5,2,2,1,15,17,0,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode0337 rfl)

private theorem checkedNode0339 :
    Dead 3 [5,2,2,1,15,17,0,16,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,16,15] [[2,11,0,10,17,8,0,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode0336 rfl)

private theorem checkedNode0340 :
    Dead 4 [10,4,4,3,11,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,13,11] [[5,2,2,1,15,17,0,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode0339 rfl)

private theorem checkedNode0341 :
    Dead 1 [1,5,10,4,18,13,9,14,2] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,14,2] []
    (by decide +kernel) rfl

private theorem checkedNode0342 :
    Dead 2 [2,11,0,10,17,8,0,9,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,9,5] [[1,5,10,4,18,13,9,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode0341 rfl)

private theorem checkedNode0343 :
    Dead 3 [5,2,2,1,15,17,0,18,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,18,10] [[2,11,0,10,17,8,0,9,5]]
    (by decide +kernel) (dead_all_cons checkedNode0342 rfl)

private theorem checkedNode0344 :
    Dead 4 [10,4,4,3,11,15,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,17,1] [[5,2,2,1,15,17,0,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0343 rfl)

private theorem checkedNode0345 :
    Dead 4 [10,4,4,3,11,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,17,2] [[5,2,2,1,15,17,0,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0343 rfl)

private theorem checkedNode0346 :
    Dead 3 [5,2,2,1,15,17,0,18,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,18,11] [[2,11,0,10,17,8,0,9,5]]
    (by decide +kernel) (dead_all_cons checkedNode0342 rfl)

private theorem checkedNode0347 :
    Dead 4 [10,4,4,3,11,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,17,3] [[5,2,2,1,15,17,0,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0346 rfl)

private theorem checkedNode0348 :
    Dead 1 [1,5,10,4,18,13,9,14,3] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,9,14,3] []
    (by decide +kernel) rfl

private theorem checkedNode0349 :
    Dead 2 [2,11,0,10,17,8,0,9,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,0,9,7] [[1,5,10,4,18,13,9,14,3]]
    (by decide +kernel) (dead_all_cons checkedNode0348 rfl)

private theorem checkedNode0350 :
    Dead 3 [5,2,2,1,15,17,0,18,14] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,18,14] [[2,11,0,10,17,8,0,9,7]]
    (by decide +kernel) (dead_all_cons checkedNode0349 rfl)

private theorem checkedNode0351 :
    Dead 4 [10,4,4,3,11,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,17,10] [[5,2,2,1,15,17,0,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode0350 rfl)

private theorem checkedNode0352 :
    Dead 3 [5,2,2,1,15,17,0,18,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,0,18,15] [[2,11,0,10,17,8,0,9,7]]
    (by decide +kernel) (dead_all_cons checkedNode0349 rfl)

private theorem checkedNode0353 :
    Dead 4 [10,4,4,3,11,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,17,11] [[5,2,2,1,15,17,0,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0352 rfl)

private theorem checkedNode0354 :
    Dead 4 [10,4,4,3,11,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,2,17,12] [[5,2,2,1,15,17,0,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0352 rfl)

private theorem checkedNode0355 :
    Dead 1 [1,5,10,4,18,13,10,15,0] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,15,0] []
    (by decide +kernel) rfl

private theorem checkedNode0356 :
    Dead 2 [2,11,0,10,17,8,2,11,2] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,11,2] [[1,5,10,4,18,13,10,15,0]]
    (by decide +kernel) (dead_all_cons checkedNode0355 rfl)

private theorem checkedNode0357 :
    Dead 3 [5,2,2,1,15,17,5,2,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,2,5] [[2,11,0,10,17,8,2,11,2]]
    (by decide +kernel) (dead_all_cons checkedNode0356 rfl)

private theorem checkedNode0358 :
    Dead 4 [10,4,4,3,11,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,4,10] [[5,2,2,1,15,17,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode0357 rfl)

private theorem checkedNode0359 :
    Dead 4 [10,4,4,3,11,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,4,11] [[5,2,2,1,15,17,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode0357 rfl)

private theorem checkedNode0360 :
    Dead 1 [1,5,10,4,18,13,10,15,9] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,15,9] []
    (by decide +kernel) rfl

private theorem checkedNode0361 :
    Dead 2 [2,11,0,10,17,8,2,12,0] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,12,0] [[1,5,10,4,18,13,10,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode0360 rfl)

private theorem checkedNode0362 :
    Dead 3 [5,2,2,1,15,17,5,4,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,4,1] [[2,11,0,10,17,8,2,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode0361 rfl)

private theorem checkedNode0363 :
    Dead 4 [10,4,4,3,11,15,11,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,8,2] [[5,2,2,1,15,17,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode0362 rfl)

private theorem checkedNode0364 :
    Dead 4 [10,4,4,3,11,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,8,3] [[5,2,2,1,15,17,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode0362 rfl)

private theorem checkedNode0365 :
    Dead 1 [1,5,10,4,18,13,10,15,10] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,15,10] []
    (by decide +kernel) rfl

private theorem checkedNode0366 :
    Dead 2 [2,11,0,10,17,8,2,12,2] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,12,2] [[1,5,10,4,18,13,10,15,10]]
    (by decide +kernel) (dead_all_cons checkedNode0365 rfl)

private theorem checkedNode0367 :
    Dead 3 [5,2,2,1,15,17,5,4,5] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,4,5] [[2,11,0,10,17,8,2,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode0366 rfl)

private theorem checkedNode0368 :
    Dead 4 [10,4,4,3,11,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,8,10] [[5,2,2,1,15,17,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0367 rfl)

private theorem checkedNode0369 :
    Dead 4 [10,4,4,3,11,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,8,11] [[5,2,2,1,15,17,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0367 rfl)

private theorem checkedNode0370 :
    Dead 3 [5,2,2,1,15,17,5,4,6] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,4,6] [[2,11,0,10,17,8,2,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode0366 rfl)

private theorem checkedNode0371 :
    Dead 4 [10,4,4,3,11,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,8,12] [[5,2,2,1,15,17,5,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode0370 rfl)

private theorem checkedNode0372 :
    Dead 1 [1,5,10,4,18,13,10,16,1] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,16,1] []
    (by decide +kernel) rfl

private theorem checkedNode0373 :
    Dead 2 [2,11,0,10,17,8,2,13,4] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,13,4] [[1,5,10,4,18,13,10,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode0372 rfl)

private theorem checkedNode0374 :
    Dead 3 [5,2,2,1,15,17,5,6,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,6,10] [[2,11,0,10,17,8,2,13,4]]
    (by decide +kernel) (dead_all_cons checkedNode0373 rfl)

private theorem checkedNode0375 :
    Dead 4 [10,4,4,3,11,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,13,1] [[5,2,2,1,15,17,5,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode0374 rfl)

private theorem checkedNode0376 :
    Dead 1 [1,5,10,4,18,13,10,16,2] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,16,2] []
    (by decide +kernel) rfl

private theorem checkedNode0377 :
    Dead 2 [2,11,0,10,17,8,2,13,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,13,5] [[1,5,10,4,18,13,10,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode0376 rfl)

private theorem checkedNode0378 :
    Dead 3 [5,2,2,1,15,17,5,6,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,6,11] [[2,11,0,10,17,8,2,13,5]]
    (by decide +kernel) (dead_all_cons checkedNode0377 rfl)

private theorem checkedNode0379 :
    Dead 4 [10,4,4,3,11,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,13,2] [[5,2,2,1,15,17,5,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode0378 rfl)

private theorem checkedNode0380 :
    Dead 1 [1,5,10,4,18,13,10,16,3] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,16,3] []
    (by decide +kernel) rfl

private theorem checkedNode0381 :
    Dead 2 [2,11,0,10,17,8,2,13,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,13,7] [[1,5,10,4,18,13,10,16,3]]
    (by decide +kernel) (dead_all_cons checkedNode0380 rfl)

private theorem checkedNode0382 :
    Dead 3 [5,2,2,1,15,17,5,6,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,6,15] [[2,11,0,10,17,8,2,13,7]]
    (by decide +kernel) (dead_all_cons checkedNode0381 rfl)

private theorem checkedNode0383 :
    Dead 4 [10,4,4,3,11,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,13,10] [[5,2,2,1,15,17,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode0382 rfl)

private theorem checkedNode0384 :
    Dead 4 [10,4,4,3,11,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,13,11] [[5,2,2,1,15,17,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode0382 rfl)

private theorem checkedNode0385 :
    Dead 1 [1,5,10,4,18,13,10,16,11] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,16,11] []
    (by decide +kernel) rfl

private theorem checkedNode0386 :
    Dead 2 [2,11,0,10,17,8,2,14,4] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,14,4] [[1,5,10,4,18,13,10,16,11]]
    (by decide +kernel) (dead_all_cons checkedNode0385 rfl)

private theorem checkedNode0387 :
    Dead 3 [5,2,2,1,15,17,5,8,10] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,8,10] [[2,11,0,10,17,8,2,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode0386 rfl)

private theorem checkedNode0388 :
    Dead 4 [10,4,4,3,11,15,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,17,1] [[5,2,2,1,15,17,5,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode0387 rfl)

private theorem checkedNode0389 :
    Dead 1 [1,5,10,4,18,13,10,16,12] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,16,12] []
    (by decide +kernel) rfl

private theorem checkedNode0390 :
    Dead 2 [2,11,0,10,17,8,2,14,5] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,14,5] [[1,5,10,4,18,13,10,16,12]]
    (by decide +kernel) (dead_all_cons checkedNode0389 rfl)

private theorem checkedNode0391 :
    Dead 3 [5,2,2,1,15,17,5,8,11] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,8,11] [[2,11,0,10,17,8,2,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode0390 rfl)

private theorem checkedNode0392 :
    Dead 4 [10,4,4,3,11,15,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,17,2] [[5,2,2,1,15,17,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0391 rfl)

private theorem checkedNode0393 :
    Dead 4 [10,4,4,3,11,15,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,17,3] [[5,2,2,1,15,17,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0391 rfl)

private theorem checkedNode0394 :
    Dead 1 [1,5,10,4,18,13,10,16,13] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,16,13] []
    (by decide +kernel) rfl

private theorem checkedNode0395 :
    Dead 2 [2,11,0,10,17,8,2,14,7] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,14,7] [[1,5,10,4,18,13,10,16,13]]
    (by decide +kernel) (dead_all_cons checkedNode0394 rfl)

private theorem checkedNode0396 :
    Dead 3 [5,2,2,1,15,17,5,8,15] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,8,15] [[2,11,0,10,17,8,2,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode0395 rfl)

private theorem checkedNode0397 :
    Dead 4 [10,4,4,3,11,15,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,17,10] [[5,2,2,1,15,17,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0396 rfl)

private theorem checkedNode0398 :
    Dead 4 [10,4,4,3,11,15,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,17,11] [[5,2,2,1,15,17,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0396 rfl)

private theorem checkedNode0399 :
    Dead 3 [5,2,2,1,15,17,5,8,16] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,8,16] [[2,11,0,10,17,8,2,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode0395 rfl)

private theorem checkedNode0400 :
    Dead 4 [10,4,4,3,11,15,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,17,12] [[5,2,2,1,15,17,5,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0399 rfl)

private theorem checkedNode0401 :
    Dead 1 [1,5,10,4,18,13,10,14,4] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,14,4] []
    (by decide +kernel) rfl

private theorem checkedNode0402 :
    Dead 2 [2,11,0,10,17,8,2,9,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,9,10] [[1,5,10,4,18,13,10,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode0401 rfl)

private theorem checkedNode0403 :
    Dead 1 [1,5,10,4,18,13,10,16,14] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode0404 :
    Dead 2 [2,11,0,10,17,8,2,14,10] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,14,10] [[1,5,10,4,18,13,10,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode0403 rfl)

private theorem checkedNode0405 :
    Dead 3 [5,2,2,1,15,17,5,9,1] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,9,1] [[2,11,0,10,17,8,2,9,10],[2,11,0,10,17,8,2,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode0402 (dead_all_cons checkedNode0404 rfl))

private theorem checkedNode0406 :
    Dead 4 [10,4,4,3,11,15,11,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,18,3] [[5,2,2,1,15,17,5,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0405 rfl)

private theorem checkedNode0407 :
    Dead 1 [1,5,10,4,18,13,10,14,5] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,14,5] []
    (by decide +kernel) rfl

private theorem checkedNode0408 :
    Dead 2 [2,11,0,10,17,8,2,9,11] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,9,11] [[1,5,10,4,18,13,10,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode0407 rfl)

private theorem checkedNode0409 :
    Dead 3 [5,2,2,1,15,17,5,9,2] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,9,2] [[2,11,0,10,17,8,2,9,11],[2,11,0,10,17,8,2,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode0408 (dead_all_cons checkedNode0404 rfl))

private theorem checkedNode0410 :
    Dead 4 [10,4,4,3,11,15,11,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,18,4] [[5,2,2,1,15,17,5,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode0409 rfl)

private theorem checkedNode0411 :
    Dead 1 [1,5,10,4,18,13,10,14,6] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,14,6] []
    (by decide +kernel) rfl

private theorem checkedNode0412 :
    Dead 2 [2,11,0,10,17,8,2,9,13] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,9,13] [[1,5,10,4,18,13,10,14,6]]
    (by decide +kernel) (dead_all_cons checkedNode0411 rfl)

private theorem checkedNode0413 :
    Dead 1 [1,5,10,4,18,13,10,16,15] = true :=
  dead_succ_of_cover 0 [1,5,10,4,18,13,10,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode0414 :
    Dead 2 [2,11,0,10,17,8,2,14,12] = true :=
  dead_succ_of_cover 1 [2,11,0,10,17,8,2,14,12] [[1,5,10,4,18,13,10,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode0413 rfl)

private theorem checkedNode0415 :
    Dead 3 [5,2,2,1,15,17,5,9,6] = true :=
  dead_succ_of_cover 2 [5,2,2,1,15,17,5,9,6] [[2,11,0,10,17,8,2,9,13],[2,11,0,10,17,8,2,14,12]]
    (by decide +kernel) (dead_all_cons checkedNode0412 (dead_all_cons checkedNode0414 rfl))

private theorem checkedNode0416 :
    Dead 4 [10,4,4,3,11,15,11,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,18,12] [[5,2,2,1,15,17,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode0415 rfl)

private theorem checkedNode0417 :
    Dead 4 [10,4,4,3,11,15,11,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,3,11,15,11,18,13] [[5,2,2,1,15,17,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode0415 rfl)

private theorem checkedNode0418 :
    Dead 1 [1,5,10,6,0,0,15,4,9] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,4,9] []
    (by decide +kernel) rfl

private theorem checkedNode0419 :
    Dead 1 [1,5,10,6,0,0,15,4,14] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,4,14] []
    (by decide +kernel) rfl

private theorem checkedNode0420 :
    Dead 2 [2,11,0,13,0,1,10,10,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,10,9] [[1,5,10,6,0,0,15,4,9],[1,5,10,6,0,0,15,4,14]]
    (by decide +kernel) (dead_all_cons checkedNode0418 (dead_all_cons checkedNode0419 rfl))

private theorem checkedNode0421 :
    Dead 3 [5,2,2,6,1,3,1,2,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,2,0] [[2,11,0,13,0,1,10,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode0420 rfl)

private theorem checkedNode0422 :
    Dead 4 [10,4,4,12,2,6,2,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,4,1] [[5,2,2,6,1,3,1,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode0421 rfl)

private theorem checkedNode0423 :
    Dead 1 [1,5,10,6,0,0,15,4,15] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,4,15] []
    (by decide +kernel) rfl

private theorem checkedNode0424 :
    Dead 2 [2,11,0,13,0,1,10,10,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,10,10] [[1,5,10,6,0,0,15,4,15]]
    (by decide +kernel) (dead_all_cons checkedNode0423 rfl)

private theorem checkedNode0425 :
    Dead 3 [5,2,2,6,1,3,1,2,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,2,1] [[2,11,0,13,0,1,10,10,10]]
    (by decide +kernel) (dead_all_cons checkedNode0424 rfl)

private theorem checkedNode0426 :
    Dead 4 [10,4,4,12,2,6,2,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,4,2] [[5,2,2,6,1,3,1,2,1]]
    (by decide +kernel) (dead_all_cons checkedNode0425 rfl)

private theorem checkedNode0427 :
    Dead 1 [1,5,10,6,0,0,15,4,16] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,4,16] []
    (by decide +kernel) rfl

private theorem checkedNode0428 :
    Dead 2 [2,11,0,13,0,1,10,10,12] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,10,12] [[1,5,10,6,0,0,15,4,16]]
    (by decide +kernel) (dead_all_cons checkedNode0427 rfl)

private theorem checkedNode0429 :
    Dead 3 [5,2,2,6,1,3,1,2,5] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,2,5] [[2,11,0,13,0,1,10,10,12]]
    (by decide +kernel) (dead_all_cons checkedNode0428 rfl)

private theorem checkedNode0430 :
    Dead 4 [10,4,4,12,2,6,2,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,4,10] [[5,2,2,6,1,3,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode0429 rfl)

private theorem checkedNode0431 :
    Dead 4 [10,4,4,12,2,6,2,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,4,11] [[5,2,2,6,1,3,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode0429 rfl)

private theorem checkedNode0432 :
    Dead 1 [1,5,10,6,0,0,15,5,4] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,5,4] []
    (by decide +kernel) rfl

private theorem checkedNode0433 :
    Dead 2 [2,11,0,13,0,1,10,11,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,11,9] [[1,5,10,6,0,0,15,5,4]]
    (by decide +kernel) (dead_all_cons checkedNode0432 rfl)

private theorem checkedNode0434 :
    Dead 3 [5,2,2,6,1,3,1,4,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,4,0] [[2,11,0,13,0,1,10,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode0433 rfl)

private theorem checkedNode0435 :
    Dead 4 [10,4,4,12,2,6,2,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,8,1] [[5,2,2,6,1,3,1,4,0]]
    (by decide +kernel) (dead_all_cons checkedNode0434 rfl)

private theorem checkedNode0436 :
    Dead 1 [1,5,10,6,0,0,15,5,5] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,5,5] []
    (by decide +kernel) rfl

private theorem checkedNode0437 :
    Dead 2 [2,11,0,13,0,1,10,11,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,11,10] [[1,5,10,6,0,0,15,5,5]]
    (by decide +kernel) (dead_all_cons checkedNode0436 rfl)

private theorem checkedNode0438 :
    Dead 3 [5,2,2,6,1,3,1,4,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,4,1] [[2,11,0,13,0,1,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0437 rfl)

private theorem checkedNode0439 :
    Dead 4 [10,4,4,12,2,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,8,2] [[5,2,2,6,1,3,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode0438 rfl)

private theorem checkedNode0440 :
    Dead 4 [10,4,4,12,2,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,8,3] [[5,2,2,6,1,3,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode0438 rfl)

private theorem checkedNode0441 :
    Dead 1 [1,5,10,6,0,0,15,5,6] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,5,6] []
    (by decide +kernel) rfl

private theorem checkedNode0442 :
    Dead 2 [2,11,0,13,0,1,10,11,12] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,11,12] [[1,5,10,6,0,0,15,5,6]]
    (by decide +kernel) (dead_all_cons checkedNode0441 rfl)

private theorem checkedNode0443 :
    Dead 3 [5,2,2,6,1,3,1,4,5] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,4,5] [[2,11,0,13,0,1,10,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode0442 rfl)

private theorem checkedNode0444 :
    Dead 4 [10,4,4,12,2,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,8,10] [[5,2,2,6,1,3,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0443 rfl)

private theorem checkedNode0445 :
    Dead 4 [10,4,4,12,2,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,8,11] [[5,2,2,6,1,3,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0443 rfl)

private theorem checkedNode0446 :
    Dead 3 [5,2,2,6,1,3,1,4,6] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,4,6] [[2,11,0,13,0,1,10,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode0442 rfl)

private theorem checkedNode0447 :
    Dead 4 [10,4,4,12,2,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,8,12] [[5,2,2,6,1,3,1,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode0446 rfl)

private theorem checkedNode0448 :
    Dead 1 [1,5,10,6,0,0,15,5,7] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,5,7] []
    (by decide +kernel) rfl

private theorem checkedNode0449 :
    Dead 2 [2,11,0,13,0,1,10,11,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,11,15] [[1,5,10,6,0,0,15,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode0448 rfl)

private theorem checkedNode0450 :
    Dead 3 [5,2,2,6,1,3,1,4,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,4,11] [[2,11,0,13,0,1,10,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode0449 rfl)

private theorem checkedNode0451 :
    Dead 4 [10,4,4,12,2,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,9,3] [[5,2,2,6,1,3,1,4,11]]
    (by decide +kernel) (dead_all_cons checkedNode0450 rfl)

private theorem checkedNode0452 :
    Dead 3 [5,2,2,6,1,3,1,4,12] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,4,12] [[2,11,0,13,0,1,10,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode0449 rfl)

private theorem checkedNode0453 :
    Dead 4 [10,4,4,12,2,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,9,4] [[5,2,2,6,1,3,1,4,12]]
    (by decide +kernel) (dead_all_cons checkedNode0452 rfl)

private theorem checkedNode0454 :
    Dead 1 [1,5,10,6,0,0,15,5,17] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,5,17] []
    (by decide +kernel) rfl

private theorem checkedNode0455 :
    Dead 2 [2,11,0,13,0,1,10,12,14] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,12,14] [[1,5,10,6,0,0,15,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode0454 rfl)

private theorem checkedNode0456 :
    Dead 3 [5,2,2,6,1,3,1,6,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,6,10] [[2,11,0,13,0,1,10,12,14]]
    (by decide +kernel) (dead_all_cons checkedNode0455 rfl)

private theorem checkedNode0457 :
    Dead 4 [10,4,4,12,2,6,2,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,13,1] [[5,2,2,6,1,3,1,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode0456 rfl)

private theorem checkedNode0458 :
    Dead 2 [2,11,0,13,0,1,10,12,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,12,15] [[1,5,10,6,0,0,15,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode0454 rfl)

private theorem checkedNode0459 :
    Dead 3 [5,2,2,6,1,3,1,6,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,6,11] [[2,11,0,13,0,1,10,12,15]]
    (by decide +kernel) (dead_all_cons checkedNode0458 rfl)

private theorem checkedNode0460 :
    Dead 4 [10,4,4,12,2,6,2,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,13,2] [[5,2,2,6,1,3,1,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode0459 rfl)

private theorem checkedNode0461 :
    Dead 1 [1,5,10,6,0,0,15,5,18] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,5,18] []
    (by decide +kernel) rfl

private theorem checkedNode0462 :
    Dead 2 [2,11,0,13,0,1,10,12,17] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,12,17] [[1,5,10,6,0,0,15,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode0461 rfl)

private theorem checkedNode0463 :
    Dead 3 [5,2,2,6,1,3,1,6,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,6,15] [[2,11,0,13,0,1,10,12,17]]
    (by decide +kernel) (dead_all_cons checkedNode0462 rfl)

private theorem checkedNode0464 :
    Dead 4 [10,4,4,12,2,6,2,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,13,10] [[5,2,2,6,1,3,1,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode0463 rfl)

private theorem checkedNode0465 :
    Dead 4 [10,4,4,12,2,6,2,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,13,11] [[5,2,2,6,1,3,1,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode0463 rfl)

private theorem checkedNode0466 :
    Dead 1 [1,5,10,6,0,0,15,6,7] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,6,7] []
    (by decide +kernel) rfl

private theorem checkedNode0467 :
    Dead 2 [2,11,0,13,0,1,10,13,14] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,13,14] [[1,5,10,6,0,0,15,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode0466 rfl)

private theorem checkedNode0468 :
    Dead 3 [5,2,2,6,1,3,1,8,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,8,10] [[2,11,0,13,0,1,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode0467 rfl)

private theorem checkedNode0469 :
    Dead 4 [10,4,4,12,2,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,17,1] [[5,2,2,6,1,3,1,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode0468 rfl)

private theorem checkedNode0470 :
    Dead 2 [2,11,0,13,0,1,10,13,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,13,15] [[1,5,10,6,0,0,15,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode0466 rfl)

private theorem checkedNode0471 :
    Dead 3 [5,2,2,6,1,3,1,8,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,8,11] [[2,11,0,13,0,1,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0470 rfl)

private theorem checkedNode0472 :
    Dead 4 [10,4,4,12,2,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,17,2] [[5,2,2,6,1,3,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0471 rfl)

private theorem checkedNode0473 :
    Dead 4 [10,4,4,12,2,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,17,3] [[5,2,2,6,1,3,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0471 rfl)

private theorem checkedNode0474 :
    Dead 1 [1,5,10,6,0,0,15,6,8] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,6,8] []
    (by decide +kernel) rfl

private theorem checkedNode0475 :
    Dead 2 [2,11,0,13,0,1,10,13,17] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,13,17] [[1,5,10,6,0,0,15,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode0474 rfl)

private theorem checkedNode0476 :
    Dead 3 [5,2,2,6,1,3,1,8,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,8,15] [[2,11,0,13,0,1,10,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode0475 rfl)

private theorem checkedNode0477 :
    Dead 4 [10,4,4,12,2,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,17,10] [[5,2,2,6,1,3,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0476 rfl)

private theorem checkedNode0478 :
    Dead 4 [10,4,4,12,2,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,17,11] [[5,2,2,6,1,3,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0476 rfl)

private theorem checkedNode0479 :
    Dead 3 [5,2,2,6,1,3,1,8,16] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,8,16] [[2,11,0,13,0,1,10,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode0475 rfl)

private theorem checkedNode0480 :
    Dead 4 [10,4,4,12,2,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,17,12] [[5,2,2,6,1,3,1,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0479 rfl)

private theorem checkedNode0481 :
    Dead 1 [1,5,10,6,0,0,15,6,10] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,6,10] []
    (by decide +kernel) rfl

private theorem checkedNode0482 :
    Dead 2 [2,11,0,13,0,1,10,14,0] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,14,0] [[1,5,10,6,0,0,15,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode0481 rfl)

private theorem checkedNode0483 :
    Dead 3 [5,2,2,6,1,3,1,9,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,9,1] [[2,11,0,13,0,1,10,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode0482 rfl)

private theorem checkedNode0484 :
    Dead 4 [10,4,4,12,2,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,18,3] [[5,2,2,6,1,3,1,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0483 rfl)

private theorem checkedNode0485 :
    Dead 3 [5,2,2,6,1,3,1,9,2] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,9,2] [[2,11,0,13,0,1,10,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode0482 rfl)

private theorem checkedNode0486 :
    Dead 4 [10,4,4,12,2,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,18,4] [[5,2,2,6,1,3,1,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode0485 rfl)

private theorem checkedNode0487 :
    Dead 1 [1,5,10,6,0,0,15,6,11] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,15,6,11] []
    (by decide +kernel) rfl

private theorem checkedNode0488 :
    Dead 2 [2,11,0,13,0,1,10,14,2] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,10,14,2] [[1,5,10,6,0,0,15,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode0487 rfl)

private theorem checkedNode0489 :
    Dead 3 [5,2,2,6,1,3,1,9,6] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,1,9,6] [[2,11,0,13,0,1,10,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode0488 rfl)

private theorem checkedNode0490 :
    Dead 4 [10,4,4,12,2,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,18,12] [[5,2,2,6,1,3,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode0489 rfl)

private theorem checkedNode0491 :
    Dead 4 [10,4,4,12,2,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,2,18,13] [[5,2,2,6,1,3,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode0489 rfl)

private theorem checkedNode0492 :
    Dead 1 [1,5,10,6,0,0,16,7,4] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,16,7,4] []
    (by decide +kernel) rfl

private theorem checkedNode0493 :
    Dead 2 [2,11,0,13,0,1,12,15,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,12,15,9] [[1,5,10,6,0,0,16,7,4]]
    (by decide +kernel) (dead_all_cons checkedNode0492 rfl)

private theorem checkedNode0494 :
    Dead 3 [5,2,2,6,1,3,5,12,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,5,12,0] [[2,11,0,13,0,1,12,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode0493 rfl)

private theorem checkedNode0495 :
    Dead 4 [10,4,4,12,2,6,11,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,4,1] [[5,2,2,6,1,3,5,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode0494 rfl)

private theorem checkedNode0496 :
    Dead 4 [10,4,4,12,2,6,11,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,4,2] [[5,2,2,6,1,3,5,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode0494 rfl)

private theorem checkedNode0497 :
    Dead 1 [1,5,10,6,0,0,16,7,9] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,16,7,9] []
    (by decide +kernel) rfl

private theorem checkedNode0498 :
    Dead 1 [1,5,10,6,0,0,16,7,14] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,16,7,14] []
    (by decide +kernel) rfl

private theorem checkedNode0499 :
    Dead 2 [2,11,0,13,0,1,12,16,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,12,16,9] [[1,5,10,6,0,0,16,7,9],[1,5,10,6,0,0,16,7,14]]
    (by decide +kernel) (dead_all_cons checkedNode0497 (dead_all_cons checkedNode0498 rfl))

private theorem checkedNode0500 :
    Dead 3 [5,2,2,6,1,3,5,14,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,5,14,0] [[2,11,0,13,0,1,12,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode0499 rfl)

private theorem checkedNode0501 :
    Dead 4 [10,4,4,12,2,6,11,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,8,1] [[5,2,2,6,1,3,5,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode0500 rfl)

private theorem checkedNode0502 :
    Dead 1 [1,5,10,6,0,0,16,8,7] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,16,8,7] []
    (by decide +kernel) rfl

private theorem checkedNode0503 :
    Dead 2 [2,11,0,13,0,1,12,17,14] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,12,17,14] [[1,5,10,6,0,0,16,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode0502 rfl)

private theorem checkedNode0504 :
    Dead 3 [5,2,2,6,1,3,5,16,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,5,16,10] [[2,11,0,13,0,1,12,17,14]]
    (by decide +kernel) (dead_all_cons checkedNode0503 rfl)

private theorem checkedNode0505 :
    Dead 4 [10,4,4,12,2,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,13,1] [[5,2,2,6,1,3,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode0504 rfl)

private theorem checkedNode0506 :
    Dead 4 [10,4,4,12,2,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,13,2] [[5,2,2,6,1,3,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode0504 rfl)

private theorem checkedNode0507 :
    Dead 1 [1,5,10,6,0,0,16,8,17] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,16,8,17] []
    (by decide +kernel) rfl

private theorem checkedNode0508 :
    Dead 2 [2,11,0,13,0,1,12,18,14] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,12,18,14] [[1,5,10,6,0,0,16,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode0507 rfl)

private theorem checkedNode0509 :
    Dead 3 [5,2,2,6,1,3,5,18,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,5,18,10] [[2,11,0,13,0,1,12,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode0508 rfl)

private theorem checkedNode0510 :
    Dead 4 [10,4,4,12,2,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,17,1] [[5,2,2,6,1,3,5,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0509 rfl)

private theorem checkedNode0511 :
    Dead 4 [10,4,4,12,2,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,17,2] [[5,2,2,6,1,3,5,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0509 rfl)

private theorem checkedNode0512 :
    Dead 2 [2,11,0,13,0,1,12,18,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,12,18,15] [[1,5,10,6,0,0,16,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode0507 rfl)

private theorem checkedNode0513 :
    Dead 3 [5,2,2,6,1,3,5,18,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,5,18,11] [[2,11,0,13,0,1,12,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0512 rfl)

private theorem checkedNode0514 :
    Dead 4 [10,4,4,12,2,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,17,3] [[5,2,2,6,1,3,5,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0513 rfl)

private theorem checkedNode0515 :
    Dead 1 [1,5,10,6,0,0,16,8,18] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,0,16,8,18] []
    (by decide +kernel) rfl

private theorem checkedNode0516 :
    Dead 2 [2,11,0,13,0,1,12,18,16] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,12,18,16] [[1,5,10,6,0,0,16,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode0515 rfl)

private theorem checkedNode0517 :
    Dead 3 [5,2,2,6,1,3,5,18,14] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,5,18,14] [[2,11,0,13,0,1,12,18,16]]
    (by decide +kernel) (dead_all_cons checkedNode0516 rfl)

private theorem checkedNode0518 :
    Dead 4 [10,4,4,12,2,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,17,10] [[5,2,2,6,1,3,5,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode0517 rfl)

private theorem checkedNode0519 :
    Dead 2 [2,11,0,13,0,1,12,18,17] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,1,12,18,17] [[1,5,10,6,0,0,16,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode0515 rfl)

private theorem checkedNode0520 :
    Dead 3 [5,2,2,6,1,3,5,18,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,3,5,18,15] [[2,11,0,13,0,1,12,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode0519 rfl)

private theorem checkedNode0521 :
    Dead 4 [10,4,4,12,2,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,17,11] [[5,2,2,6,1,3,5,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0520 rfl)

private theorem checkedNode0522 :
    Dead 4 [10,4,4,12,2,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,6,11,17,12] [[5,2,2,6,1,3,5,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0520 rfl)

private theorem checkedNode0523 :
    Dead 1 [1,5,10,6,0,1,17,14,11] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,14,11] []
    (by decide +kernel) rfl

private theorem checkedNode0524 :
    Dead 2 [2,11,0,13,0,3,15,10,4] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,10,4] [[1,5,10,6,0,1,17,14,11]]
    (by decide +kernel) (dead_all_cons checkedNode0523 rfl)

private theorem checkedNode0525 :
    Dead 3 [5,2,2,6,1,7,11,1,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,1,10] [[2,11,0,13,0,3,15,10,4]]
    (by decide +kernel) (dead_all_cons checkedNode0524 rfl)

private theorem checkedNode0526 :
    Dead 4 [10,4,4,12,2,15,2,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,4,1] [[5,2,2,6,1,7,11,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode0525 rfl)

private theorem checkedNode0527 :
    Dead 1 [1,5,10,6,0,1,17,14,12] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,14,12] []
    (by decide +kernel) rfl

private theorem checkedNode0528 :
    Dead 2 [2,11,0,13,0,3,15,10,5] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,10,5] [[1,5,10,6,0,1,17,14,12]]
    (by decide +kernel) (dead_all_cons checkedNode0527 rfl)

private theorem checkedNode0529 :
    Dead 3 [5,2,2,6,1,7,11,1,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,1,11] [[2,11,0,13,0,3,15,10,5]]
    (by decide +kernel) (dead_all_cons checkedNode0528 rfl)

private theorem checkedNode0530 :
    Dead 4 [10,4,4,12,2,15,2,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,4,2] [[5,2,2,6,1,7,11,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode0529 rfl)

private theorem checkedNode0531 :
    Dead 1 [1,5,10,6,0,1,17,14,13] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,14,13] []
    (by decide +kernel) rfl

private theorem checkedNode0532 :
    Dead 2 [2,11,0,13,0,3,15,10,7] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,10,7] [[1,5,10,6,0,1,17,14,13]]
    (by decide +kernel) (dead_all_cons checkedNode0531 rfl)

private theorem checkedNode0533 :
    Dead 3 [5,2,2,6,1,7,11,1,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,1,15] [[2,11,0,13,0,3,15,10,7]]
    (by decide +kernel) (dead_all_cons checkedNode0532 rfl)

private theorem checkedNode0534 :
    Dead 4 [10,4,4,12,2,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,4,10] [[5,2,2,6,1,7,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode0533 rfl)

private theorem checkedNode0535 :
    Dead 4 [10,4,4,12,2,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,4,11] [[5,2,2,6,1,7,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode0533 rfl)

private theorem checkedNode0536 :
    Dead 1 [1,5,10,6,0,1,17,15,1] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,15,1] []
    (by decide +kernel) rfl

private theorem checkedNode0537 :
    Dead 2 [2,11,0,13,0,3,15,11,4] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,11,4] [[1,5,10,6,0,1,17,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode0536 rfl)

private theorem checkedNode0538 :
    Dead 3 [5,2,2,6,1,7,11,3,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,3,10] [[2,11,0,13,0,3,15,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode0537 rfl)

private theorem checkedNode0539 :
    Dead 4 [10,4,4,12,2,15,2,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,8,1] [[5,2,2,6,1,7,11,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode0538 rfl)

private theorem checkedNode0540 :
    Dead 1 [1,5,10,6,0,1,17,15,2] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,15,2] []
    (by decide +kernel) rfl

private theorem checkedNode0541 :
    Dead 2 [2,11,0,13,0,3,15,11,5] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,11,5] [[1,5,10,6,0,1,17,15,2]]
    (by decide +kernel) (dead_all_cons checkedNode0540 rfl)

private theorem checkedNode0542 :
    Dead 3 [5,2,2,6,1,7,11,3,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,3,11] [[2,11,0,13,0,3,15,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode0541 rfl)

private theorem checkedNode0543 :
    Dead 4 [10,4,4,12,2,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,8,2] [[5,2,2,6,1,7,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0542 rfl)

private theorem checkedNode0544 :
    Dead 4 [10,4,4,12,2,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,8,3] [[5,2,2,6,1,7,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0542 rfl)

private theorem checkedNode0545 :
    Dead 1 [1,5,10,6,0,1,17,15,3] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,15,3] []
    (by decide +kernel) rfl

private theorem checkedNode0546 :
    Dead 2 [2,11,0,13,0,3,15,11,7] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,11,7] [[1,5,10,6,0,1,17,15,3]]
    (by decide +kernel) (dead_all_cons checkedNode0545 rfl)

private theorem checkedNode0547 :
    Dead 3 [5,2,2,6,1,7,11,3,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,3,15] [[2,11,0,13,0,3,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0546 rfl)

private theorem checkedNode0548 :
    Dead 4 [10,4,4,12,2,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,8,10] [[5,2,2,6,1,7,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0547 rfl)

private theorem checkedNode0549 :
    Dead 4 [10,4,4,12,2,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,8,11] [[5,2,2,6,1,7,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0547 rfl)

private theorem checkedNode0550 :
    Dead 3 [5,2,2,6,1,7,11,3,16] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,3,16] [[2,11,0,13,0,3,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0546 rfl)

private theorem checkedNode0551 :
    Dead 4 [10,4,4,12,2,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,8,12] [[5,2,2,6,1,7,11,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode0550 rfl)

private theorem checkedNode0552 :
    Dead 1 [1,5,10,6,0,1,17,15,4] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,15,4] []
    (by decide +kernel) rfl

private theorem checkedNode0553 :
    Dead 2 [2,11,0,13,0,3,15,11,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,11,10] [[1,5,10,6,0,1,17,15,4]]
    (by decide +kernel) (dead_all_cons checkedNode0552 rfl)

private theorem checkedNode0554 :
    Dead 3 [5,2,2,6,1,7,11,4,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,4,1] [[2,11,0,13,0,3,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0553 rfl)

private theorem checkedNode0555 :
    Dead 1 [1,5,10,6,0,1,17,16,9] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,16,9] []
    (by decide +kernel) rfl

private theorem checkedNode0556 :
    Dead 2 [2,11,0,13,0,3,15,14,0] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,14,0] [[1,5,10,6,0,1,17,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode0555 rfl)

private theorem checkedNode0557 :
    Dead 3 [5,2,2,6,1,7,11,9,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,9,1] [[2,11,0,13,0,3,15,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode0556 rfl)

private theorem checkedNode0558 :
    Dead 4 [10,4,4,12,2,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,9,3] [[5,2,2,6,1,7,11,4,1],[5,2,2,6,1,7,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0554 (dead_all_cons checkedNode0557 rfl))

private theorem checkedNode0559 :
    Dead 3 [5,2,2,6,1,7,11,4,2] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,4,2] [[2,11,0,13,0,3,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0553 rfl)

private theorem checkedNode0560 :
    Dead 4 [10,4,4,12,2,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,9,4] [[5,2,2,6,1,7,11,4,2],[5,2,2,6,1,7,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0559 (dead_all_cons checkedNode0557 rfl))

private theorem checkedNode0561 :
    Dead 1 [1,5,10,6,0,1,17,15,14] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,15,14] []
    (by decide +kernel) rfl

private theorem checkedNode0562 :
    Dead 2 [2,11,0,13,0,3,15,12,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,12,9] [[1,5,10,6,0,1,17,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode0561 rfl)

private theorem checkedNode0563 :
    Dead 3 [5,2,2,6,1,7,11,6,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,6,0] [[2,11,0,13,0,3,15,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode0562 rfl)

private theorem checkedNode0564 :
    Dead 4 [10,4,4,12,2,15,2,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,13,1] [[5,2,2,6,1,7,11,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode0563 rfl)

private theorem checkedNode0565 :
    Dead 2 [2,11,0,13,0,3,15,12,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,12,10] [[1,5,10,6,0,1,17,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode0561 rfl)

private theorem checkedNode0566 :
    Dead 3 [5,2,2,6,1,7,11,6,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,6,1] [[2,11,0,13,0,3,15,12,10]]
    (by decide +kernel) (dead_all_cons checkedNode0565 rfl)

private theorem checkedNode0567 :
    Dead 4 [10,4,4,12,2,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,13,2] [[5,2,2,6,1,7,11,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode0566 rfl)

private theorem checkedNode0568 :
    Dead 1 [1,5,10,6,0,1,17,15,15] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,15,15] []
    (by decide +kernel) rfl

private theorem checkedNode0569 :
    Dead 2 [2,11,0,13,0,3,15,12,12] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,12,12] [[1,5,10,6,0,1,17,15,15]]
    (by decide +kernel) (dead_all_cons checkedNode0568 rfl)

private theorem checkedNode0570 :
    Dead 3 [5,2,2,6,1,7,11,6,5] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,6,5] [[2,11,0,13,0,3,15,12,12]]
    (by decide +kernel) (dead_all_cons checkedNode0569 rfl)

private theorem checkedNode0571 :
    Dead 4 [10,4,4,12,2,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,13,10] [[5,2,2,6,1,7,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0570 rfl)

private theorem checkedNode0572 :
    Dead 4 [10,4,4,12,2,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,13,11] [[5,2,2,6,1,7,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0570 rfl)

private theorem checkedNode0573 :
    Dead 1 [1,5,10,6,0,1,17,16,4] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,16,4] []
    (by decide +kernel) rfl

private theorem checkedNode0574 :
    Dead 2 [2,11,0,13,0,3,15,13,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,13,9] [[1,5,10,6,0,1,17,16,4],[1,5,10,6,0,1,17,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode0573 (dead_all_cons checkedNode0555 rfl))

private theorem checkedNode0575 :
    Dead 3 [5,2,2,6,1,7,11,8,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,8,0] [[2,11,0,13,0,3,15,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode0574 rfl)

private theorem checkedNode0576 :
    Dead 4 [10,4,4,12,2,15,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,17,1] [[5,2,2,6,1,7,11,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode0575 rfl)

private theorem checkedNode0577 :
    Dead 2 [2,11,0,13,0,3,15,13,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,13,10] [[1,5,10,6,0,1,17,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0573 rfl)

private theorem checkedNode0578 :
    Dead 3 [5,2,2,6,1,7,11,8,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,8,1] [[2,11,0,13,0,3,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0577 rfl)

private theorem checkedNode0579 :
    Dead 4 [10,4,4,12,2,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,17,2] [[5,2,2,6,1,7,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0578 rfl)

private theorem checkedNode0580 :
    Dead 4 [10,4,4,12,2,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,17,3] [[5,2,2,6,1,7,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0578 rfl)

private theorem checkedNode0581 :
    Dead 1 [1,5,10,6,0,1,17,16,5] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,16,5] []
    (by decide +kernel) rfl

private theorem checkedNode0582 :
    Dead 2 [2,11,0,13,0,3,15,13,12] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,13,12] [[1,5,10,6,0,1,17,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode0581 rfl)

private theorem checkedNode0583 :
    Dead 3 [5,2,2,6,1,7,11,8,5] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,8,5] [[2,11,0,13,0,3,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0582 rfl)

private theorem checkedNode0584 :
    Dead 4 [10,4,4,12,2,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,17,10] [[5,2,2,6,1,7,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0583 rfl)

private theorem checkedNode0585 :
    Dead 4 [10,4,4,12,2,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,17,11] [[5,2,2,6,1,7,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0583 rfl)

private theorem checkedNode0586 :
    Dead 3 [5,2,2,6,1,7,11,8,6] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,8,6] [[2,11,0,13,0,3,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0582 rfl)

private theorem checkedNode0587 :
    Dead 4 [10,4,4,12,2,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,17,12] [[5,2,2,6,1,7,11,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode0586 rfl)

private theorem checkedNode0588 :
    Dead 1 [1,5,10,6,0,1,17,16,7] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,16,7] []
    (by decide +kernel) rfl

private theorem checkedNode0589 :
    Dead 2 [2,11,0,13,0,3,15,13,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,13,15] [[1,5,10,6,0,1,17,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode0588 rfl)

private theorem checkedNode0590 :
    Dead 3 [5,2,2,6,1,7,11,8,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,8,11] [[2,11,0,13,0,3,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0589 rfl)

private theorem checkedNode0591 :
    Dead 4 [10,4,4,12,2,15,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,18,3] [[5,2,2,6,1,7,11,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0590 rfl)

private theorem checkedNode0592 :
    Dead 3 [5,2,2,6,1,7,11,8,12] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,8,12] [[2,11,0,13,0,3,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0589 rfl)

private theorem checkedNode0593 :
    Dead 4 [10,4,4,12,2,15,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,18,4] [[5,2,2,6,1,7,11,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode0592 rfl)

private theorem checkedNode0594 :
    Dead 1 [1,5,10,6,0,1,17,16,8] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,17,16,8] []
    (by decide +kernel) rfl

private theorem checkedNode0595 :
    Dead 2 [2,11,0,13,0,3,15,13,17] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,15,13,17] [[1,5,10,6,0,1,17,16,8]]
    (by decide +kernel) (dead_all_cons checkedNode0594 rfl)

private theorem checkedNode0596 :
    Dead 3 [5,2,2,6,1,7,11,8,16] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,11,8,16] [[2,11,0,13,0,3,15,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode0595 rfl)

private theorem checkedNode0597 :
    Dead 4 [10,4,4,12,2,15,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,18,12] [[5,2,2,6,1,7,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0596 rfl)

private theorem checkedNode0598 :
    Dead 4 [10,4,4,12,2,15,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,2,18,13] [[5,2,2,6,1,7,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0596 rfl)

private theorem checkedNode0599 :
    Dead 1 [1,5,10,6,0,1,18,17,1] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,17,1] []
    (by decide +kernel) rfl

private theorem checkedNode0600 :
    Dead 2 [2,11,0,13,0,3,17,15,4] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,15,4] [[1,5,10,6,0,1,18,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode0599 rfl)

private theorem checkedNode0601 :
    Dead 3 [5,2,2,6,1,7,15,11,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,11,10] [[2,11,0,13,0,3,17,15,4]]
    (by decide +kernel) (dead_all_cons checkedNode0600 rfl)

private theorem checkedNode0602 :
    Dead 4 [10,4,4,12,2,15,11,4,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,4,1] [[5,2,2,6,1,7,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0601 rfl)

private theorem checkedNode0603 :
    Dead 4 [10,4,4,12,2,15,11,4,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,4,2] [[5,2,2,6,1,7,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0601 rfl)

private theorem checkedNode0604 :
    Dead 1 [1,5,10,6,0,1,18,17,2] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,17,2] []
    (by decide +kernel) rfl

private theorem checkedNode0605 :
    Dead 2 [2,11,0,13,0,3,17,15,6] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,15,6] [[1,5,10,6,0,1,18,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode0604 rfl)

private theorem checkedNode0606 :
    Dead 3 [5,2,2,6,1,7,15,11,14] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,11,14] [[2,11,0,13,0,3,17,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode0605 rfl)

private theorem checkedNode0607 :
    Dead 4 [10,4,4,12,2,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,4,10] [[5,2,2,6,1,7,15,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode0606 rfl)

private theorem checkedNode0608 :
    Dead 1 [1,5,10,6,0,1,18,17,3] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,17,3] []
    (by decide +kernel) rfl

private theorem checkedNode0609 :
    Dead 2 [2,11,0,13,0,3,17,15,7] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,15,7] [[1,5,10,6,0,1,18,17,3]]
    (by decide +kernel) (dead_all_cons checkedNode0608 rfl)

private theorem checkedNode0610 :
    Dead 3 [5,2,2,6,1,7,15,11,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,11,15] [[2,11,0,13,0,3,17,15,7]]
    (by decide +kernel) (dead_all_cons checkedNode0609 rfl)

private theorem checkedNode0611 :
    Dead 4 [10,4,4,12,2,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,4,11] [[5,2,2,6,1,7,15,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode0610 rfl)

private theorem checkedNode0612 :
    Dead 1 [1,5,10,6,0,1,18,17,11] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,17,11] []
    (by decide +kernel) rfl

private theorem checkedNode0613 :
    Dead 2 [2,11,0,13,0,3,17,16,4] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,16,4] [[1,5,10,6,0,1,18,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode0612 rfl)

private theorem checkedNode0614 :
    Dead 3 [5,2,2,6,1,7,15,13,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,13,10] [[2,11,0,13,0,3,17,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0613 rfl)

private theorem checkedNode0615 :
    Dead 4 [10,4,4,12,2,15,11,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,8,1] [[5,2,2,6,1,7,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0614 rfl)

private theorem checkedNode0616 :
    Dead 4 [10,4,4,12,2,15,11,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,8,2] [[5,2,2,6,1,7,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0614 rfl)

private theorem checkedNode0617 :
    Dead 1 [1,5,10,6,0,1,18,17,12] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,17,12] []
    (by decide +kernel) rfl

private theorem checkedNode0618 :
    Dead 2 [2,11,0,13,0,3,17,16,5] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,16,5] [[1,5,10,6,0,1,18,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode0617 rfl)

private theorem checkedNode0619 :
    Dead 3 [5,2,2,6,1,7,15,13,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,13,11] [[2,11,0,13,0,3,17,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode0618 rfl)

private theorem checkedNode0620 :
    Dead 4 [10,4,4,12,2,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,8,3] [[5,2,2,6,1,7,15,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode0619 rfl)

private theorem checkedNode0621 :
    Dead 2 [2,11,0,13,0,3,17,16,6] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,16,6] [[1,5,10,6,0,1,18,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode0617 rfl)

private theorem checkedNode0622 :
    Dead 3 [5,2,2,6,1,7,15,13,14] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,13,14] [[2,11,0,13,0,3,17,16,6]]
    (by decide +kernel) (dead_all_cons checkedNode0621 rfl)

private theorem checkedNode0623 :
    Dead 4 [10,4,4,12,2,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,8,10] [[5,2,2,6,1,7,15,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode0622 rfl)

private theorem checkedNode0624 :
    Dead 1 [1,5,10,6,0,1,18,17,13] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,17,13] []
    (by decide +kernel) rfl

private theorem checkedNode0625 :
    Dead 2 [2,11,0,13,0,3,17,16,7] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,16,7] [[1,5,10,6,0,1,18,17,13]]
    (by decide +kernel) (dead_all_cons checkedNode0624 rfl)

private theorem checkedNode0626 :
    Dead 3 [5,2,2,6,1,7,15,13,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,13,15] [[2,11,0,13,0,3,17,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode0625 rfl)

private theorem checkedNode0627 :
    Dead 4 [10,4,4,12,2,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,8,11] [[5,2,2,6,1,7,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0626 rfl)

private theorem checkedNode0628 :
    Dead 4 [10,4,4,12,2,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,8,12] [[5,2,2,6,1,7,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0626 rfl)

private theorem checkedNode0629 :
    Dead 1 [1,5,10,6,0,1,18,18,4] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,18,4] []
    (by decide +kernel) rfl

private theorem checkedNode0630 :
    Dead 1 [1,5,10,6,0,1,18,18,9] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,18,9] []
    (by decide +kernel) rfl

private theorem checkedNode0631 :
    Dead 2 [2,11,0,13,0,3,17,17,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,17,9] [[1,5,10,6,0,1,18,18,4],[1,5,10,6,0,1,18,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode0629 (dead_all_cons checkedNode0630 rfl))

private theorem checkedNode0632 :
    Dead 3 [5,2,2,6,1,7,15,16,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,16,0] [[2,11,0,13,0,3,17,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode0631 rfl)

private theorem checkedNode0633 :
    Dead 4 [10,4,4,12,2,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,13,1] [[5,2,2,6,1,7,15,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode0632 rfl)

private theorem checkedNode0634 :
    Dead 4 [10,4,4,12,2,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,13,2] [[5,2,2,6,1,7,15,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode0632 rfl)

private theorem checkedNode0635 :
    Dead 1 [1,5,10,6,0,1,18,18,5] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,18,5] []
    (by decide +kernel) rfl

private theorem checkedNode0636 :
    Dead 2 [2,11,0,13,0,3,17,17,11] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,17,11] [[1,5,10,6,0,1,18,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0635 rfl)

private theorem checkedNode0637 :
    Dead 3 [5,2,2,6,1,7,15,16,4] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,16,4] [[2,11,0,13,0,3,17,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode0636 rfl)

private theorem checkedNode0638 :
    Dead 4 [10,4,4,12,2,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,13,10] [[5,2,2,6,1,7,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0637 rfl)

private theorem checkedNode0639 :
    Dead 2 [2,11,0,13,0,3,17,17,12] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,17,12] [[1,5,10,6,0,1,18,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0635 rfl)

private theorem checkedNode0640 :
    Dead 3 [5,2,2,6,1,7,15,16,5] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,16,5] [[2,11,0,13,0,3,17,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode0639 rfl)

private theorem checkedNode0641 :
    Dead 4 [10,4,4,12,2,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,13,11] [[5,2,2,6,1,7,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode0640 rfl)

private theorem checkedNode0642 :
    Dead 1 [1,5,10,6,0,1,18,18,14] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,18,14] []
    (by decide +kernel) rfl

private theorem checkedNode0643 :
    Dead 2 [2,11,0,13,0,3,17,18,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,18,9] [[1,5,10,6,0,1,18,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode0642 rfl)

private theorem checkedNode0644 :
    Dead 3 [5,2,2,6,1,7,15,18,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,18,0] [[2,11,0,13,0,3,17,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode0643 rfl)

private theorem checkedNode0645 :
    Dead 4 [10,4,4,12,2,15,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,17,1] [[5,2,2,6,1,7,15,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0644 rfl)

private theorem checkedNode0646 :
    Dead 4 [10,4,4,12,2,15,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,17,2] [[5,2,2,6,1,7,15,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0644 rfl)

private theorem checkedNode0647 :
    Dead 2 [2,11,0,13,0,3,17,18,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,18,10] [[1,5,10,6,0,1,18,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode0642 rfl)

private theorem checkedNode0648 :
    Dead 3 [5,2,2,6,1,7,15,18,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,18,1] [[2,11,0,13,0,3,17,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0647 rfl)

private theorem checkedNode0649 :
    Dead 4 [10,4,4,12,2,15,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,17,3] [[5,2,2,6,1,7,15,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode0648 rfl)

private theorem checkedNode0650 :
    Dead 1 [1,5,10,6,0,1,18,18,15] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,18,15] []
    (by decide +kernel) rfl

private theorem checkedNode0651 :
    Dead 2 [2,11,0,13,0,3,17,18,11] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,18,11] [[1,5,10,6,0,1,18,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0650 rfl)

private theorem checkedNode0652 :
    Dead 3 [5,2,2,6,1,7,15,18,4] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,18,4] [[2,11,0,13,0,3,17,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0651 rfl)

private theorem checkedNode0653 :
    Dead 4 [10,4,4,12,2,15,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,17,10] [[5,2,2,6,1,7,15,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode0652 rfl)

private theorem checkedNode0654 :
    Dead 2 [2,11,0,13,0,3,17,18,12] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,18,12] [[1,5,10,6,0,1,18,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0650 rfl)

private theorem checkedNode0655 :
    Dead 3 [5,2,2,6,1,7,15,18,5] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,18,5] [[2,11,0,13,0,3,17,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode0654 rfl)

private theorem checkedNode0656 :
    Dead 4 [10,4,4,12,2,15,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,17,11] [[5,2,2,6,1,7,15,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0655 rfl)

private theorem checkedNode0657 :
    Dead 4 [10,4,4,12,2,15,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,17,12] [[5,2,2,6,1,7,15,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0655 rfl)

private theorem checkedNode0658 :
    Dead 1 [1,5,10,6,0,1,18,18,17] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,18,17] []
    (by decide +kernel) rfl

private theorem checkedNode0659 :
    Dead 2 [2,11,0,13,0,3,17,18,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,18,15] [[1,5,10,6,0,1,18,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode0658 rfl)

private theorem checkedNode0660 :
    Dead 3 [5,2,2,6,1,7,15,18,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,18,11] [[2,11,0,13,0,3,17,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0659 rfl)

private theorem checkedNode0661 :
    Dead 4 [10,4,4,12,2,15,11,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,18,3] [[5,2,2,6,1,7,15,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0660 rfl)

private theorem checkedNode0662 :
    Dead 4 [10,4,4,12,2,15,11,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,18,4] [[5,2,2,6,1,7,15,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0660 rfl)

private theorem checkedNode0663 :
    Dead 1 [1,5,10,6,0,1,18,18,18] = true :=
  dead_succ_of_cover 0 [1,5,10,6,0,1,18,18,18] []
    (by decide +kernel) rfl

private theorem checkedNode0664 :
    Dead 2 [2,11,0,13,0,3,17,18,17] = true :=
  dead_succ_of_cover 1 [2,11,0,13,0,3,17,18,17] [[1,5,10,6,0,1,18,18,18]]
    (by decide +kernel) (dead_all_cons checkedNode0663 rfl)

private theorem checkedNode0665 :
    Dead 3 [5,2,2,6,1,7,15,18,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,18,15] [[2,11,0,13,0,3,17,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode0664 rfl)

private theorem checkedNode0666 :
    Dead 4 [10,4,4,12,2,15,11,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,18,12] [[5,2,2,6,1,7,15,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0665 rfl)

private theorem checkedNode0667 :
    Dead 3 [5,2,2,6,1,7,15,18,16] = true :=
  dead_succ_of_cover 2 [5,2,2,6,1,7,15,18,16] [[2,11,0,13,0,3,17,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode0664 rfl)

private theorem checkedNode0668 :
    Dead 4 [10,4,4,12,2,15,11,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,12,2,15,11,18,13] [[5,2,2,6,1,7,15,18,16]]
    (by decide +kernel) (dead_all_cons checkedNode0667 rfl)

private theorem checkedNode0669 :
    Dead 1 [1,5,10,6,1,3,5,3,17] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,3,5,3,17] []
    (by decide +kernel) rfl

private theorem checkedNode0670 :
    Dead 2 [2,11,0,13,2,6,10,7,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,10,7,15] [[1,5,10,6,1,3,5,3,17]]
    (by decide +kernel) (dead_all_cons checkedNode0669 rfl)

private theorem checkedNode0671 :
    Dead 3 [5,2,2,6,5,13,0,16,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,0,16,10] [[2,11,0,13,2,6,10,7,15]]
    (by decide +kernel) (dead_all_cons checkedNode0670 rfl)

private theorem checkedNode0672 :
    Dead 4 [10,4,4,12,11,6,2,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,2,13,1] [[5,2,2,6,5,13,0,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode0671 rfl)

private theorem checkedNode0673 :
    Dead 4 [10,4,4,12,11,6,2,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,2,13,2] [[5,2,2,6,5,13,0,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode0671 rfl)

private theorem checkedNode0674 :
    Dead 1 [1,5,10,6,1,3,5,3,18] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,3,5,3,18] []
    (by decide +kernel) rfl

private theorem checkedNode0675 :
    Dead 2 [2,11,0,13,2,6,10,7,17] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,10,7,17] [[1,5,10,6,1,3,5,3,18]]
    (by decide +kernel) (dead_all_cons checkedNode0674 rfl)

private theorem checkedNode0676 :
    Dead 3 [5,2,2,6,5,13,0,16,14] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,0,16,14] [[2,11,0,13,2,6,10,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode0675 rfl)

private theorem checkedNode0677 :
    Dead 4 [10,4,4,12,11,6,2,13,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,2,13,10] [[5,2,2,6,5,13,0,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode0676 rfl)

private theorem checkedNode0678 :
    Dead 3 [5,2,2,6,5,13,0,16,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,0,16,15] [[2,11,0,13,2,6,10,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode0675 rfl)

private theorem checkedNode0679 :
    Dead 4 [10,4,4,12,11,6,2,13,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,2,13,11] [[5,2,2,6,5,13,0,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode0678 rfl)

private theorem checkedNode0680 :
    Dead 1 [1,5,10,6,1,3,6,5,15] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,3,6,5,15] []
    (by decide +kernel) rfl

private theorem checkedNode0681 :
    Dead 2 [2,11,0,13,2,6,12,11,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,12,11,10] [[1,5,10,6,1,3,6,5,15]]
    (by decide +kernel) (dead_all_cons checkedNode0680 rfl)

private theorem checkedNode0682 :
    Dead 3 [5,2,2,6,5,13,5,4,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,4,1] [[2,11,0,13,2,6,12,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0681 rfl)

private theorem checkedNode0683 :
    Dead 4 [10,4,4,12,11,6,11,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,8,2] [[5,2,2,6,5,13,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode0682 rfl)

private theorem checkedNode0684 :
    Dead 4 [10,4,4,12,11,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,8,3] [[5,2,2,6,5,13,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode0682 rfl)

private theorem checkedNode0685 :
    Dead 1 [1,5,10,6,1,3,6,5,16] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,3,6,5,16] []
    (by decide +kernel) rfl

private theorem checkedNode0686 :
    Dead 2 [2,11,0,13,2,6,12,11,12] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,12,11,12] [[1,5,10,6,1,3,6,5,16]]
    (by decide +kernel) (dead_all_cons checkedNode0685 rfl)

private theorem checkedNode0687 :
    Dead 3 [5,2,2,6,5,13,5,4,5] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,4,5] [[2,11,0,13,2,6,12,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode0686 rfl)

private theorem checkedNode0688 :
    Dead 4 [10,4,4,12,11,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,8,10] [[5,2,2,6,5,13,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0687 rfl)

private theorem checkedNode0689 :
    Dead 4 [10,4,4,12,11,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,8,11] [[5,2,2,6,5,13,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0687 rfl)

private theorem checkedNode0690 :
    Dead 3 [5,2,2,6,5,13,5,4,6] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,4,6] [[2,11,0,13,2,6,12,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode0686 rfl)

private theorem checkedNode0691 :
    Dead 4 [10,4,4,12,11,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,8,12] [[5,2,2,6,5,13,5,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode0690 rfl)

private theorem checkedNode0692 :
    Dead 1 [1,5,10,6,1,3,6,6,17] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,3,6,6,17] []
    (by decide +kernel) rfl

private theorem checkedNode0693 :
    Dead 2 [2,11,0,13,2,6,12,13,14] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,12,13,14] [[1,5,10,6,1,3,6,6,17]]
    (by decide +kernel) (dead_all_cons checkedNode0692 rfl)

private theorem checkedNode0694 :
    Dead 3 [5,2,2,6,5,13,5,8,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,8,10] [[2,11,0,13,2,6,12,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode0693 rfl)

private theorem checkedNode0695 :
    Dead 4 [10,4,4,12,11,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,17,1] [[5,2,2,6,5,13,5,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode0694 rfl)

private theorem checkedNode0696 :
    Dead 2 [2,11,0,13,2,6,12,13,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,12,13,15] [[1,5,10,6,1,3,6,6,17]]
    (by decide +kernel) (dead_all_cons checkedNode0692 rfl)

private theorem checkedNode0697 :
    Dead 3 [5,2,2,6,5,13,5,8,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,8,11] [[2,11,0,13,2,6,12,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0696 rfl)

private theorem checkedNode0698 :
    Dead 4 [10,4,4,12,11,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,17,2] [[5,2,2,6,5,13,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0697 rfl)

private theorem checkedNode0699 :
    Dead 4 [10,4,4,12,11,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,17,3] [[5,2,2,6,5,13,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0697 rfl)

private theorem checkedNode0700 :
    Dead 1 [1,5,10,6,1,3,6,6,18] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,3,6,6,18] []
    (by decide +kernel) rfl

private theorem checkedNode0701 :
    Dead 2 [2,11,0,13,2,6,12,13,17] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,12,13,17] [[1,5,10,6,1,3,6,6,18]]
    (by decide +kernel) (dead_all_cons checkedNode0700 rfl)

private theorem checkedNode0702 :
    Dead 3 [5,2,2,6,5,13,5,8,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,8,15] [[2,11,0,13,2,6,12,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode0701 rfl)

private theorem checkedNode0703 :
    Dead 4 [10,4,4,12,11,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,17,10] [[5,2,2,6,5,13,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0702 rfl)

private theorem checkedNode0704 :
    Dead 4 [10,4,4,12,11,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,17,11] [[5,2,2,6,5,13,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0702 rfl)

private theorem checkedNode0705 :
    Dead 3 [5,2,2,6,5,13,5,8,16] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,8,16] [[2,11,0,13,2,6,12,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode0701 rfl)

private theorem checkedNode0706 :
    Dead 4 [10,4,4,12,11,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,17,12] [[5,2,2,6,5,13,5,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0705 rfl)

private theorem checkedNode0707 :
    Dead 1 [1,5,10,6,1,3,6,7,0] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,3,6,7,0] []
    (by decide +kernel) rfl

private theorem checkedNode0708 :
    Dead 2 [2,11,0,13,2,6,12,14,0] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,12,14,0] [[1,5,10,6,1,3,6,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode0707 rfl)

private theorem checkedNode0709 :
    Dead 3 [5,2,2,6,5,13,5,9,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,9,1] [[2,11,0,13,2,6,12,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode0708 rfl)

private theorem checkedNode0710 :
    Dead 4 [10,4,4,12,11,6,11,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,18,3] [[5,2,2,6,5,13,5,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0709 rfl)

private theorem checkedNode0711 :
    Dead 3 [5,2,2,6,5,13,5,9,2] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,9,2] [[2,11,0,13,2,6,12,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode0708 rfl)

private theorem checkedNode0712 :
    Dead 4 [10,4,4,12,11,6,11,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,18,4] [[5,2,2,6,5,13,5,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode0711 rfl)

private theorem checkedNode0713 :
    Dead 1 [1,5,10,6,1,3,6,7,1] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,3,6,7,1] []
    (by decide +kernel) rfl

private theorem checkedNode0714 :
    Dead 2 [2,11,0,13,2,6,12,14,2] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,6,12,14,2] [[1,5,10,6,1,3,6,7,1]]
    (by decide +kernel) (dead_all_cons checkedNode0713 rfl)

private theorem checkedNode0715 :
    Dead 3 [5,2,2,6,5,13,5,9,6] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,13,5,9,6] [[2,11,0,13,2,6,12,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode0714 rfl)

private theorem checkedNode0716 :
    Dead 4 [10,4,4,12,11,6,11,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,18,12] [[5,2,2,6,5,13,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode0715 rfl)

private theorem checkedNode0717 :
    Dead 4 [10,4,4,12,11,6,11,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,6,11,18,13] [[5,2,2,6,5,13,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode0715 rfl)

private theorem checkedNode0718 :
    Dead 1 [1,5,10,6,1,4,7,13,2] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,7,13,2] []
    (by decide +kernel) rfl

private theorem checkedNode0719 :
    Dead 2 [2,11,0,13,2,8,15,6,5] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,15,6,5] [[1,5,10,6,1,4,7,13,2]]
    (by decide +kernel) (dead_all_cons checkedNode0718 rfl)

private theorem checkedNode0720 :
    Dead 3 [5,2,2,6,5,17,10,13,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,10,13,10] [[2,11,0,13,2,8,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0719 rfl)

private theorem checkedNode0721 :
    Dead 4 [10,4,4,12,11,15,2,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,2,8,1] [[5,2,2,6,5,17,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0720 rfl)

private theorem checkedNode0722 :
    Dead 4 [10,4,4,12,11,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,2,8,2] [[5,2,2,6,5,17,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0720 rfl)

private theorem checkedNode0723 :
    Dead 3 [5,2,2,6,5,17,10,13,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,10,13,11] [[2,11,0,13,2,8,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0719 rfl)

private theorem checkedNode0724 :
    Dead 4 [10,4,4,12,11,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,2,8,3] [[5,2,2,6,5,17,10,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode0723 rfl)

private theorem checkedNode0725 :
    Dead 1 [1,5,10,6,1,4,7,13,3] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,7,13,3] []
    (by decide +kernel) rfl

private theorem checkedNode0726 :
    Dead 2 [2,11,0,13,2,8,15,6,7] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,15,6,7] [[1,5,10,6,1,4,7,13,3]]
    (by decide +kernel) (dead_all_cons checkedNode0725 rfl)

private theorem checkedNode0727 :
    Dead 3 [5,2,2,6,5,17,10,13,14] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,10,13,14] [[2,11,0,13,2,8,15,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode0726 rfl)

private theorem checkedNode0728 :
    Dead 4 [10,4,4,12,11,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,2,8,10] [[5,2,2,6,5,17,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode0727 rfl)

private theorem checkedNode0729 :
    Dead 3 [5,2,2,6,5,17,10,13,15] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,10,13,15] [[2,11,0,13,2,8,15,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode0726 rfl)

private theorem checkedNode0730 :
    Dead 4 [10,4,4,12,11,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,2,8,11] [[5,2,2,6,5,17,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0729 rfl)

private theorem checkedNode0731 :
    Dead 4 [10,4,4,12,11,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,2,8,12] [[5,2,2,6,5,17,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0729 rfl)

private theorem checkedNode0732 :
    Dead 1 [1,5,10,6,1,4,7,13,4] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,7,13,4] []
    (by decide +kernel) rfl

private theorem checkedNode0733 :
    Dead 2 [2,11,0,13,2,8,15,6,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,15,6,10] [[1,5,10,6,1,4,7,13,4]]
    (by decide +kernel) (dead_all_cons checkedNode0732 rfl)

private theorem checkedNode0734 :
    Dead 3 [5,2,2,6,5,17,10,14,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,10,14,1] [[2,11,0,13,2,8,15,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode0733 rfl)

private theorem checkedNode0735 :
    Dead 4 [10,4,4,12,11,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,2,9,3] [[5,2,2,6,5,17,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode0734 rfl)

private theorem checkedNode0736 :
    Dead 4 [10,4,4,12,11,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,2,9,4] [[5,2,2,6,5,17,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode0734 rfl)

private theorem checkedNode0737 :
    Dead 1 [1,5,10,6,1,4,8,15,11] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,8,15,11] []
    (by decide +kernel) rfl

private theorem checkedNode0738 :
    Dead 2 [2,11,0,13,2,8,17,11,4] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,17,11,4] [[1,5,10,6,1,4,8,15,11]]
    (by decide +kernel) (dead_all_cons checkedNode0737 rfl)

private theorem checkedNode0739 :
    Dead 3 [5,2,2,6,5,17,15,3,10] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,3,10] [[2,11,0,13,2,8,17,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode0738 rfl)

private theorem checkedNode0740 :
    Dead 4 [10,4,4,12,11,15,11,8,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,8,1] [[5,2,2,6,5,17,15,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode0739 rfl)

private theorem checkedNode0741 :
    Dead 1 [1,5,10,6,1,4,8,16,4] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,8,16,4] []
    (by decide +kernel) rfl

private theorem checkedNode0742 :
    Dead 1 [1,5,10,6,1,4,8,16,9] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,8,16,9] []
    (by decide +kernel) rfl

private theorem checkedNode0743 :
    Dead 2 [2,11,0,13,2,8,17,12,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,17,12,9] [[1,5,10,6,1,4,8,16,4],[1,5,10,6,1,4,8,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode0741 (dead_all_cons checkedNode0742 rfl))

private theorem checkedNode0744 :
    Dead 3 [5,2,2,6,5,17,15,6,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,6,0] [[2,11,0,13,2,8,17,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode0743 rfl)

private theorem checkedNode0745 :
    Dead 4 [10,4,4,12,11,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,13,1] [[5,2,2,6,5,17,15,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode0744 rfl)

private theorem checkedNode0746 :
    Dead 2 [2,11,0,13,2,8,17,12,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,17,12,10] [[1,5,10,6,1,4,8,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0741 rfl)

private theorem checkedNode0747 :
    Dead 3 [5,2,2,6,5,17,15,6,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,6,1] [[2,11,0,13,2,8,17,12,10]]
    (by decide +kernel) (dead_all_cons checkedNode0746 rfl)

private theorem checkedNode0748 :
    Dead 4 [10,4,4,12,11,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,13,2] [[5,2,2,6,5,17,15,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode0747 rfl)

private theorem checkedNode0749 :
    Dead 1 [1,5,10,6,1,4,8,16,14] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,8,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode0750 :
    Dead 2 [2,11,0,13,2,8,17,13,9] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,17,13,9] [[1,5,10,6,1,4,8,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode0749 rfl)

private theorem checkedNode0751 :
    Dead 3 [5,2,2,6,5,17,15,8,0] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,8,0] [[2,11,0,13,2,8,17,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode0750 rfl)

private theorem checkedNode0752 :
    Dead 4 [10,4,4,12,11,15,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,17,1] [[5,2,2,6,5,17,15,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode0751 rfl)

private theorem checkedNode0753 :
    Dead 2 [2,11,0,13,2,8,17,13,10] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,17,13,10] [[1,5,10,6,1,4,8,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode0749 rfl)

private theorem checkedNode0754 :
    Dead 3 [5,2,2,6,5,17,15,8,1] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,8,1] [[2,11,0,13,2,8,17,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0753 rfl)

private theorem checkedNode0755 :
    Dead 4 [10,4,4,12,11,15,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,17,2] [[5,2,2,6,5,17,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0754 rfl)

private theorem checkedNode0756 :
    Dead 4 [10,4,4,12,11,15,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,17,3] [[5,2,2,6,5,17,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0754 rfl)

private theorem checkedNode0757 :
    Dead 1 [1,5,10,6,1,4,8,16,15] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,8,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode0758 :
    Dead 2 [2,11,0,13,2,8,17,13,12] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,17,13,12] [[1,5,10,6,1,4,8,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode0757 rfl)

private theorem checkedNode0759 :
    Dead 3 [5,2,2,6,5,17,15,8,5] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,8,5] [[2,11,0,13,2,8,17,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0758 rfl)

private theorem checkedNode0760 :
    Dead 4 [10,4,4,12,11,15,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,17,10] [[5,2,2,6,5,17,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0759 rfl)

private theorem checkedNode0761 :
    Dead 4 [10,4,4,12,11,15,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,17,11] [[5,2,2,6,5,17,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0759 rfl)

private theorem checkedNode0762 :
    Dead 3 [5,2,2,6,5,17,15,8,6] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,8,6] [[2,11,0,13,2,8,17,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode0758 rfl)

private theorem checkedNode0763 :
    Dead 4 [10,4,4,12,11,15,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,17,12] [[5,2,2,6,5,17,15,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode0762 rfl)

private theorem checkedNode0764 :
    Dead 1 [1,5,10,6,1,4,8,16,17] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,8,16,17] []
    (by decide +kernel) rfl

private theorem checkedNode0765 :
    Dead 2 [2,11,0,13,2,8,17,13,15] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,17,13,15] [[1,5,10,6,1,4,8,16,17]]
    (by decide +kernel) (dead_all_cons checkedNode0764 rfl)

private theorem checkedNode0766 :
    Dead 3 [5,2,2,6,5,17,15,8,11] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,8,11] [[2,11,0,13,2,8,17,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0765 rfl)

private theorem checkedNode0767 :
    Dead 4 [10,4,4,12,11,15,11,18,3] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,18,3] [[5,2,2,6,5,17,15,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0766 rfl)

private theorem checkedNode0768 :
    Dead 3 [5,2,2,6,5,17,15,8,12] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,8,12] [[2,11,0,13,2,8,17,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0765 rfl)

private theorem checkedNode0769 :
    Dead 4 [10,4,4,12,11,15,11,18,4] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,18,4] [[5,2,2,6,5,17,15,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode0768 rfl)

private theorem checkedNode0770 :
    Dead 1 [1,5,10,6,1,4,8,16,18] = true :=
  dead_succ_of_cover 0 [1,5,10,6,1,4,8,16,18] []
    (by decide +kernel) rfl

private theorem checkedNode0771 :
    Dead 2 [2,11,0,13,2,8,17,13,17] = true :=
  dead_succ_of_cover 1 [2,11,0,13,2,8,17,13,17] [[1,5,10,6,1,4,8,16,18]]
    (by decide +kernel) (dead_all_cons checkedNode0770 rfl)

private theorem checkedNode0772 :
    Dead 3 [5,2,2,6,5,17,15,8,16] = true :=
  dead_succ_of_cover 2 [5,2,2,6,5,17,15,8,16] [[2,11,0,13,2,8,17,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode0771 rfl)

private theorem checkedNode0773 :
    Dead 4 [10,4,4,12,11,15,11,18,12] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,18,12] [[5,2,2,6,5,17,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0772 rfl)

private theorem checkedNode0774 :
    Dead 4 [10,4,4,12,11,15,11,18,13] = true :=
  dead_succ_of_cover 3 [10,4,4,12,11,15,11,18,13] [[5,2,2,6,5,17,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0772 rfl)

private theorem checkedNode0775 :
    Dead 1 [1,5,11,7,7,7,17,7,2] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,7,2] []
    (by decide +kernel) rfl

private theorem checkedNode0776 :
    Dead 2 [2,11,2,15,14,15,14,15,4] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,15,4] [[1,5,11,7,7,7,17,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode0775 rfl)

private theorem checkedNode0777 :
    Dead 3 [5,2,6,11,10,12,10,11,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,11,10] [[2,11,2,15,14,15,14,15,4]]
    (by decide +kernel) (dead_all_cons checkedNode0776 rfl)

private theorem checkedNode0778 :
    Dead 4 [10,4,13,3,2,6,2,4,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,4,1] [[5,2,6,11,10,12,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0777 rfl)

private theorem checkedNode0779 :
    Dead 4 [10,4,13,3,2,6,2,4,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,4,2] [[5,2,6,11,10,12,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0777 rfl)

private theorem checkedNode0780 :
    Dead 1 [1,5,11,7,7,7,17,7,3] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,7,3] []
    (by decide +kernel) rfl

private theorem checkedNode0781 :
    Dead 2 [2,11,2,15,14,15,14,15,6] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,15,6] [[1,5,11,7,7,7,17,7,3]]
    (by decide +kernel) (dead_all_cons checkedNode0780 rfl)

private theorem checkedNode0782 :
    Dead 3 [5,2,6,11,10,12,10,11,14] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,11,14] [[2,11,2,15,14,15,14,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode0781 rfl)

private theorem checkedNode0783 :
    Dead 4 [10,4,13,3,2,6,2,4,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,4,10] [[5,2,6,11,10,12,10,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode0782 rfl)

private theorem checkedNode0784 :
    Dead 2 [2,11,2,15,14,15,14,15,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,15,7] [[1,5,11,7,7,7,17,7,3]]
    (by decide +kernel) (dead_all_cons checkedNode0780 rfl)

private theorem checkedNode0785 :
    Dead 3 [5,2,6,11,10,12,10,11,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,11,15] [[2,11,2,15,14,15,14,15,7]]
    (by decide +kernel) (dead_all_cons checkedNode0784 rfl)

private theorem checkedNode0786 :
    Dead 4 [10,4,13,3,2,6,2,4,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,4,11] [[5,2,6,11,10,12,10,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode0785 rfl)

private theorem checkedNode0787 :
    Dead 1 [1,5,11,7,7,7,17,7,12] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,7,12] []
    (by decide +kernel) rfl

private theorem checkedNode0788 :
    Dead 2 [2,11,2,15,14,15,14,16,4] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,16,4] [[1,5,11,7,7,7,17,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode0787 rfl)

private theorem checkedNode0789 :
    Dead 3 [5,2,6,11,10,12,10,13,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,13,10] [[2,11,2,15,14,15,14,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0788 rfl)

private theorem checkedNode0790 :
    Dead 4 [10,4,13,3,2,6,2,8,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,8,1] [[5,2,6,11,10,12,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0789 rfl)

private theorem checkedNode0791 :
    Dead 4 [10,4,13,3,2,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,8,2] [[5,2,6,11,10,12,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode0789 rfl)

private theorem checkedNode0792 :
    Dead 2 [2,11,2,15,14,15,14,16,5] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,16,5] [[1,5,11,7,7,7,17,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode0787 rfl)

private theorem checkedNode0793 :
    Dead 3 [5,2,6,11,10,12,10,13,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,13,11] [[2,11,2,15,14,15,14,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode0792 rfl)

private theorem checkedNode0794 :
    Dead 4 [10,4,13,3,2,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,8,3] [[5,2,6,11,10,12,10,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode0793 rfl)

private theorem checkedNode0795 :
    Dead 1 [1,5,11,7,7,7,17,7,13] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,7,13] []
    (by decide +kernel) rfl

private theorem checkedNode0796 :
    Dead 2 [2,11,2,15,14,15,14,16,6] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,16,6] [[1,5,11,7,7,7,17,7,13]]
    (by decide +kernel) (dead_all_cons checkedNode0795 rfl)

private theorem checkedNode0797 :
    Dead 3 [5,2,6,11,10,12,10,13,14] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,13,14] [[2,11,2,15,14,15,14,16,6]]
    (by decide +kernel) (dead_all_cons checkedNode0796 rfl)

private theorem checkedNode0798 :
    Dead 4 [10,4,13,3,2,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,8,10] [[5,2,6,11,10,12,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode0797 rfl)

private theorem checkedNode0799 :
    Dead 2 [2,11,2,15,14,15,14,16,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,16,7] [[1,5,11,7,7,7,17,7,13]]
    (by decide +kernel) (dead_all_cons checkedNode0795 rfl)

private theorem checkedNode0800 :
    Dead 3 [5,2,6,11,10,12,10,13,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,13,15] [[2,11,2,15,14,15,14,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode0799 rfl)

private theorem checkedNode0801 :
    Dead 4 [10,4,13,3,2,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,8,11] [[5,2,6,11,10,12,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0800 rfl)

private theorem checkedNode0802 :
    Dead 4 [10,4,13,3,2,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,8,12] [[5,2,6,11,10,12,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode0800 rfl)

private theorem checkedNode0803 :
    Dead 1 [1,5,11,7,7,7,17,7,15] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,7,15] []
    (by decide +kernel) rfl

private theorem checkedNode0804 :
    Dead 2 [2,11,2,15,14,15,14,16,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,16,10] [[1,5,11,7,7,7,17,7,15]]
    (by decide +kernel) (dead_all_cons checkedNode0803 rfl)

private theorem checkedNode0805 :
    Dead 3 [5,2,6,11,10,12,10,14,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,14,1] [[2,11,2,15,14,15,14,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode0804 rfl)

private theorem checkedNode0806 :
    Dead 4 [10,4,13,3,2,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,9,3] [[5,2,6,11,10,12,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode0805 rfl)

private theorem checkedNode0807 :
    Dead 4 [10,4,13,3,2,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,9,4] [[5,2,6,11,10,12,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode0805 rfl)

private theorem checkedNode0808 :
    Dead 1 [1,5,11,7,7,7,17,8,4] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,4] []
    (by decide +kernel) rfl

private theorem checkedNode0809 :
    Dead 2 [2,11,2,15,14,15,14,17,9] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,17,9] [[1,5,11,7,7,7,17,8,4]]
    (by decide +kernel) (dead_all_cons checkedNode0808 rfl)

private theorem checkedNode0810 :
    Dead 3 [5,2,6,11,10,12,10,16,0] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,16,0] [[2,11,2,15,14,15,14,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode0809 rfl)

private theorem checkedNode0811 :
    Dead 4 [10,4,13,3,2,6,2,13,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,13,1] [[5,2,6,11,10,12,10,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode0810 rfl)

private theorem checkedNode0812 :
    Dead 4 [10,4,13,3,2,6,2,13,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,13,2] [[5,2,6,11,10,12,10,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode0810 rfl)

private theorem checkedNode0813 :
    Dead 1 [1,5,11,7,7,7,17,8,5] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,5] []
    (by decide +kernel) rfl

private theorem checkedNode0814 :
    Dead 2 [2,11,2,15,14,15,14,17,11] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,17,11] [[1,5,11,7,7,7,17,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0813 rfl)

private theorem checkedNode0815 :
    Dead 3 [5,2,6,11,10,12,10,16,4] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,16,4] [[2,11,2,15,14,15,14,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode0814 rfl)

private theorem checkedNode0816 :
    Dead 4 [10,4,13,3,2,6,2,13,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,13,10] [[5,2,6,11,10,12,10,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode0815 rfl)

private theorem checkedNode0817 :
    Dead 1 [1,5,11,7,7,7,17,8,6] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,6] []
    (by decide +kernel) rfl

private theorem checkedNode0818 :
    Dead 2 [2,11,2,15,14,15,14,17,12] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,17,12] [[1,5,11,7,7,7,17,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode0817 rfl)

private theorem checkedNode0819 :
    Dead 3 [5,2,6,11,10,12,10,16,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,16,5] [[2,11,2,15,14,15,14,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode0818 rfl)

private theorem checkedNode0820 :
    Dead 4 [10,4,13,3,2,6,2,13,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,13,11] [[5,2,6,11,10,12,10,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode0819 rfl)

private theorem checkedNode0821 :
    Dead 1 [1,5,11,7,7,7,17,8,9] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,9] []
    (by decide +kernel) rfl

private theorem checkedNode0822 :
    Dead 1 [1,5,11,7,7,7,17,8,14] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,14] []
    (by decide +kernel) rfl

private theorem checkedNode0823 :
    Dead 2 [2,11,2,15,14,15,14,18,9] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,18,9] [[1,5,11,7,7,7,17,8,9],[1,5,11,7,7,7,17,8,14]]
    (by decide +kernel) (dead_all_cons checkedNode0821 (dead_all_cons checkedNode0822 rfl))

private theorem checkedNode0824 :
    Dead 3 [5,2,6,11,10,12,10,18,0] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,18,0] [[2,11,2,15,14,15,14,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode0823 rfl)

private theorem checkedNode0825 :
    Dead 4 [10,4,13,3,2,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,17,1] [[5,2,6,11,10,12,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0824 rfl)

private theorem checkedNode0826 :
    Dead 4 [10,4,13,3,2,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,17,2] [[5,2,6,11,10,12,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode0824 rfl)

private theorem checkedNode0827 :
    Dead 1 [1,5,11,7,7,7,17,8,15] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,15] []
    (by decide +kernel) rfl

private theorem checkedNode0828 :
    Dead 2 [2,11,2,15,14,15,14,18,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,18,10] [[1,5,11,7,7,7,17,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0827 rfl)

private theorem checkedNode0829 :
    Dead 3 [5,2,6,11,10,12,10,18,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,18,1] [[2,11,2,15,14,15,14,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode0828 rfl)

private theorem checkedNode0830 :
    Dead 4 [10,4,13,3,2,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,17,3] [[5,2,6,11,10,12,10,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode0829 rfl)

private theorem checkedNode0831 :
    Dead 2 [2,11,2,15,14,15,14,18,11] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,18,11] [[1,5,11,7,7,7,17,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0827 rfl)

private theorem checkedNode0832 :
    Dead 3 [5,2,6,11,10,12,10,18,4] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,18,4] [[2,11,2,15,14,15,14,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0831 rfl)

private theorem checkedNode0833 :
    Dead 4 [10,4,13,3,2,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,17,10] [[5,2,6,11,10,12,10,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode0832 rfl)

private theorem checkedNode0834 :
    Dead 1 [1,5,11,7,7,7,17,8,16] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,16] []
    (by decide +kernel) rfl

private theorem checkedNode0835 :
    Dead 2 [2,11,2,15,14,15,14,18,12] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,18,12] [[1,5,11,7,7,7,17,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0834 rfl)

private theorem checkedNode0836 :
    Dead 3 [5,2,6,11,10,12,10,18,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,18,5] [[2,11,2,15,14,15,14,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode0835 rfl)

private theorem checkedNode0837 :
    Dead 4 [10,4,13,3,2,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,17,11] [[5,2,6,11,10,12,10,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0836 rfl)

private theorem checkedNode0838 :
    Dead 4 [10,4,13,3,2,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,17,12] [[5,2,6,11,10,12,10,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode0836 rfl)

private theorem checkedNode0839 :
    Dead 1 [1,5,11,7,7,7,17,8,17] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,17] []
    (by decide +kernel) rfl

private theorem checkedNode0840 :
    Dead 2 [2,11,2,15,14,15,14,18,15] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,18,15] [[1,5,11,7,7,7,17,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode0839 rfl)

private theorem checkedNode0841 :
    Dead 3 [5,2,6,11,10,12,10,18,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,18,11] [[2,11,2,15,14,15,14,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0840 rfl)

private theorem checkedNode0842 :
    Dead 4 [10,4,13,3,2,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,18,3] [[5,2,6,11,10,12,10,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0841 rfl)

private theorem checkedNode0843 :
    Dead 4 [10,4,13,3,2,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,18,4] [[5,2,6,11,10,12,10,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode0841 rfl)

private theorem checkedNode0844 :
    Dead 1 [1,5,11,7,7,7,17,8,18] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,17,8,18] []
    (by decide +kernel) rfl

private theorem checkedNode0845 :
    Dead 2 [2,11,2,15,14,15,14,18,17] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,14,18,17] [[1,5,11,7,7,7,17,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode0844 rfl)

private theorem checkedNode0846 :
    Dead 3 [5,2,6,11,10,12,10,18,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,18,15] [[2,11,2,15,14,15,14,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode0845 rfl)

private theorem checkedNode0847 :
    Dead 4 [10,4,13,3,2,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,18,12] [[5,2,6,11,10,12,10,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode0846 rfl)

private theorem checkedNode0848 :
    Dead 3 [5,2,6,11,10,12,10,18,16] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,10,18,16] [[2,11,2,15,14,15,14,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode0845 rfl)

private theorem checkedNode0849 :
    Dead 4 [10,4,13,3,2,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,2,18,13] [[5,2,6,11,10,12,10,18,16]]
    (by decide +kernel) (dead_all_cons checkedNode0848 rfl)

private theorem checkedNode0850 :
    Dead 1 [1,5,11,7,7,7,18,9,12] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,9,12] []
    (by decide +kernel) rfl

private theorem checkedNode0851 :
    Dead 2 [2,11,2,15,14,15,17,0,5] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,0,5] [[1,5,11,7,7,7,18,9,12]]
    (by decide +kernel) (dead_all_cons checkedNode0850 rfl)

private theorem checkedNode0852 :
    Dead 3 [5,2,6,11,10,12,15,1,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,1,10] [[2,11,2,15,14,15,17,0,5]]
    (by decide +kernel) (dead_all_cons checkedNode0851 rfl)

private theorem checkedNode0853 :
    Dead 4 [10,4,13,3,2,6,11,4,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,4,1] [[5,2,6,11,10,12,15,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode0852 rfl)

private theorem checkedNode0854 :
    Dead 3 [5,2,6,11,10,12,15,1,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,1,11] [[2,11,2,15,14,15,17,0,5]]
    (by decide +kernel) (dead_all_cons checkedNode0851 rfl)

private theorem checkedNode0855 :
    Dead 4 [10,4,13,3,2,6,11,4,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,4,2] [[5,2,6,11,10,12,15,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode0854 rfl)

private theorem checkedNode0856 :
    Dead 1 [1,5,11,7,7,7,18,9,13] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,9,13] []
    (by decide +kernel) rfl

private theorem checkedNode0857 :
    Dead 2 [2,11,2,15,14,15,17,0,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,0,7] [[1,5,11,7,7,7,18,9,13]]
    (by decide +kernel) (dead_all_cons checkedNode0856 rfl)

private theorem checkedNode0858 :
    Dead 3 [5,2,6,11,10,12,15,1,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,1,15] [[2,11,2,15,14,15,17,0,7]]
    (by decide +kernel) (dead_all_cons checkedNode0857 rfl)

private theorem checkedNode0859 :
    Dead 4 [10,4,13,3,2,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,4,10] [[5,2,6,11,10,12,15,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode0858 rfl)

private theorem checkedNode0860 :
    Dead 4 [10,4,13,3,2,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,4,11] [[5,2,6,11,10,12,15,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode0858 rfl)

private theorem checkedNode0861 :
    Dead 1 [1,5,11,7,7,7,18,10,2] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,10,2] []
    (by decide +kernel) rfl

private theorem checkedNode0862 :
    Dead 2 [2,11,2,15,14,15,17,1,5] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,1,5] [[1,5,11,7,7,7,18,10,2]]
    (by decide +kernel) (dead_all_cons checkedNode0861 rfl)

private theorem checkedNode0863 :
    Dead 3 [5,2,6,11,10,12,15,3,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,3,10] [[2,11,2,15,14,15,17,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode0862 rfl)

private theorem checkedNode0864 :
    Dead 4 [10,4,13,3,2,6,11,8,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,8,1] [[5,2,6,11,10,12,15,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode0863 rfl)

private theorem checkedNode0865 :
    Dead 3 [5,2,6,11,10,12,15,3,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,3,11] [[2,11,2,15,14,15,17,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode0862 rfl)

private theorem checkedNode0866 :
    Dead 4 [10,4,13,3,2,6,11,8,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,8,2] [[5,2,6,11,10,12,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0865 rfl)

private theorem checkedNode0867 :
    Dead 4 [10,4,13,3,2,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,8,3] [[5,2,6,11,10,12,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0865 rfl)

private theorem checkedNode0868 :
    Dead 1 [1,5,11,7,7,7,18,10,3] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,10,3] []
    (by decide +kernel) rfl

private theorem checkedNode0869 :
    Dead 2 [2,11,2,15,14,15,17,1,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,1,7] [[1,5,11,7,7,7,18,10,3]]
    (by decide +kernel) (dead_all_cons checkedNode0868 rfl)

private theorem checkedNode0870 :
    Dead 3 [5,2,6,11,10,12,15,3,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,3,15] [[2,11,2,15,14,15,17,1,7]]
    (by decide +kernel) (dead_all_cons checkedNode0869 rfl)

private theorem checkedNode0871 :
    Dead 4 [10,4,13,3,2,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,8,10] [[5,2,6,11,10,12,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0870 rfl)

private theorem checkedNode0872 :
    Dead 4 [10,4,13,3,2,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,8,11] [[5,2,6,11,10,12,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0870 rfl)

private theorem checkedNode0873 :
    Dead 2 [2,11,2,15,14,15,17,1,8] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,1,8] [[1,5,11,7,7,7,18,10,3]]
    (by decide +kernel) (dead_all_cons checkedNode0868 rfl)

private theorem checkedNode0874 :
    Dead 3 [5,2,6,11,10,12,15,3,16] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,3,16] [[2,11,2,15,14,15,17,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode0873 rfl)

private theorem checkedNode0875 :
    Dead 4 [10,4,13,3,2,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,8,12] [[5,2,6,11,10,12,15,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode0874 rfl)

private theorem checkedNode0876 :
    Dead 1 [1,5,11,7,7,7,18,10,14] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,10,14] []
    (by decide +kernel) rfl

private theorem checkedNode0877 :
    Dead 2 [2,11,2,15,14,15,17,2,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,2,10] [[1,5,11,7,7,7,18,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode0876 rfl)

private theorem checkedNode0878 :
    Dead 3 [5,2,6,11,10,12,15,6,0] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,6,0] [[2,11,2,15,14,15,17,2,10]]
    (by decide +kernel) (dead_all_cons checkedNode0877 rfl)

private theorem checkedNode0879 :
    Dead 4 [10,4,13,3,2,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,13,1] [[5,2,6,11,10,12,15,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode0878 rfl)

private theorem checkedNode0880 :
    Dead 3 [5,2,6,11,10,12,15,6,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,6,1] [[2,11,2,15,14,15,17,2,10]]
    (by decide +kernel) (dead_all_cons checkedNode0877 rfl)

private theorem checkedNode0881 :
    Dead 4 [10,4,13,3,2,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,13,2] [[5,2,6,11,10,12,15,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode0880 rfl)

private theorem checkedNode0882 :
    Dead 1 [1,5,11,7,7,7,18,10,15] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,10,15] []
    (by decide +kernel) rfl

private theorem checkedNode0883 :
    Dead 2 [2,11,2,15,14,15,17,2,12] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,2,12] [[1,5,11,7,7,7,18,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode0882 rfl)

private theorem checkedNode0884 :
    Dead 3 [5,2,6,11,10,12,15,6,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,6,5] [[2,11,2,15,14,15,17,2,12]]
    (by decide +kernel) (dead_all_cons checkedNode0883 rfl)

private theorem checkedNode0885 :
    Dead 4 [10,4,13,3,2,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,13,10] [[5,2,6,11,10,12,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0884 rfl)

private theorem checkedNode0886 :
    Dead 4 [10,4,13,3,2,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,13,11] [[5,2,6,11,10,12,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode0884 rfl)

private theorem checkedNode0887 :
    Dead 1 [1,5,11,7,7,7,18,11,4] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,11,4] []
    (by decide +kernel) rfl

private theorem checkedNode0888 :
    Dead 2 [2,11,2,15,14,15,17,3,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,3,10] [[1,5,11,7,7,7,18,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode0887 rfl)

private theorem checkedNode0889 :
    Dead 3 [5,2,6,11,10,12,15,8,0] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,8,0] [[2,11,2,15,14,15,17,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode0888 rfl)

private theorem checkedNode0890 :
    Dead 4 [10,4,13,3,2,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,17,1] [[5,2,6,11,10,12,15,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode0889 rfl)

private theorem checkedNode0891 :
    Dead 3 [5,2,6,11,10,12,15,8,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,8,1] [[2,11,2,15,14,15,17,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode0888 rfl)

private theorem checkedNode0892 :
    Dead 4 [10,4,13,3,2,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,17,2] [[5,2,6,11,10,12,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0891 rfl)

private theorem checkedNode0893 :
    Dead 4 [10,4,13,3,2,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,17,3] [[5,2,6,11,10,12,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode0891 rfl)

private theorem checkedNode0894 :
    Dead 1 [1,5,11,7,7,7,18,11,5] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,11,5] []
    (by decide +kernel) rfl

private theorem checkedNode0895 :
    Dead 2 [2,11,2,15,14,15,17,3,12] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,3,12] [[1,5,11,7,7,7,18,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode0894 rfl)

private theorem checkedNode0896 :
    Dead 3 [5,2,6,11,10,12,15,8,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,8,5] [[2,11,2,15,14,15,17,3,12]]
    (by decide +kernel) (dead_all_cons checkedNode0895 rfl)

private theorem checkedNode0897 :
    Dead 4 [10,4,13,3,2,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,17,10] [[5,2,6,11,10,12,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0896 rfl)

private theorem checkedNode0898 :
    Dead 4 [10,4,13,3,2,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,17,11] [[5,2,6,11,10,12,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode0896 rfl)

private theorem checkedNode0899 :
    Dead 1 [1,5,11,7,7,7,18,11,6] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,11,6] []
    (by decide +kernel) rfl

private theorem checkedNode0900 :
    Dead 2 [2,11,2,15,14,15,17,3,13] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,3,13] [[1,5,11,7,7,7,18,11,6]]
    (by decide +kernel) (dead_all_cons checkedNode0899 rfl)

private theorem checkedNode0901 :
    Dead 3 [5,2,6,11,10,12,15,8,6] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,8,6] [[2,11,2,15,14,15,17,3,13]]
    (by decide +kernel) (dead_all_cons checkedNode0900 rfl)

private theorem checkedNode0902 :
    Dead 4 [10,4,13,3,2,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,17,12] [[5,2,6,11,10,12,15,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode0901 rfl)

private theorem checkedNode0903 :
    Dead 1 [1,5,11,7,7,7,18,11,7] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,11,7] []
    (by decide +kernel) rfl

private theorem checkedNode0904 :
    Dead 2 [2,11,2,15,14,15,17,3,15] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,3,15] [[1,5,11,7,7,7,18,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0903 rfl)

private theorem checkedNode0905 :
    Dead 3 [5,2,6,11,10,12,15,8,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,8,11] [[2,11,2,15,14,15,17,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0904 rfl)

private theorem checkedNode0906 :
    Dead 4 [10,4,13,3,2,6,11,18,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,18,3] [[5,2,6,11,10,12,15,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0905 rfl)

private theorem checkedNode0907 :
    Dead 2 [2,11,2,15,14,15,17,3,16] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,3,16] [[1,5,11,7,7,7,18,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0903 rfl)

private theorem checkedNode0908 :
    Dead 3 [5,2,6,11,10,12,15,8,12] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,8,12] [[2,11,2,15,14,15,17,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode0907 rfl)

private theorem checkedNode0909 :
    Dead 4 [10,4,13,3,2,6,11,18,4] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,18,4] [[5,2,6,11,10,12,15,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode0908 rfl)

private theorem checkedNode0910 :
    Dead 1 [1,5,11,7,7,7,18,11,8] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,7,18,11,8] []
    (by decide +kernel) rfl

private theorem checkedNode0911 :
    Dead 2 [2,11,2,15,14,15,17,3,18] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,15,17,3,18] [[1,5,11,7,7,7,18,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode0910 rfl)

private theorem checkedNode0912 :
    Dead 3 [5,2,6,11,10,12,15,8,16] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,12,15,8,16] [[2,11,2,15,14,15,17,3,18]]
    (by decide +kernel) (dead_all_cons checkedNode0911 rfl)

private theorem checkedNode0913 :
    Dead 4 [10,4,13,3,2,6,11,18,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,18,12] [[5,2,6,11,10,12,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0912 rfl)

private theorem checkedNode0914 :
    Dead 4 [10,4,13,3,2,6,11,18,13] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,6,11,18,13] [[5,2,6,11,10,12,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0912 rfl)

private theorem checkedNode0915 :
    Dead 1 [1,5,11,7,7,9,1,0,10] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,0,10] []
    (by decide +kernel) rfl

private theorem checkedNode0916 :
    Dead 2 [2,11,2,15,14,18,2,1,0] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,1,0] [[1,5,11,7,7,9,1,0,10]]
    (by decide +kernel) (dead_all_cons checkedNode0915 rfl)

private theorem checkedNode0917 :
    Dead 3 [5,2,6,11,10,17,5,2,0] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,2,0] [[2,11,2,15,14,18,2,1,0]]
    (by decide +kernel) (dead_all_cons checkedNode0916 rfl)

private theorem checkedNode0918 :
    Dead 4 [10,4,13,3,2,15,11,4,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,4,1] [[5,2,6,11,10,17,5,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode0917 rfl)

private theorem checkedNode0919 :
    Dead 3 [5,2,6,11,10,17,5,2,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,2,1] [[2,11,2,15,14,18,2,1,0]]
    (by decide +kernel) (dead_all_cons checkedNode0916 rfl)

private theorem checkedNode0920 :
    Dead 4 [10,4,13,3,2,15,11,4,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,4,2] [[5,2,6,11,10,17,5,2,1]]
    (by decide +kernel) (dead_all_cons checkedNode0919 rfl)

private theorem checkedNode0921 :
    Dead 1 [1,5,11,7,7,9,1,0,11] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,0,11] []
    (by decide +kernel) rfl

private theorem checkedNode0922 :
    Dead 2 [2,11,2,15,14,18,2,1,2] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,1,2] [[1,5,11,7,7,9,1,0,11]]
    (by decide +kernel) (dead_all_cons checkedNode0921 rfl)

private theorem checkedNode0923 :
    Dead 3 [5,2,6,11,10,17,5,2,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,2,5] [[2,11,2,15,14,18,2,1,2]]
    (by decide +kernel) (dead_all_cons checkedNode0922 rfl)

private theorem checkedNode0924 :
    Dead 4 [10,4,13,3,2,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,4,10] [[5,2,6,11,10,17,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode0923 rfl)

private theorem checkedNode0925 :
    Dead 4 [10,4,13,3,2,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,4,11] [[5,2,6,11,10,17,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode0923 rfl)

private theorem checkedNode0926 :
    Dead 1 [1,5,11,7,7,9,1,1,0] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,1,0] []
    (by decide +kernel) rfl

private theorem checkedNode0927 :
    Dead 2 [2,11,2,15,14,18,2,2,0] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,2,0] [[1,5,11,7,7,9,1,1,0]]
    (by decide +kernel) (dead_all_cons checkedNode0926 rfl)

private theorem checkedNode0928 :
    Dead 3 [5,2,6,11,10,17,5,4,0] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,4,0] [[2,11,2,15,14,18,2,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode0927 rfl)

private theorem checkedNode0929 :
    Dead 4 [10,4,13,3,2,15,11,8,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,8,1] [[5,2,6,11,10,17,5,4,0]]
    (by decide +kernel) (dead_all_cons checkedNode0928 rfl)

private theorem checkedNode0930 :
    Dead 3 [5,2,6,11,10,17,5,4,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,4,1] [[2,11,2,15,14,18,2,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode0927 rfl)

private theorem checkedNode0931 :
    Dead 4 [10,4,13,3,2,15,11,8,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,8,2] [[5,2,6,11,10,17,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode0930 rfl)

private theorem checkedNode0932 :
    Dead 4 [10,4,13,3,2,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,8,3] [[5,2,6,11,10,17,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode0930 rfl)

private theorem checkedNode0933 :
    Dead 1 [1,5,11,7,7,9,1,1,1] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,1,1] []
    (by decide +kernel) rfl

private theorem checkedNode0934 :
    Dead 2 [2,11,2,15,14,18,2,2,2] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,2,2] [[1,5,11,7,7,9,1,1,1]]
    (by decide +kernel) (dead_all_cons checkedNode0933 rfl)

private theorem checkedNode0935 :
    Dead 3 [5,2,6,11,10,17,5,4,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,4,5] [[2,11,2,15,14,18,2,2,2]]
    (by decide +kernel) (dead_all_cons checkedNode0934 rfl)

private theorem checkedNode0936 :
    Dead 4 [10,4,13,3,2,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,8,10] [[5,2,6,11,10,17,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0935 rfl)

private theorem checkedNode0937 :
    Dead 4 [10,4,13,3,2,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,8,11] [[5,2,6,11,10,17,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0935 rfl)

private theorem checkedNode0938 :
    Dead 2 [2,11,2,15,14,18,2,2,3] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,2,3] [[1,5,11,7,7,9,1,1,1]]
    (by decide +kernel) (dead_all_cons checkedNode0933 rfl)

private theorem checkedNode0939 :
    Dead 3 [5,2,6,11,10,17,5,4,6] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,4,6] [[2,11,2,15,14,18,2,2,3]]
    (by decide +kernel) (dead_all_cons checkedNode0938 rfl)

private theorem checkedNode0940 :
    Dead 4 [10,4,13,3,2,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,8,12] [[5,2,6,11,10,17,5,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode0939 rfl)

private theorem checkedNode0941 :
    Dead 1 [1,5,11,7,7,9,1,1,12] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,1,12] []
    (by decide +kernel) rfl

private theorem checkedNode0942 :
    Dead 2 [2,11,2,15,14,18,2,3,5] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,3,5] [[1,5,11,7,7,9,1,1,12]]
    (by decide +kernel) (dead_all_cons checkedNode0941 rfl)

private theorem checkedNode0943 :
    Dead 3 [5,2,6,11,10,17,5,6,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,6,10] [[2,11,2,15,14,18,2,3,5]]
    (by decide +kernel) (dead_all_cons checkedNode0942 rfl)

private theorem checkedNode0944 :
    Dead 4 [10,4,13,3,2,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,13,1] [[5,2,6,11,10,17,5,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode0943 rfl)

private theorem checkedNode0945 :
    Dead 3 [5,2,6,11,10,17,5,6,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,6,11] [[2,11,2,15,14,18,2,3,5]]
    (by decide +kernel) (dead_all_cons checkedNode0942 rfl)

private theorem checkedNode0946 :
    Dead 4 [10,4,13,3,2,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,13,2] [[5,2,6,11,10,17,5,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode0945 rfl)

private theorem checkedNode0947 :
    Dead 1 [1,5,11,7,7,9,1,1,13] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,1,13] []
    (by decide +kernel) rfl

private theorem checkedNode0948 :
    Dead 2 [2,11,2,15,14,18,2,3,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,3,7] [[1,5,11,7,7,9,1,1,13]]
    (by decide +kernel) (dead_all_cons checkedNode0947 rfl)

private theorem checkedNode0949 :
    Dead 3 [5,2,6,11,10,17,5,6,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,6,15] [[2,11,2,15,14,18,2,3,7]]
    (by decide +kernel) (dead_all_cons checkedNode0948 rfl)

private theorem checkedNode0950 :
    Dead 4 [10,4,13,3,2,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,13,10] [[5,2,6,11,10,17,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode0949 rfl)

private theorem checkedNode0951 :
    Dead 4 [10,4,13,3,2,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,13,11] [[5,2,6,11,10,17,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode0949 rfl)

private theorem checkedNode0952 :
    Dead 1 [1,5,11,7,7,9,1,2,2] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,2,2] []
    (by decide +kernel) rfl

private theorem checkedNode0953 :
    Dead 2 [2,11,2,15,14,18,2,4,5] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,4,5] [[1,5,11,7,7,9,1,2,2]]
    (by decide +kernel) (dead_all_cons checkedNode0952 rfl)

private theorem checkedNode0954 :
    Dead 3 [5,2,6,11,10,17,5,8,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,8,10] [[2,11,2,15,14,18,2,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0953 rfl)

private theorem checkedNode0955 :
    Dead 4 [10,4,13,3,2,15,11,17,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,17,1] [[5,2,6,11,10,17,5,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode0954 rfl)

private theorem checkedNode0956 :
    Dead 3 [5,2,6,11,10,17,5,8,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,8,11] [[2,11,2,15,14,18,2,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode0953 rfl)

private theorem checkedNode0957 :
    Dead 4 [10,4,13,3,2,15,11,17,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,17,2] [[5,2,6,11,10,17,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0956 rfl)

private theorem checkedNode0958 :
    Dead 4 [10,4,13,3,2,15,11,17,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,17,3] [[5,2,6,11,10,17,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode0956 rfl)

private theorem checkedNode0959 :
    Dead 1 [1,5,11,7,7,9,1,2,3] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,2,3] []
    (by decide +kernel) rfl

private theorem checkedNode0960 :
    Dead 2 [2,11,2,15,14,18,2,4,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,4,7] [[1,5,11,7,7,9,1,2,3]]
    (by decide +kernel) (dead_all_cons checkedNode0959 rfl)

private theorem checkedNode0961 :
    Dead 3 [5,2,6,11,10,17,5,8,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,8,15] [[2,11,2,15,14,18,2,4,7]]
    (by decide +kernel) (dead_all_cons checkedNode0960 rfl)

private theorem checkedNode0962 :
    Dead 4 [10,4,13,3,2,15,11,17,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,17,10] [[5,2,6,11,10,17,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0961 rfl)

private theorem checkedNode0963 :
    Dead 4 [10,4,13,3,2,15,11,17,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,17,11] [[5,2,6,11,10,17,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode0961 rfl)

private theorem checkedNode0964 :
    Dead 1 [1,5,11,7,7,9,1,2,4] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,2,4] []
    (by decide +kernel) rfl

private theorem checkedNode0965 :
    Dead 2 [2,11,2,15,14,18,2,4,8] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,4,8] [[1,5,11,7,7,9,1,2,4]]
    (by decide +kernel) (dead_all_cons checkedNode0964 rfl)

private theorem checkedNode0966 :
    Dead 3 [5,2,6,11,10,17,5,8,16] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,8,16] [[2,11,2,15,14,18,2,4,8]]
    (by decide +kernel) (dead_all_cons checkedNode0965 rfl)

private theorem checkedNode0967 :
    Dead 4 [10,4,13,3,2,15,11,17,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,17,12] [[5,2,6,11,10,17,5,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode0966 rfl)

private theorem checkedNode0968 :
    Dead 1 [1,5,11,7,7,9,1,2,5] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,2,5] []
    (by decide +kernel) rfl

private theorem checkedNode0969 :
    Dead 2 [2,11,2,15,14,18,2,4,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,4,10] [[1,5,11,7,7,9,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode0968 rfl)

private theorem checkedNode0970 :
    Dead 3 [5,2,6,11,10,17,5,9,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,9,1] [[2,11,2,15,14,18,2,4,10]]
    (by decide +kernel) (dead_all_cons checkedNode0969 rfl)

private theorem checkedNode0971 :
    Dead 4 [10,4,13,3,2,15,11,18,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,18,3] [[5,2,6,11,10,17,5,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0970 rfl)

private theorem checkedNode0972 :
    Dead 2 [2,11,2,15,14,18,2,4,11] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,4,11] [[1,5,11,7,7,9,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode0968 rfl)

private theorem checkedNode0973 :
    Dead 3 [5,2,6,11,10,17,5,9,2] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,9,2] [[2,11,2,15,14,18,2,4,11]]
    (by decide +kernel) (dead_all_cons checkedNode0972 rfl)

private theorem checkedNode0974 :
    Dead 4 [10,4,13,3,2,15,11,18,4] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,18,4] [[5,2,6,11,10,17,5,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode0973 rfl)

private theorem checkedNode0975 :
    Dead 1 [1,5,11,7,7,9,1,2,6] = true :=
  dead_succ_of_cover 0 [1,5,11,7,7,9,1,2,6] []
    (by decide +kernel) rfl

private theorem checkedNode0976 :
    Dead 2 [2,11,2,15,14,18,2,4,13] = true :=
  dead_succ_of_cover 1 [2,11,2,15,14,18,2,4,13] [[1,5,11,7,7,9,1,2,6]]
    (by decide +kernel) (dead_all_cons checkedNode0975 rfl)

private theorem checkedNode0977 :
    Dead 3 [5,2,6,11,10,17,5,9,6] = true :=
  dead_succ_of_cover 2 [5,2,6,11,10,17,5,9,6] [[2,11,2,15,14,18,2,4,13]]
    (by decide +kernel) (dead_all_cons checkedNode0976 rfl)

private theorem checkedNode0978 :
    Dead 4 [10,4,13,3,2,15,11,18,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,18,12] [[5,2,6,11,10,17,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode0977 rfl)

private theorem checkedNode0979 :
    Dead 4 [10,4,13,3,2,15,11,18,13] = true :=
  dead_succ_of_cover 3 [10,4,13,3,2,15,11,18,13] [[5,2,6,11,10,17,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode0977 rfl)

private theorem checkedNode0980 :
    Dead 1 [1,5,11,7,8,10,7,5,12] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,7,5,12] []
    (by decide +kernel) rfl

private theorem checkedNode0981 :
    Dead 2 [2,11,2,15,17,0,15,11,4] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,11,4] [[1,5,11,7,8,10,7,5,12]]
    (by decide +kernel) (dead_all_cons checkedNode0980 rfl)

private theorem checkedNode0982 :
    Dead 3 [5,2,6,11,15,2,11,3,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,3,10] [[2,11,2,15,17,0,15,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode0981 rfl)

private theorem checkedNode0983 :
    Dead 4 [10,4,13,3,11,6,2,8,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,8,1] [[5,2,6,11,15,2,11,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode0982 rfl)

private theorem checkedNode0984 :
    Dead 2 [2,11,2,15,17,0,15,11,5] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,11,5] [[1,5,11,7,8,10,7,5,12]]
    (by decide +kernel) (dead_all_cons checkedNode0980 rfl)

private theorem checkedNode0985 :
    Dead 3 [5,2,6,11,15,2,11,3,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,3,11] [[2,11,2,15,17,0,15,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode0984 rfl)

private theorem checkedNode0986 :
    Dead 4 [10,4,13,3,11,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,8,2] [[5,2,6,11,15,2,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0985 rfl)

private theorem checkedNode0987 :
    Dead 4 [10,4,13,3,11,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,8,3] [[5,2,6,11,15,2,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode0985 rfl)

private theorem checkedNode0988 :
    Dead 1 [1,5,11,7,8,10,7,5,13] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,7,5,13] []
    (by decide +kernel) rfl

private theorem checkedNode0989 :
    Dead 2 [2,11,2,15,17,0,15,11,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,11,7] [[1,5,11,7,8,10,7,5,13]]
    (by decide +kernel) (dead_all_cons checkedNode0988 rfl)

private theorem checkedNode0990 :
    Dead 3 [5,2,6,11,15,2,11,3,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,3,15] [[2,11,2,15,17,0,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0989 rfl)

private theorem checkedNode0991 :
    Dead 4 [10,4,13,3,11,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,8,10] [[5,2,6,11,15,2,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0990 rfl)

private theorem checkedNode0992 :
    Dead 4 [10,4,13,3,11,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,8,11] [[5,2,6,11,15,2,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode0990 rfl)

private theorem checkedNode0993 :
    Dead 3 [5,2,6,11,15,2,11,3,16] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,3,16] [[2,11,2,15,17,0,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode0989 rfl)

private theorem checkedNode0994 :
    Dead 4 [10,4,13,3,11,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,8,12] [[5,2,6,11,15,2,11,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode0993 rfl)

private theorem checkedNode0995 :
    Dead 1 [1,5,11,7,8,10,7,5,15] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,7,5,15] []
    (by decide +kernel) rfl

private theorem checkedNode0996 :
    Dead 2 [2,11,2,15,17,0,15,11,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,11,10] [[1,5,11,7,8,10,7,5,15]]
    (by decide +kernel) (dead_all_cons checkedNode0995 rfl)

private theorem checkedNode0997 :
    Dead 3 [5,2,6,11,15,2,11,4,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,4,1] [[2,11,2,15,17,0,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0996 rfl)

private theorem checkedNode0998 :
    Dead 1 [1,5,11,7,8,10,7,7,0] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,7,7,0] []
    (by decide +kernel) rfl

private theorem checkedNode0999 :
    Dead 2 [2,11,2,15,17,0,15,14,0] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,14,0] [[1,5,11,7,8,10,7,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode0998 rfl)

private theorem checkedNode1000 :
    Dead 3 [5,2,6,11,15,2,11,9,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,9,1] [[2,11,2,15,17,0,15,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode0999 rfl)

private theorem checkedNode1001 :
    Dead 4 [10,4,13,3,11,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,9,3] [[5,2,6,11,15,2,11,4,1],[5,2,6,11,15,2,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode0997 (dead_all_cons checkedNode1000 rfl))

private theorem checkedNode1002 :
    Dead 3 [5,2,6,11,15,2,11,4,2] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,4,2] [[2,11,2,15,17,0,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode0996 rfl)

private theorem checkedNode1003 :
    Dead 4 [10,4,13,3,11,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,9,4] [[5,2,6,11,15,2,11,4,2],[5,2,6,11,15,2,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1002 (dead_all_cons checkedNode1000 rfl))

private theorem checkedNode1004 :
    Dead 1 [1,5,11,7,8,10,7,6,15] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,7,6,15] []
    (by decide +kernel) rfl

private theorem checkedNode1005 :
    Dead 2 [2,11,2,15,17,0,15,13,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,13,10] [[1,5,11,7,8,10,7,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1004 rfl)

private theorem checkedNode1006 :
    Dead 3 [5,2,6,11,15,2,11,8,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,8,1] [[2,11,2,15,17,0,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1005 rfl)

private theorem checkedNode1007 :
    Dead 4 [10,4,13,3,11,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,17,2] [[5,2,6,11,15,2,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1006 rfl)

private theorem checkedNode1008 :
    Dead 4 [10,4,13,3,11,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,17,3] [[5,2,6,11,15,2,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1006 rfl)

private theorem checkedNode1009 :
    Dead 1 [1,5,11,7,8,10,7,6,16] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,7,6,16] []
    (by decide +kernel) rfl

private theorem checkedNode1010 :
    Dead 2 [2,11,2,15,17,0,15,13,12] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,13,12] [[1,5,11,7,8,10,7,6,16]]
    (by decide +kernel) (dead_all_cons checkedNode1009 rfl)

private theorem checkedNode1011 :
    Dead 3 [5,2,6,11,15,2,11,8,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,8,5] [[2,11,2,15,17,0,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode1010 rfl)

private theorem checkedNode1012 :
    Dead 4 [10,4,13,3,11,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,17,10] [[5,2,6,11,15,2,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1011 rfl)

private theorem checkedNode1013 :
    Dead 4 [10,4,13,3,11,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,17,11] [[5,2,6,11,15,2,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1011 rfl)

private theorem checkedNode1014 :
    Dead 3 [5,2,6,11,15,2,11,8,6] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,8,6] [[2,11,2,15,17,0,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode1010 rfl)

private theorem checkedNode1015 :
    Dead 4 [10,4,13,3,11,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,17,12] [[5,2,6,11,15,2,11,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode1014 rfl)

private theorem checkedNode1016 :
    Dead 1 [1,5,11,7,8,10,7,6,17] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,7,6,17] []
    (by decide +kernel) rfl

private theorem checkedNode1017 :
    Dead 2 [2,11,2,15,17,0,15,13,15] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,13,15] [[1,5,11,7,8,10,7,6,17]]
    (by decide +kernel) (dead_all_cons checkedNode1016 rfl)

private theorem checkedNode1018 :
    Dead 3 [5,2,6,11,15,2,11,8,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,8,11] [[2,11,2,15,17,0,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1017 rfl)

private theorem checkedNode1019 :
    Dead 4 [10,4,13,3,11,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,18,3] [[5,2,6,11,15,2,11,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1018 rfl)

private theorem checkedNode1020 :
    Dead 3 [5,2,6,11,15,2,11,8,12] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,8,12] [[2,11,2,15,17,0,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1017 rfl)

private theorem checkedNode1021 :
    Dead 4 [10,4,13,3,11,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,18,4] [[5,2,6,11,15,2,11,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode1020 rfl)

private theorem checkedNode1022 :
    Dead 1 [1,5,11,7,8,10,7,6,18] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,7,6,18] []
    (by decide +kernel) rfl

private theorem checkedNode1023 :
    Dead 2 [2,11,2,15,17,0,15,13,17] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,15,13,17] [[1,5,11,7,8,10,7,6,18]]
    (by decide +kernel) (dead_all_cons checkedNode1022 rfl)

private theorem checkedNode1024 :
    Dead 3 [5,2,6,11,15,2,11,8,16] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,11,8,16] [[2,11,2,15,17,0,15,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode1023 rfl)

private theorem checkedNode1025 :
    Dead 4 [10,4,13,3,11,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,18,12] [[5,2,6,11,15,2,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1024 rfl)

private theorem checkedNode1026 :
    Dead 4 [10,4,13,3,11,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,2,18,13] [[5,2,6,11,15,2,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1024 rfl)

private theorem checkedNode1027 :
    Dead 1 [1,5,11,7,8,10,8,7,12] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,8,7,12] []
    (by decide +kernel) rfl

private theorem checkedNode1028 :
    Dead 2 [2,11,2,15,17,0,17,15,4] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,17,15,4] [[1,5,11,7,8,10,8,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode1027 rfl)

private theorem checkedNode1029 :
    Dead 3 [5,2,6,11,15,2,15,11,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,15,11,10] [[2,11,2,15,17,0,17,15,4]]
    (by decide +kernel) (dead_all_cons checkedNode1028 rfl)

private theorem checkedNode1030 :
    Dead 4 [10,4,13,3,11,6,11,4,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,11,4,1] [[5,2,6,11,15,2,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1029 rfl)

private theorem checkedNode1031 :
    Dead 4 [10,4,13,3,11,6,11,4,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,11,4,2] [[5,2,6,11,15,2,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1029 rfl)

private theorem checkedNode1032 :
    Dead 1 [1,5,11,7,8,10,8,7,13] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,8,7,13] []
    (by decide +kernel) rfl

private theorem checkedNode1033 :
    Dead 2 [2,11,2,15,17,0,17,15,6] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,17,15,6] [[1,5,11,7,8,10,8,7,13]]
    (by decide +kernel) (dead_all_cons checkedNode1032 rfl)

private theorem checkedNode1034 :
    Dead 3 [5,2,6,11,15,2,15,11,14] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,15,11,14] [[2,11,2,15,17,0,17,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode1033 rfl)

private theorem checkedNode1035 :
    Dead 4 [10,4,13,3,11,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,11,4,10] [[5,2,6,11,15,2,15,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode1034 rfl)

private theorem checkedNode1036 :
    Dead 2 [2,11,2,15,17,0,17,15,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,17,15,7] [[1,5,11,7,8,10,8,7,13]]
    (by decide +kernel) (dead_all_cons checkedNode1032 rfl)

private theorem checkedNode1037 :
    Dead 3 [5,2,6,11,15,2,15,11,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,15,11,15] [[2,11,2,15,17,0,17,15,7]]
    (by decide +kernel) (dead_all_cons checkedNode1036 rfl)

private theorem checkedNode1038 :
    Dead 4 [10,4,13,3,11,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,11,4,11] [[5,2,6,11,15,2,15,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode1037 rfl)

private theorem checkedNode1039 :
    Dead 1 [1,5,11,7,8,10,8,8,15] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,8,8,15] []
    (by decide +kernel) rfl

private theorem checkedNode1040 :
    Dead 2 [2,11,2,15,17,0,17,17,11] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,17,17,11] [[1,5,11,7,8,10,8,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1039 rfl)

private theorem checkedNode1041 :
    Dead 3 [5,2,6,11,15,2,15,16,4] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,15,16,4] [[2,11,2,15,17,0,17,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode1040 rfl)

private theorem checkedNode1042 :
    Dead 4 [10,4,13,3,11,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,11,13,10] [[5,2,6,11,15,2,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode1041 rfl)

private theorem checkedNode1043 :
    Dead 1 [1,5,11,7,8,10,8,8,16] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,10,8,8,16] []
    (by decide +kernel) rfl

private theorem checkedNode1044 :
    Dead 2 [2,11,2,15,17,0,17,17,12] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,0,17,17,12] [[1,5,11,7,8,10,8,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1043 rfl)

private theorem checkedNode1045 :
    Dead 3 [5,2,6,11,15,2,15,16,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,2,15,16,5] [[2,11,2,15,17,0,17,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode1044 rfl)

private theorem checkedNode1046 :
    Dead 4 [10,4,13,3,11,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,6,11,13,11] [[5,2,6,11,15,2,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode1045 rfl)

private theorem checkedNode1047 :
    Dead 1 [1,5,11,7,8,11,9,15,0] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,15,0] []
    (by decide +kernel) rfl

private theorem checkedNode1048 :
    Dead 2 [2,11,2,15,17,3,0,11,2] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,11,2] [[1,5,11,7,8,11,9,15,0]]
    (by decide +kernel) (dead_all_cons checkedNode1047 rfl)

private theorem checkedNode1049 :
    Dead 3 [5,2,6,11,15,7,1,2,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,1,2,5] [[2,11,2,15,17,3,0,11,2]]
    (by decide +kernel) (dead_all_cons checkedNode1048 rfl)

private theorem checkedNode1050 :
    Dead 4 [10,4,13,3,11,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,4,10] [[5,2,6,11,15,7,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1049 rfl)

private theorem checkedNode1051 :
    Dead 4 [10,4,13,3,11,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,4,11] [[5,2,6,11,15,7,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1049 rfl)

private theorem checkedNode1052 :
    Dead 1 [1,5,11,7,8,11,9,16,11] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,16,11] []
    (by decide +kernel) rfl

private theorem checkedNode1053 :
    Dead 2 [2,11,2,15,17,3,0,14,4] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,14,4] [[1,5,11,7,8,11,9,16,11]]
    (by decide +kernel) (dead_all_cons checkedNode1052 rfl)

private theorem checkedNode1054 :
    Dead 3 [5,2,6,11,15,7,1,8,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,1,8,10] [[2,11,2,15,17,3,0,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1053 rfl)

private theorem checkedNode1055 :
    Dead 4 [10,4,13,3,11,15,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,17,1] [[5,2,6,11,15,7,1,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode1054 rfl)

private theorem checkedNode1056 :
    Dead 1 [1,5,11,7,8,11,9,16,12] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,16,12] []
    (by decide +kernel) rfl

private theorem checkedNode1057 :
    Dead 2 [2,11,2,15,17,3,0,14,5] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,14,5] [[1,5,11,7,8,11,9,16,12]]
    (by decide +kernel) (dead_all_cons checkedNode1056 rfl)

private theorem checkedNode1058 :
    Dead 3 [5,2,6,11,15,7,1,8,11] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,1,8,11] [[2,11,2,15,17,3,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1057 rfl)

private theorem checkedNode1059 :
    Dead 4 [10,4,13,3,11,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,17,2] [[5,2,6,11,15,7,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1058 rfl)

private theorem checkedNode1060 :
    Dead 4 [10,4,13,3,11,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,17,3] [[5,2,6,11,15,7,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1058 rfl)

private theorem checkedNode1061 :
    Dead 1 [1,5,11,7,8,11,9,16,13] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,16,13] []
    (by decide +kernel) rfl

private theorem checkedNode1062 :
    Dead 2 [2,11,2,15,17,3,0,14,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,14,7] [[1,5,11,7,8,11,9,16,13]]
    (by decide +kernel) (dead_all_cons checkedNode1061 rfl)

private theorem checkedNode1063 :
    Dead 3 [5,2,6,11,15,7,1,8,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,1,8,15] [[2,11,2,15,17,3,0,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1062 rfl)

private theorem checkedNode1064 :
    Dead 4 [10,4,13,3,11,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,17,10] [[5,2,6,11,15,7,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1063 rfl)

private theorem checkedNode1065 :
    Dead 4 [10,4,13,3,11,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,17,11] [[5,2,6,11,15,7,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1063 rfl)

private theorem checkedNode1066 :
    Dead 3 [5,2,6,11,15,7,1,8,16] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,1,8,16] [[2,11,2,15,17,3,0,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1062 rfl)

private theorem checkedNode1067 :
    Dead 4 [10,4,13,3,11,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,17,12] [[5,2,6,11,15,7,1,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1066 rfl)

private theorem checkedNode1068 :
    Dead 1 [1,5,11,7,8,11,9,14,4] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,14,4] []
    (by decide +kernel) rfl

private theorem checkedNode1069 :
    Dead 2 [2,11,2,15,17,3,0,9,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,9,10] [[1,5,11,7,8,11,9,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1068 rfl)

private theorem checkedNode1070 :
    Dead 1 [1,5,11,7,8,11,9,16,14] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode1071 :
    Dead 2 [2,11,2,15,17,3,0,14,10] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,14,10] [[1,5,11,7,8,11,9,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1070 rfl)

private theorem checkedNode1072 :
    Dead 3 [5,2,6,11,15,7,1,9,1] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,1,9,1] [[2,11,2,15,17,3,0,9,10],[2,11,2,15,17,3,0,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1069 (dead_all_cons checkedNode1071 rfl))

private theorem checkedNode1073 :
    Dead 4 [10,4,13,3,11,15,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,18,3] [[5,2,6,11,15,7,1,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1072 rfl)

private theorem checkedNode1074 :
    Dead 1 [1,5,11,7,8,11,9,14,5] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,14,5] []
    (by decide +kernel) rfl

private theorem checkedNode1075 :
    Dead 2 [2,11,2,15,17,3,0,9,11] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,9,11] [[1,5,11,7,8,11,9,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1074 rfl)

private theorem checkedNode1076 :
    Dead 3 [5,2,6,11,15,7,1,9,2] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,1,9,2] [[2,11,2,15,17,3,0,9,11],[2,11,2,15,17,3,0,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1075 (dead_all_cons checkedNode1071 rfl))

private theorem checkedNode1077 :
    Dead 4 [10,4,13,3,11,15,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,18,4] [[5,2,6,11,15,7,1,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1076 rfl)

private theorem checkedNode1078 :
    Dead 1 [1,5,11,7,8,11,9,14,6] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,14,6] []
    (by decide +kernel) rfl

private theorem checkedNode1079 :
    Dead 2 [2,11,2,15,17,3,0,9,13] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,9,13] [[1,5,11,7,8,11,9,14,6]]
    (by decide +kernel) (dead_all_cons checkedNode1078 rfl)

private theorem checkedNode1080 :
    Dead 1 [1,5,11,7,8,11,9,16,15] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,9,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode1081 :
    Dead 2 [2,11,2,15,17,3,0,14,12] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,0,14,12] [[1,5,11,7,8,11,9,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1080 rfl)

private theorem checkedNode1082 :
    Dead 3 [5,2,6,11,15,7,1,9,6] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,1,9,6] [[2,11,2,15,17,3,0,9,13],[2,11,2,15,17,3,0,14,12]]
    (by decide +kernel) (dead_all_cons checkedNode1079 (dead_all_cons checkedNode1081 rfl))

private theorem checkedNode1083 :
    Dead 4 [10,4,13,3,11,15,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,18,12] [[5,2,6,11,15,7,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1082 rfl)

private theorem checkedNode1084 :
    Dead 4 [10,4,13,3,11,15,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,2,18,13] [[5,2,6,11,15,7,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1082 rfl)

private theorem checkedNode1085 :
    Dead 1 [1,5,11,7,8,11,10,17,10] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,10,17,10] []
    (by decide +kernel) rfl

private theorem checkedNode1086 :
    Dead 2 [2,11,2,15,17,3,2,16,1] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,2,16,1] [[1,5,11,7,8,11,10,17,10]]
    (by decide +kernel) (dead_all_cons checkedNode1085 rfl)

private theorem checkedNode1087 :
    Dead 3 [5,2,6,11,15,7,5,12,4] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,5,12,4] [[2,11,2,15,17,3,2,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode1086 rfl)

private theorem checkedNode1088 :
    Dead 4 [10,4,13,3,11,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,4,10] [[5,2,6,11,15,7,5,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode1087 rfl)

private theorem checkedNode1089 :
    Dead 2 [2,11,2,15,17,3,2,16,2] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,2,16,2] [[1,5,11,7,8,11,10,17,10]]
    (by decide +kernel) (dead_all_cons checkedNode1085 rfl)

private theorem checkedNode1090 :
    Dead 3 [5,2,6,11,15,7,5,12,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,5,12,5] [[2,11,2,15,17,3,2,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode1089 rfl)

private theorem checkedNode1091 :
    Dead 4 [10,4,13,3,11,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,4,11] [[5,2,6,11,15,7,5,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode1090 rfl)

private theorem checkedNode1092 :
    Dead 1 [1,5,11,7,8,11,10,18,0] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,10,18,0] []
    (by decide +kernel) rfl

private theorem checkedNode1093 :
    Dead 2 [2,11,2,15,17,3,2,17,1] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,2,17,1] [[1,5,11,7,8,11,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode1092 rfl)

private theorem checkedNode1094 :
    Dead 3 [5,2,6,11,15,7,5,14,4] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,5,14,4] [[2,11,2,15,17,3,2,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode1093 rfl)

private theorem checkedNode1095 :
    Dead 4 [10,4,13,3,11,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,8,10] [[5,2,6,11,15,7,5,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1094 rfl)

private theorem checkedNode1096 :
    Dead 2 [2,11,2,15,17,3,2,17,2] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,2,17,2] [[1,5,11,7,8,11,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode1092 rfl)

private theorem checkedNode1097 :
    Dead 3 [5,2,6,11,15,7,5,14,5] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,5,14,5] [[2,11,2,15,17,3,2,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode1096 rfl)

private theorem checkedNode1098 :
    Dead 4 [10,4,13,3,11,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,8,11] [[5,2,6,11,15,7,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1097 rfl)

private theorem checkedNode1099 :
    Dead 4 [10,4,13,3,11,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,8,12] [[5,2,6,11,15,7,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1097 rfl)

private theorem checkedNode1100 :
    Dead 1 [1,5,11,7,8,11,10,18,11] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,10,18,11] []
    (by decide +kernel) rfl

private theorem checkedNode1101 :
    Dead 2 [2,11,2,15,17,3,2,18,4] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,2,18,4] [[1,5,11,7,8,11,10,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode1100 rfl)

private theorem checkedNode1102 :
    Dead 3 [5,2,6,11,15,7,5,16,10] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,5,16,10] [[2,11,2,15,17,3,2,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode1101 rfl)

private theorem checkedNode1103 :
    Dead 4 [10,4,13,3,11,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,13,1] [[5,2,6,11,15,7,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode1102 rfl)

private theorem checkedNode1104 :
    Dead 4 [10,4,13,3,11,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,13,2] [[5,2,6,11,15,7,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode1102 rfl)

private theorem checkedNode1105 :
    Dead 1 [1,5,11,7,8,11,10,18,12] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,10,18,12] []
    (by decide +kernel) rfl

private theorem checkedNode1106 :
    Dead 2 [2,11,2,15,17,3,2,18,6] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,2,18,6] [[1,5,11,7,8,11,10,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode1105 rfl)

private theorem checkedNode1107 :
    Dead 3 [5,2,6,11,15,7,5,16,14] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,5,16,14] [[2,11,2,15,17,3,2,18,6]]
    (by decide +kernel) (dead_all_cons checkedNode1106 rfl)

private theorem checkedNode1108 :
    Dead 4 [10,4,13,3,11,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,13,10] [[5,2,6,11,15,7,5,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1107 rfl)

private theorem checkedNode1109 :
    Dead 1 [1,5,11,7,8,11,10,18,13] = true :=
  dead_succ_of_cover 0 [1,5,11,7,8,11,10,18,13] []
    (by decide +kernel) rfl

private theorem checkedNode1110 :
    Dead 2 [2,11,2,15,17,3,2,18,7] = true :=
  dead_succ_of_cover 1 [2,11,2,15,17,3,2,18,7] [[1,5,11,7,8,11,10,18,13]]
    (by decide +kernel) (dead_all_cons checkedNode1109 rfl)

private theorem checkedNode1111 :
    Dead 3 [5,2,6,11,15,7,5,16,15] = true :=
  dead_succ_of_cover 2 [5,2,6,11,15,7,5,16,15] [[2,11,2,15,17,3,2,18,7]]
    (by decide +kernel) (dead_all_cons checkedNode1110 rfl)

private theorem checkedNode1112 :
    Dead 4 [10,4,13,3,11,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,13,3,11,15,11,13,11] [[5,2,6,11,15,7,5,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1111 rfl)

private theorem checkedNode1113 :
    Dead 1 [1,5,11,8,11,0,5,5,15] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,5,5,15] []
    (by decide +kernel) rfl

private theorem checkedNode1114 :
    Dead 2 [2,11,2,18,2,1,10,11,10] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,10,11,10] [[1,5,11,8,11,0,5,5,15]]
    (by decide +kernel) (dead_all_cons checkedNode1113 rfl)

private theorem checkedNode1115 :
    Dead 3 [5,2,6,16,5,3,1,4,1] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,4,1] [[2,11,2,18,2,1,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1114 rfl)

private theorem checkedNode1116 :
    Dead 4 [10,4,13,12,11,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,8,2] [[5,2,6,16,5,3,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1115 rfl)

private theorem checkedNode1117 :
    Dead 4 [10,4,13,12,11,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,8,3] [[5,2,6,16,5,3,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1115 rfl)

private theorem checkedNode1118 :
    Dead 1 [1,5,11,8,11,0,5,5,16] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,5,5,16] []
    (by decide +kernel) rfl

private theorem checkedNode1119 :
    Dead 2 [2,11,2,18,2,1,10,11,12] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,10,11,12] [[1,5,11,8,11,0,5,5,16]]
    (by decide +kernel) (dead_all_cons checkedNode1118 rfl)

private theorem checkedNode1120 :
    Dead 3 [5,2,6,16,5,3,1,4,5] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,4,5] [[2,11,2,18,2,1,10,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode1119 rfl)

private theorem checkedNode1121 :
    Dead 4 [10,4,13,12,11,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,8,10] [[5,2,6,16,5,3,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1120 rfl)

private theorem checkedNode1122 :
    Dead 4 [10,4,13,12,11,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,8,11] [[5,2,6,16,5,3,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1120 rfl)

private theorem checkedNode1123 :
    Dead 3 [5,2,6,16,5,3,1,4,6] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,4,6] [[2,11,2,18,2,1,10,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode1119 rfl)

private theorem checkedNode1124 :
    Dead 4 [10,4,13,12,11,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,8,12] [[5,2,6,16,5,3,1,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode1123 rfl)

private theorem checkedNode1125 :
    Dead 1 [1,5,11,8,11,0,5,5,17] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,5,5,17] []
    (by decide +kernel) rfl

private theorem checkedNode1126 :
    Dead 2 [2,11,2,18,2,1,10,11,15] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,10,11,15] [[1,5,11,8,11,0,5,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode1125 rfl)

private theorem checkedNode1127 :
    Dead 3 [5,2,6,16,5,3,1,4,11] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,4,11] [[2,11,2,18,2,1,10,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode1126 rfl)

private theorem checkedNode1128 :
    Dead 4 [10,4,13,12,11,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,9,3] [[5,2,6,16,5,3,1,4,11]]
    (by decide +kernel) (dead_all_cons checkedNode1127 rfl)

private theorem checkedNode1129 :
    Dead 3 [5,2,6,16,5,3,1,4,12] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,4,12] [[2,11,2,18,2,1,10,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode1126 rfl)

private theorem checkedNode1130 :
    Dead 4 [10,4,13,12,11,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,9,4] [[5,2,6,16,5,3,1,4,12]]
    (by decide +kernel) (dead_all_cons checkedNode1129 rfl)

private theorem checkedNode1131 :
    Dead 1 [1,5,11,8,11,0,5,6,17] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,5,6,17] []
    (by decide +kernel) rfl

private theorem checkedNode1132 :
    Dead 2 [2,11,2,18,2,1,10,13,14] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,10,13,14] [[1,5,11,8,11,0,5,6,17]]
    (by decide +kernel) (dead_all_cons checkedNode1131 rfl)

private theorem checkedNode1133 :
    Dead 3 [5,2,6,16,5,3,1,8,10] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,8,10] [[2,11,2,18,2,1,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode1132 rfl)

private theorem checkedNode1134 :
    Dead 4 [10,4,13,12,11,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,17,1] [[5,2,6,16,5,3,1,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode1133 rfl)

private theorem checkedNode1135 :
    Dead 2 [2,11,2,18,2,1,10,13,15] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,10,13,15] [[1,5,11,8,11,0,5,6,17]]
    (by decide +kernel) (dead_all_cons checkedNode1131 rfl)

private theorem checkedNode1136 :
    Dead 3 [5,2,6,16,5,3,1,8,11] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,8,11] [[2,11,2,18,2,1,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1135 rfl)

private theorem checkedNode1137 :
    Dead 4 [10,4,13,12,11,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,17,2] [[5,2,6,16,5,3,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1136 rfl)

private theorem checkedNode1138 :
    Dead 4 [10,4,13,12,11,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,17,3] [[5,2,6,16,5,3,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1136 rfl)

private theorem checkedNode1139 :
    Dead 1 [1,5,11,8,11,0,5,6,18] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,5,6,18] []
    (by decide +kernel) rfl

private theorem checkedNode1140 :
    Dead 2 [2,11,2,18,2,1,10,13,17] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,10,13,17] [[1,5,11,8,11,0,5,6,18]]
    (by decide +kernel) (dead_all_cons checkedNode1139 rfl)

private theorem checkedNode1141 :
    Dead 3 [5,2,6,16,5,3,1,8,15] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,8,15] [[2,11,2,18,2,1,10,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode1140 rfl)

private theorem checkedNode1142 :
    Dead 4 [10,4,13,12,11,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,17,10] [[5,2,6,16,5,3,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1141 rfl)

private theorem checkedNode1143 :
    Dead 4 [10,4,13,12,11,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,17,11] [[5,2,6,16,5,3,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1141 rfl)

private theorem checkedNode1144 :
    Dead 3 [5,2,6,16,5,3,1,8,16] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,8,16] [[2,11,2,18,2,1,10,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode1140 rfl)

private theorem checkedNode1145 :
    Dead 4 [10,4,13,12,11,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,17,12] [[5,2,6,16,5,3,1,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1144 rfl)

private theorem checkedNode1146 :
    Dead 1 [1,5,11,8,11,0,5,7,0] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,5,7,0] []
    (by decide +kernel) rfl

private theorem checkedNode1147 :
    Dead 2 [2,11,2,18,2,1,10,14,0] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,10,14,0] [[1,5,11,8,11,0,5,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode1146 rfl)

private theorem checkedNode1148 :
    Dead 3 [5,2,6,16,5,3,1,9,1] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,9,1] [[2,11,2,18,2,1,10,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode1147 rfl)

private theorem checkedNode1149 :
    Dead 4 [10,4,13,12,11,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,18,3] [[5,2,6,16,5,3,1,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1148 rfl)

private theorem checkedNode1150 :
    Dead 3 [5,2,6,16,5,3,1,9,2] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,9,2] [[2,11,2,18,2,1,10,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode1147 rfl)

private theorem checkedNode1151 :
    Dead 4 [10,4,13,12,11,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,18,4] [[5,2,6,16,5,3,1,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1150 rfl)

private theorem checkedNode1152 :
    Dead 1 [1,5,11,8,11,0,5,7,1] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,5,7,1] []
    (by decide +kernel) rfl

private theorem checkedNode1153 :
    Dead 2 [2,11,2,18,2,1,10,14,2] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,10,14,2] [[1,5,11,8,11,0,5,7,1]]
    (by decide +kernel) (dead_all_cons checkedNode1152 rfl)

private theorem checkedNode1154 :
    Dead 3 [5,2,6,16,5,3,1,9,6] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,1,9,6] [[2,11,2,18,2,1,10,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode1153 rfl)

private theorem checkedNode1155 :
    Dead 4 [10,4,13,12,11,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,18,12] [[5,2,6,16,5,3,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1154 rfl)

private theorem checkedNode1156 :
    Dead 4 [10,4,13,12,11,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,2,18,13] [[5,2,6,16,5,3,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1154 rfl)

private theorem checkedNode1157 :
    Dead 1 [1,5,11,8,11,0,6,8,17] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,6,8,17] []
    (by decide +kernel) rfl

private theorem checkedNode1158 :
    Dead 2 [2,11,2,18,2,1,12,17,14] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,12,17,14] [[1,5,11,8,11,0,6,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode1157 rfl)

private theorem checkedNode1159 :
    Dead 3 [5,2,6,16,5,3,5,16,10] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,5,16,10] [[2,11,2,18,2,1,12,17,14]]
    (by decide +kernel) (dead_all_cons checkedNode1158 rfl)

private theorem checkedNode1160 :
    Dead 4 [10,4,13,12,11,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,11,13,1] [[5,2,6,16,5,3,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode1159 rfl)

private theorem checkedNode1161 :
    Dead 4 [10,4,13,12,11,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,11,13,2] [[5,2,6,16,5,3,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode1159 rfl)

private theorem checkedNode1162 :
    Dead 1 [1,5,11,8,11,0,6,8,18] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,0,6,8,18] []
    (by decide +kernel) rfl

private theorem checkedNode1163 :
    Dead 2 [2,11,2,18,2,1,12,17,16] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,12,17,16] [[1,5,11,8,11,0,6,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode1162 rfl)

private theorem checkedNode1164 :
    Dead 3 [5,2,6,16,5,3,5,16,14] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,5,16,14] [[2,11,2,18,2,1,12,17,16]]
    (by decide +kernel) (dead_all_cons checkedNode1163 rfl)

private theorem checkedNode1165 :
    Dead 4 [10,4,13,12,11,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,11,13,10] [[5,2,6,16,5,3,5,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1164 rfl)

private theorem checkedNode1166 :
    Dead 2 [2,11,2,18,2,1,12,17,17] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,1,12,17,17] [[1,5,11,8,11,0,6,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode1162 rfl)

private theorem checkedNode1167 :
    Dead 3 [5,2,6,16,5,3,5,16,15] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,3,5,16,15] [[2,11,2,18,2,1,12,17,17]]
    (by decide +kernel) (dead_all_cons checkedNode1166 rfl)

private theorem checkedNode1168 :
    Dead 4 [10,4,13,12,11,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,6,11,13,11] [[5,2,6,16,5,3,5,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1167 rfl)

private theorem checkedNode1169 :
    Dead 1 [1,5,11,8,11,1,7,15,11] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,15,11] []
    (by decide +kernel) rfl

private theorem checkedNode1170 :
    Dead 2 [2,11,2,18,2,3,15,11,4] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,11,4] [[1,5,11,8,11,1,7,15,11]]
    (by decide +kernel) (dead_all_cons checkedNode1169 rfl)

private theorem checkedNode1171 :
    Dead 3 [5,2,6,16,5,7,11,3,10] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,3,10] [[2,11,2,18,2,3,15,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode1170 rfl)

private theorem checkedNode1172 :
    Dead 4 [10,4,13,12,11,15,2,8,1] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,8,1] [[5,2,6,16,5,7,11,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode1171 rfl)

private theorem checkedNode1173 :
    Dead 1 [1,5,11,8,11,1,7,15,12] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,15,12] []
    (by decide +kernel) rfl

private theorem checkedNode1174 :
    Dead 2 [2,11,2,18,2,3,15,11,5] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,11,5] [[1,5,11,8,11,1,7,15,12]]
    (by decide +kernel) (dead_all_cons checkedNode1173 rfl)

private theorem checkedNode1175 :
    Dead 3 [5,2,6,16,5,7,11,3,11] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,3,11] [[2,11,2,18,2,3,15,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode1174 rfl)

private theorem checkedNode1176 :
    Dead 4 [10,4,13,12,11,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,8,2] [[5,2,6,16,5,7,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1175 rfl)

private theorem checkedNode1177 :
    Dead 4 [10,4,13,12,11,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,8,3] [[5,2,6,16,5,7,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1175 rfl)

private theorem checkedNode1178 :
    Dead 1 [1,5,11,8,11,1,7,15,13] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,15,13] []
    (by decide +kernel) rfl

private theorem checkedNode1179 :
    Dead 2 [2,11,2,18,2,3,15,11,7] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,11,7] [[1,5,11,8,11,1,7,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode1178 rfl)

private theorem checkedNode1180 :
    Dead 3 [5,2,6,16,5,7,11,3,15] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,3,15] [[2,11,2,18,2,3,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode1179 rfl)

private theorem checkedNode1181 :
    Dead 4 [10,4,13,12,11,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,8,10] [[5,2,6,16,5,7,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode1180 rfl)

private theorem checkedNode1182 :
    Dead 4 [10,4,13,12,11,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,8,11] [[5,2,6,16,5,7,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode1180 rfl)

private theorem checkedNode1183 :
    Dead 3 [5,2,6,16,5,7,11,3,16] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,3,16] [[2,11,2,18,2,3,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode1179 rfl)

private theorem checkedNode1184 :
    Dead 4 [10,4,13,12,11,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,8,12] [[5,2,6,16,5,7,11,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode1183 rfl)

private theorem checkedNode1185 :
    Dead 1 [1,5,11,8,11,1,7,15,14] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,15,14] []
    (by decide +kernel) rfl

private theorem checkedNode1186 :
    Dead 2 [2,11,2,18,2,3,15,11,10] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,11,10] [[1,5,11,8,11,1,7,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode1185 rfl)

private theorem checkedNode1187 :
    Dead 3 [5,2,6,16,5,7,11,4,1] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,4,1] [[2,11,2,18,2,3,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1186 rfl)

private theorem checkedNode1188 :
    Dead 2 [2,11,2,18,2,3,15,14,0] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,14,0] []
    (by decide +kernel) rfl

private theorem checkedNode1189 :
    Dead 3 [5,2,6,16,5,7,11,9,1] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,9,1] [[2,11,2,18,2,3,15,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode1188 rfl)

private theorem checkedNode1190 :
    Dead 4 [10,4,13,12,11,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,9,3] [[5,2,6,16,5,7,11,4,1],[5,2,6,16,5,7,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1187 (dead_all_cons checkedNode1189 rfl))

private theorem checkedNode1191 :
    Dead 3 [5,2,6,16,5,7,11,4,2] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,4,2] [[2,11,2,18,2,3,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1186 rfl)

private theorem checkedNode1192 :
    Dead 4 [10,4,13,12,11,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,9,4] [[5,2,6,16,5,7,11,4,2],[5,2,6,16,5,7,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1191 (dead_all_cons checkedNode1189 rfl))

private theorem checkedNode1193 :
    Dead 1 [1,5,11,8,11,1,7,16,4] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,16,4] []
    (by decide +kernel) rfl

private theorem checkedNode1194 :
    Dead 1 [1,5,11,8,11,1,7,16,9] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,16,9] []
    (by decide +kernel) rfl

private theorem checkedNode1195 :
    Dead 2 [2,11,2,18,2,3,15,12,9] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,12,9] [[1,5,11,8,11,1,7,16,4],[1,5,11,8,11,1,7,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode1193 (dead_all_cons checkedNode1194 rfl))

private theorem checkedNode1196 :
    Dead 3 [5,2,6,16,5,7,11,6,0] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,6,0] [[2,11,2,18,2,3,15,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode1195 rfl)

private theorem checkedNode1197 :
    Dead 4 [10,4,13,12,11,15,2,13,1] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,13,1] [[5,2,6,16,5,7,11,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode1196 rfl)

private theorem checkedNode1198 :
    Dead 2 [2,11,2,18,2,3,15,12,10] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,12,10] [[1,5,11,8,11,1,7,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode1193 rfl)

private theorem checkedNode1199 :
    Dead 3 [5,2,6,16,5,7,11,6,1] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,6,1] [[2,11,2,18,2,3,15,12,10]]
    (by decide +kernel) (dead_all_cons checkedNode1198 rfl)

private theorem checkedNode1200 :
    Dead 4 [10,4,13,12,11,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,13,2] [[5,2,6,16,5,7,11,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode1199 rfl)

private theorem checkedNode1201 :
    Dead 1 [1,5,11,8,11,1,7,16,5] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,16,5] []
    (by decide +kernel) rfl

private theorem checkedNode1202 :
    Dead 2 [2,11,2,18,2,3,15,12,12] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,12,12] [[1,5,11,8,11,1,7,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode1201 rfl)

private theorem checkedNode1203 :
    Dead 3 [5,2,6,16,5,7,11,6,5] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,6,5] [[2,11,2,18,2,3,15,12,12]]
    (by decide +kernel) (dead_all_cons checkedNode1202 rfl)

private theorem checkedNode1204 :
    Dead 4 [10,4,13,12,11,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,13,10] [[5,2,6,16,5,7,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1203 rfl)

private theorem checkedNode1205 :
    Dead 4 [10,4,13,12,11,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,13,11] [[5,2,6,16,5,7,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1203 rfl)

private theorem checkedNode1206 :
    Dead 1 [1,5,11,8,11,1,7,16,14] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode1207 :
    Dead 2 [2,11,2,18,2,3,15,13,9] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,13,9] [[1,5,11,8,11,1,7,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1206 rfl)

private theorem checkedNode1208 :
    Dead 3 [5,2,6,16,5,7,11,8,0] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,8,0] [[2,11,2,18,2,3,15,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode1207 rfl)

private theorem checkedNode1209 :
    Dead 4 [10,4,13,12,11,15,2,17,1] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,17,1] [[5,2,6,16,5,7,11,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode1208 rfl)

private theorem checkedNode1210 :
    Dead 2 [2,11,2,18,2,3,15,13,10] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,13,10] [[1,5,11,8,11,1,7,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1206 rfl)

private theorem checkedNode1211 :
    Dead 3 [5,2,6,16,5,7,11,8,1] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,8,1] [[2,11,2,18,2,3,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1210 rfl)

private theorem checkedNode1212 :
    Dead 4 [10,4,13,12,11,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,17,2] [[5,2,6,16,5,7,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1211 rfl)

private theorem checkedNode1213 :
    Dead 4 [10,4,13,12,11,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,17,3] [[5,2,6,16,5,7,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1211 rfl)

private theorem checkedNode1214 :
    Dead 1 [1,5,11,8,11,1,7,16,15] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode1215 :
    Dead 2 [2,11,2,18,2,3,15,13,12] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,13,12] [[1,5,11,8,11,1,7,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1214 rfl)

private theorem checkedNode1216 :
    Dead 3 [5,2,6,16,5,7,11,8,5] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,8,5] [[2,11,2,18,2,3,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode1215 rfl)

private theorem checkedNode1217 :
    Dead 4 [10,4,13,12,11,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,17,10] [[5,2,6,16,5,7,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1216 rfl)

private theorem checkedNode1218 :
    Dead 4 [10,4,13,12,11,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,17,11] [[5,2,6,16,5,7,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1216 rfl)

private theorem checkedNode1219 :
    Dead 3 [5,2,6,16,5,7,11,8,6] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,8,6] [[2,11,2,18,2,3,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode1215 rfl)

private theorem checkedNode1220 :
    Dead 4 [10,4,13,12,11,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,17,12] [[5,2,6,16,5,7,11,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode1219 rfl)

private theorem checkedNode1221 :
    Dead 1 [1,5,11,8,11,1,7,16,17] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,16,17] []
    (by decide +kernel) rfl

private theorem checkedNode1222 :
    Dead 2 [2,11,2,18,2,3,15,13,15] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,13,15] [[1,5,11,8,11,1,7,16,17]]
    (by decide +kernel) (dead_all_cons checkedNode1221 rfl)

private theorem checkedNode1223 :
    Dead 3 [5,2,6,16,5,7,11,8,11] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,8,11] [[2,11,2,18,2,3,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1222 rfl)

private theorem checkedNode1224 :
    Dead 4 [10,4,13,12,11,15,2,18,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,18,3] [[5,2,6,16,5,7,11,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1223 rfl)

private theorem checkedNode1225 :
    Dead 3 [5,2,6,16,5,7,11,8,12] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,8,12] [[2,11,2,18,2,3,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1222 rfl)

private theorem checkedNode1226 :
    Dead 4 [10,4,13,12,11,15,2,18,4] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,18,4] [[5,2,6,16,5,7,11,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode1225 rfl)

private theorem checkedNode1227 :
    Dead 1 [1,5,11,8,11,1,7,16,18] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,7,16,18] []
    (by decide +kernel) rfl

private theorem checkedNode1228 :
    Dead 2 [2,11,2,18,2,3,15,13,17] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,15,13,17] [[1,5,11,8,11,1,7,16,18]]
    (by decide +kernel) (dead_all_cons checkedNode1227 rfl)

private theorem checkedNode1229 :
    Dead 3 [5,2,6,16,5,7,11,8,16] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,11,8,16] [[2,11,2,18,2,3,15,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode1228 rfl)

private theorem checkedNode1230 :
    Dead 4 [10,4,13,12,11,15,2,18,12] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,18,12] [[5,2,6,16,5,7,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1229 rfl)

private theorem checkedNode1231 :
    Dead 4 [10,4,13,12,11,15,2,18,13] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,2,18,13] [[5,2,6,16,5,7,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1229 rfl)

private theorem checkedNode1232 :
    Dead 1 [1,5,11,8,11,1,8,18,1] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,8,18,1] []
    (by decide +kernel) rfl

private theorem checkedNode1233 :
    Dead 2 [2,11,2,18,2,3,17,16,4] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,17,16,4] [[1,5,11,8,11,1,8,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode1232 rfl)

private theorem checkedNode1234 :
    Dead 3 [5,2,6,16,5,7,15,13,10] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,15,13,10] [[2,11,2,18,2,3,17,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode1233 rfl)

private theorem checkedNode1235 :
    Dead 4 [10,4,13,12,11,15,11,8,1] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,11,8,1] [[5,2,6,16,5,7,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1234 rfl)

private theorem checkedNode1236 :
    Dead 4 [10,4,13,12,11,15,11,8,2] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,11,8,2] [[5,2,6,16,5,7,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1234 rfl)

private theorem checkedNode1237 :
    Dead 1 [1,5,11,8,11,1,8,18,2] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,8,18,2] []
    (by decide +kernel) rfl

private theorem checkedNode1238 :
    Dead 2 [2,11,2,18,2,3,17,16,5] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,17,16,5] [[1,5,11,8,11,1,8,18,2]]
    (by decide +kernel) (dead_all_cons checkedNode1237 rfl)

private theorem checkedNode1239 :
    Dead 3 [5,2,6,16,5,7,15,13,11] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,15,13,11] [[2,11,2,18,2,3,17,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode1238 rfl)

private theorem checkedNode1240 :
    Dead 4 [10,4,13,12,11,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,11,8,3] [[5,2,6,16,5,7,15,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode1239 rfl)

private theorem checkedNode1241 :
    Dead 1 [1,5,11,8,11,1,8,18,15] = true :=
  dead_succ_of_cover 0 [1,5,11,8,11,1,8,18,15] []
    (by decide +kernel) rfl

private theorem checkedNode1242 :
    Dead 2 [2,11,2,18,2,3,17,17,11] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,17,17,11] [[1,5,11,8,11,1,8,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode1241 rfl)

private theorem checkedNode1243 :
    Dead 3 [5,2,6,16,5,7,15,16,4] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,15,16,4] [[2,11,2,18,2,3,17,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode1242 rfl)

private theorem checkedNode1244 :
    Dead 4 [10,4,13,12,11,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,11,13,10] [[5,2,6,16,5,7,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode1243 rfl)

private theorem checkedNode1245 :
    Dead 2 [2,11,2,18,2,3,17,17,12] = true :=
  dead_succ_of_cover 1 [2,11,2,18,2,3,17,17,12] [[1,5,11,8,11,1,8,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode1241 rfl)

private theorem checkedNode1246 :
    Dead 3 [5,2,6,16,5,7,15,16,5] = true :=
  dead_succ_of_cover 2 [5,2,6,16,5,7,15,16,5] [[2,11,2,18,2,3,17,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode1245 rfl)

private theorem checkedNode1247 :
    Dead 4 [10,4,13,12,11,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,4,13,12,11,15,11,13,11] [[5,2,6,16,5,7,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode1246 rfl)

private theorem checkedNode1248 :
    Dead 1 [1,6,12,14,14,10,0,18,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,10,0,18,0] []
    (by decide +kernel) rfl

private theorem checkedNode1249 :
    Dead 2 [2,13,5,10,10,1,2,16,1] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,1,2,16,1] [[1,6,12,14,14,10,0,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode1248 rfl)

private theorem checkedNode1250 :
    Dead 3 [5,6,12,1,1,3,5,12,4] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,3,5,12,4] [[2,13,5,10,10,1,2,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode1249 rfl)

private theorem checkedNode1251 :
    Dead 4 [10,13,4,3,2,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,6,11,4,10] [[5,6,12,1,1,3,5,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode1250 rfl)

private theorem checkedNode1252 :
    Dead 2 [2,13,5,10,10,1,2,16,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,1,2,16,2] [[1,6,12,14,14,10,0,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode1248 rfl)

private theorem checkedNode1253 :
    Dead 3 [5,6,12,1,1,3,5,12,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,3,5,12,5] [[2,13,5,10,10,1,2,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode1252 rfl)

private theorem checkedNode1254 :
    Dead 4 [10,13,4,3,2,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,6,11,4,11] [[5,6,12,1,1,3,5,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode1253 rfl)

private theorem checkedNode1255 :
    Dead 1 [1,6,12,14,14,10,0,18,9] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,10,0,18,9] []
    (by decide +kernel) rfl

private theorem checkedNode1256 :
    Dead 2 [2,13,5,10,10,1,2,17,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,1,2,17,0] [[1,6,12,14,14,10,0,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode1255 rfl)

private theorem checkedNode1257 :
    Dead 3 [5,6,12,1,1,3,5,14,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,3,5,14,1] [[2,13,5,10,10,1,2,17,0]]
    (by decide +kernel) (dead_all_cons checkedNode1256 rfl)

private theorem checkedNode1258 :
    Dead 4 [10,13,4,3,2,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,6,11,8,3] [[5,6,12,1,1,3,5,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1257 rfl)

private theorem checkedNode1259 :
    Dead 1 [1,6,12,14,14,10,0,18,10] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,10,0,18,10] []
    (by decide +kernel) rfl

private theorem checkedNode1260 :
    Dead 2 [2,13,5,10,10,1,2,17,1] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,1,2,17,1] [[1,6,12,14,14,10,0,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode1259 rfl)

private theorem checkedNode1261 :
    Dead 3 [5,6,12,1,1,3,5,14,4] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,3,5,14,4] [[2,13,5,10,10,1,2,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode1260 rfl)

private theorem checkedNode1262 :
    Dead 4 [10,13,4,3,2,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,6,11,8,10] [[5,6,12,1,1,3,5,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1261 rfl)

private theorem checkedNode1263 :
    Dead 2 [2,13,5,10,10,1,2,17,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,1,2,17,2] [[1,6,12,14,14,10,0,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode1259 rfl)

private theorem checkedNode1264 :
    Dead 3 [5,6,12,1,1,3,5,14,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,3,5,14,5] [[2,13,5,10,10,1,2,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode1263 rfl)

private theorem checkedNode1265 :
    Dead 4 [10,13,4,3,2,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,6,11,8,11] [[5,6,12,1,1,3,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1264 rfl)

private theorem checkedNode1266 :
    Dead 4 [10,13,4,3,2,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,6,11,8,12] [[5,6,12,1,1,3,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1264 rfl)

private theorem checkedNode1267 :
    Dead 1 [1,6,12,14,14,11,2,5,7] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,5,7] []
    (by decide +kernel) rfl

private theorem checkedNode1268 :
    Dead 2 [2,13,5,10,10,3,5,10,14] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,10,14] [[1,6,12,14,14,11,2,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode1267 rfl)

private theorem checkedNode1269 :
    Dead 3 [5,6,12,1,1,7,11,1,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,1,10] [[2,13,5,10,10,3,5,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode1268 rfl)

private theorem checkedNode1270 :
    Dead 4 [10,13,4,3,2,15,2,4,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,4,1] [[5,6,12,1,1,7,11,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode1269 rfl)

private theorem checkedNode1271 :
    Dead 2 [2,13,5,10,10,3,5,10,15] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,10,15] [[1,6,12,14,14,11,2,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode1267 rfl)

private theorem checkedNode1272 :
    Dead 3 [5,6,12,1,1,7,11,1,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,1,11] [[2,13,5,10,10,3,5,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode1271 rfl)

private theorem checkedNode1273 :
    Dead 4 [10,13,4,3,2,15,2,4,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,4,2] [[5,6,12,1,1,7,11,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode1272 rfl)

private theorem checkedNode1274 :
    Dead 1 [1,6,12,14,14,11,2,5,8] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,5,8] []
    (by decide +kernel) rfl

private theorem checkedNode1275 :
    Dead 2 [2,13,5,10,10,3,5,10,17] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,10,17] [[1,6,12,14,14,11,2,5,8]]
    (by decide +kernel) (dead_all_cons checkedNode1274 rfl)

private theorem checkedNode1276 :
    Dead 3 [5,6,12,1,1,7,11,1,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,1,15] [[2,13,5,10,10,3,5,10,17]]
    (by decide +kernel) (dead_all_cons checkedNode1275 rfl)

private theorem checkedNode1277 :
    Dead 4 [10,13,4,3,2,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,4,10] [[5,6,12,1,1,7,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode1276 rfl)

private theorem checkedNode1278 :
    Dead 4 [10,13,4,3,2,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,4,11] [[5,6,12,1,1,7,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode1276 rfl)

private theorem checkedNode1279 :
    Dead 1 [1,6,12,14,14,11,2,5,17] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,5,17] []
    (by decide +kernel) rfl

private theorem checkedNode1280 :
    Dead 2 [2,13,5,10,10,3,5,11,14] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,11,14] [[1,6,12,14,14,11,2,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode1279 rfl)

private theorem checkedNode1281 :
    Dead 3 [5,6,12,1,1,7,11,3,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,3,10] [[2,13,5,10,10,3,5,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode1280 rfl)

private theorem checkedNode1282 :
    Dead 4 [10,13,4,3,2,15,2,8,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,8,1] [[5,6,12,1,1,7,11,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode1281 rfl)

private theorem checkedNode1283 :
    Dead 2 [2,13,5,10,10,3,5,11,15] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,11,15] [[1,6,12,14,14,11,2,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode1279 rfl)

private theorem checkedNode1284 :
    Dead 3 [5,6,12,1,1,7,11,3,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,3,11] [[2,13,5,10,10,3,5,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode1283 rfl)

private theorem checkedNode1285 :
    Dead 4 [10,13,4,3,2,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,8,2] [[5,6,12,1,1,7,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1284 rfl)

private theorem checkedNode1286 :
    Dead 4 [10,13,4,3,2,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,8,3] [[5,6,12,1,1,7,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1284 rfl)

private theorem checkedNode1287 :
    Dead 1 [1,6,12,14,14,11,2,5,18] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,5,18] []
    (by decide +kernel) rfl

private theorem checkedNode1288 :
    Dead 2 [2,13,5,10,10,3,5,11,17] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,11,17] [[1,6,12,14,14,11,2,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode1287 rfl)

private theorem checkedNode1289 :
    Dead 3 [5,6,12,1,1,7,11,3,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,3,15] [[2,13,5,10,10,3,5,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode1288 rfl)

private theorem checkedNode1290 :
    Dead 4 [10,13,4,3,2,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,8,10] [[5,6,12,1,1,7,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode1289 rfl)

private theorem checkedNode1291 :
    Dead 4 [10,13,4,3,2,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,8,11] [[5,6,12,1,1,7,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode1289 rfl)

private theorem checkedNode1292 :
    Dead 3 [5,6,12,1,1,7,11,3,16] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,3,16] [[2,13,5,10,10,3,5,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode1288 rfl)

private theorem checkedNode1293 :
    Dead 4 [10,13,4,3,2,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,8,12] [[5,6,12,1,1,7,11,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode1292 rfl)

private theorem checkedNode1294 :
    Dead 1 [1,6,12,14,14,11,2,6,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,6,0] []
    (by decide +kernel) rfl

private theorem checkedNode1295 :
    Dead 2 [2,13,5,10,10,3,5,12,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,12,0] [[1,6,12,14,14,11,2,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode1294 rfl)

private theorem checkedNode1296 :
    Dead 3 [5,6,12,1,1,7,11,4,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,4,1] [[2,13,5,10,10,3,5,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode1295 rfl)

private theorem checkedNode1297 :
    Dead 1 [1,6,12,14,14,11,2,4,15] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,4,15] []
    (by decide +kernel) rfl

private theorem checkedNode1298 :
    Dead 2 [2,13,5,10,10,3,5,9,10] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,9,10] [[1,6,12,14,14,11,2,4,15]]
    (by decide +kernel) (dead_all_cons checkedNode1297 rfl)

private theorem checkedNode1299 :
    Dead 1 [1,6,12,14,14,11,2,7,5] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,7,5] []
    (by decide +kernel) rfl

private theorem checkedNode1300 :
    Dead 2 [2,13,5,10,10,3,5,14,10] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,14,10] [[1,6,12,14,14,11,2,7,5]]
    (by decide +kernel) (dead_all_cons checkedNode1299 rfl)

private theorem checkedNode1301 :
    Dead 3 [5,6,12,1,1,7,11,9,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,9,1] [[2,13,5,10,10,3,5,9,10],[2,13,5,10,10,3,5,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1298 (dead_all_cons checkedNode1300 rfl))

private theorem checkedNode1302 :
    Dead 4 [10,13,4,3,2,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,9,3] [[5,6,12,1,1,7,11,4,1],[5,6,12,1,1,7,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1296 (dead_all_cons checkedNode1301 rfl))

private theorem checkedNode1303 :
    Dead 3 [5,6,12,1,1,7,11,4,2] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,4,2] [[2,13,5,10,10,3,5,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode1295 rfl)

private theorem checkedNode1304 :
    Dead 4 [10,13,4,3,2,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,9,4] [[5,6,12,1,1,7,11,4,2],[5,6,12,1,1,7,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1303 (dead_all_cons checkedNode1301 rfl))

private theorem checkedNode1305 :
    Dead 1 [1,6,12,14,14,11,2,6,10] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,6,10] []
    (by decide +kernel) rfl

private theorem checkedNode1306 :
    Dead 2 [2,13,5,10,10,3,5,13,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,13,0] [[1,6,12,14,14,11,2,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode1305 rfl)

private theorem checkedNode1307 :
    Dead 3 [5,6,12,1,1,7,11,6,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,6,1] [[2,13,5,10,10,3,5,13,0]]
    (by decide +kernel) (dead_all_cons checkedNode1306 rfl)

private theorem checkedNode1308 :
    Dead 4 [10,13,4,3,2,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,13,2] [[5,6,12,1,1,7,11,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode1307 rfl)

private theorem checkedNode1309 :
    Dead 1 [1,6,12,14,14,11,2,6,11] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,6,11] []
    (by decide +kernel) rfl

private theorem checkedNode1310 :
    Dead 2 [2,13,5,10,10,3,5,13,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,13,2] [[1,6,12,14,14,11,2,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode1309 rfl)

private theorem checkedNode1311 :
    Dead 3 [5,6,12,1,1,7,11,6,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,6,5] [[2,13,5,10,10,3,5,13,2]]
    (by decide +kernel) (dead_all_cons checkedNode1310 rfl)

private theorem checkedNode1312 :
    Dead 4 [10,13,4,3,2,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,13,10] [[5,6,12,1,1,7,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1311 rfl)

private theorem checkedNode1313 :
    Dead 4 [10,13,4,3,2,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,13,11] [[5,6,12,1,1,7,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1311 rfl)

private theorem checkedNode1314 :
    Dead 1 [1,6,12,14,14,11,2,7,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,7,0] []
    (by decide +kernel) rfl

private theorem checkedNode1315 :
    Dead 2 [2,13,5,10,10,3,5,14,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,14,0] [[1,6,12,14,14,11,2,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode1314 rfl)

private theorem checkedNode1316 :
    Dead 3 [5,6,12,1,1,7,11,8,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,8,1] [[2,13,5,10,10,3,5,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode1315 rfl)

private theorem checkedNode1317 :
    Dead 4 [10,13,4,3,2,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,17,2] [[5,6,12,1,1,7,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1316 rfl)

private theorem checkedNode1318 :
    Dead 4 [10,13,4,3,2,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,17,3] [[5,6,12,1,1,7,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1316 rfl)

private theorem checkedNode1319 :
    Dead 1 [1,6,12,14,14,11,2,7,1] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,7,1] []
    (by decide +kernel) rfl

private theorem checkedNode1320 :
    Dead 2 [2,13,5,10,10,3,5,14,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,14,2] [[1,6,12,14,14,11,2,7,1]]
    (by decide +kernel) (dead_all_cons checkedNode1319 rfl)

private theorem checkedNode1321 :
    Dead 3 [5,6,12,1,1,7,11,8,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,8,5] [[2,13,5,10,10,3,5,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode1320 rfl)

private theorem checkedNode1322 :
    Dead 4 [10,13,4,3,2,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,17,10] [[5,6,12,1,1,7,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1321 rfl)

private theorem checkedNode1323 :
    Dead 4 [10,13,4,3,2,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,17,11] [[5,6,12,1,1,7,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1321 rfl)

private theorem checkedNode1324 :
    Dead 3 [5,6,12,1,1,7,11,8,6] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,8,6] [[2,13,5,10,10,3,5,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode1320 rfl)

private theorem checkedNode1325 :
    Dead 4 [10,13,4,3,2,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,17,12] [[5,6,12,1,1,7,11,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode1324 rfl)

private theorem checkedNode1326 :
    Dead 1 [1,6,12,14,14,11,2,7,2] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,7,2] []
    (by decide +kernel) rfl

private theorem checkedNode1327 :
    Dead 2 [2,13,5,10,10,3,5,14,5] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,14,5] [[1,6,12,14,14,11,2,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode1326 rfl)

private theorem checkedNode1328 :
    Dead 3 [5,6,12,1,1,7,11,8,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,8,11] [[2,13,5,10,10,3,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1327 rfl)

private theorem checkedNode1329 :
    Dead 4 [10,13,4,3,2,15,2,18,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,18,3] [[5,6,12,1,1,7,11,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1328 rfl)

private theorem checkedNode1330 :
    Dead 3 [5,6,12,1,1,7,11,8,12] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,8,12] [[2,13,5,10,10,3,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1327 rfl)

private theorem checkedNode1331 :
    Dead 4 [10,13,4,3,2,15,2,18,4] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,18,4] [[5,6,12,1,1,7,11,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode1330 rfl)

private theorem checkedNode1332 :
    Dead 1 [1,6,12,14,14,11,2,7,3] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,2,7,3] []
    (by decide +kernel) rfl

private theorem checkedNode1333 :
    Dead 2 [2,13,5,10,10,3,5,14,7] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,5,14,7] [[1,6,12,14,14,11,2,7,3]]
    (by decide +kernel) (dead_all_cons checkedNode1332 rfl)

private theorem checkedNode1334 :
    Dead 3 [5,6,12,1,1,7,11,8,16] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,11,8,16] [[2,13,5,10,10,3,5,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1333 rfl)

private theorem checkedNode1335 :
    Dead 4 [10,13,4,3,2,15,2,18,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,18,12] [[5,6,12,1,1,7,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1334 rfl)

private theorem checkedNode1336 :
    Dead 4 [10,13,4,3,2,15,2,18,13] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,2,18,13] [[5,6,12,1,1,7,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1334 rfl)

private theorem checkedNode1337 :
    Dead 1 [1,6,12,14,14,11,3,7,17] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,3,7,17] []
    (by decide +kernel) rfl

private theorem checkedNode1338 :
    Dead 2 [2,13,5,10,10,3,7,15,14] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,15,14] [[1,6,12,14,14,11,3,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode1337 rfl)

private theorem checkedNode1339 :
    Dead 3 [5,6,12,1,1,7,15,11,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,11,10] [[2,13,5,10,10,3,7,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode1338 rfl)

private theorem checkedNode1340 :
    Dead 4 [10,13,4,3,2,15,11,4,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,4,1] [[5,6,12,1,1,7,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1339 rfl)

private theorem checkedNode1341 :
    Dead 4 [10,13,4,3,2,15,11,4,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,4,2] [[5,6,12,1,1,7,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1339 rfl)

private theorem checkedNode1342 :
    Dead 1 [1,6,12,14,14,11,3,7,18] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,3,7,18] []
    (by decide +kernel) rfl

private theorem checkedNode1343 :
    Dead 2 [2,13,5,10,10,3,7,15,16] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,15,16] [[1,6,12,14,14,11,3,7,18]]
    (by decide +kernel) (dead_all_cons checkedNode1342 rfl)

private theorem checkedNode1344 :
    Dead 3 [5,6,12,1,1,7,15,11,14] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,11,14] [[2,13,5,10,10,3,7,15,16]]
    (by decide +kernel) (dead_all_cons checkedNode1343 rfl)

private theorem checkedNode1345 :
    Dead 4 [10,13,4,3,2,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,4,10] [[5,6,12,1,1,7,15,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode1344 rfl)

private theorem checkedNode1346 :
    Dead 2 [2,13,5,10,10,3,7,15,17] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,15,17] [[1,6,12,14,14,11,3,7,18]]
    (by decide +kernel) (dead_all_cons checkedNode1342 rfl)

private theorem checkedNode1347 :
    Dead 3 [5,6,12,1,1,7,15,11,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,11,15] [[2,13,5,10,10,3,7,15,17]]
    (by decide +kernel) (dead_all_cons checkedNode1346 rfl)

private theorem checkedNode1348 :
    Dead 4 [10,13,4,3,2,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,4,11] [[5,6,12,1,1,7,15,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode1347 rfl)

private theorem checkedNode1349 :
    Dead 1 [1,6,12,14,14,11,3,8,7] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,3,8,7] []
    (by decide +kernel) rfl

private theorem checkedNode1350 :
    Dead 2 [2,13,5,10,10,3,7,16,14] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,16,14] [[1,6,12,14,14,11,3,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode1349 rfl)

private theorem checkedNode1351 :
    Dead 3 [5,6,12,1,1,7,15,13,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,13,10] [[2,13,5,10,10,3,7,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1350 rfl)

private theorem checkedNode1352 :
    Dead 4 [10,13,4,3,2,15,11,8,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,8,1] [[5,6,12,1,1,7,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1351 rfl)

private theorem checkedNode1353 :
    Dead 4 [10,13,4,3,2,15,11,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,8,2] [[5,6,12,1,1,7,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1351 rfl)

private theorem checkedNode1354 :
    Dead 2 [2,13,5,10,10,3,7,16,15] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,16,15] [[1,6,12,14,14,11,3,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode1349 rfl)

private theorem checkedNode1355 :
    Dead 3 [5,6,12,1,1,7,15,13,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,13,11] [[2,13,5,10,10,3,7,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1354 rfl)

private theorem checkedNode1356 :
    Dead 4 [10,13,4,3,2,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,8,3] [[5,6,12,1,1,7,15,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode1355 rfl)

private theorem checkedNode1357 :
    Dead 1 [1,6,12,14,14,11,3,8,8] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,3,8,8] []
    (by decide +kernel) rfl

private theorem checkedNode1358 :
    Dead 2 [2,13,5,10,10,3,7,16,16] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,16,16] [[1,6,12,14,14,11,3,8,8]]
    (by decide +kernel) (dead_all_cons checkedNode1357 rfl)

private theorem checkedNode1359 :
    Dead 3 [5,6,12,1,1,7,15,13,14] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,13,14] [[2,13,5,10,10,3,7,16,16]]
    (by decide +kernel) (dead_all_cons checkedNode1358 rfl)

private theorem checkedNode1360 :
    Dead 4 [10,13,4,3,2,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,8,10] [[5,6,12,1,1,7,15,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode1359 rfl)

private theorem checkedNode1361 :
    Dead 2 [2,13,5,10,10,3,7,16,17] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,16,17] [[1,6,12,14,14,11,3,8,8]]
    (by decide +kernel) (dead_all_cons checkedNode1357 rfl)

private theorem checkedNode1362 :
    Dead 3 [5,6,12,1,1,7,15,13,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,13,15] [[2,13,5,10,10,3,7,16,17]]
    (by decide +kernel) (dead_all_cons checkedNode1361 rfl)

private theorem checkedNode1363 :
    Dead 4 [10,13,4,3,2,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,8,11] [[5,6,12,1,1,7,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1362 rfl)

private theorem checkedNode1364 :
    Dead 4 [10,13,4,3,2,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,8,12] [[5,6,12,1,1,7,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1362 rfl)

private theorem checkedNode1365 :
    Dead 1 [1,6,12,14,14,11,3,9,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,3,9,0] []
    (by decide +kernel) rfl

private theorem checkedNode1366 :
    Dead 2 [2,13,5,10,10,3,7,18,1] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,18,1] [[1,6,12,14,14,11,3,9,0]]
    (by decide +kernel) (dead_all_cons checkedNode1365 rfl)

private theorem checkedNode1367 :
    Dead 3 [5,6,12,1,1,7,15,16,4] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,16,4] [[2,13,5,10,10,3,7,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode1366 rfl)

private theorem checkedNode1368 :
    Dead 4 [10,13,4,3,2,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,13,10] [[5,6,12,1,1,7,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode1367 rfl)

private theorem checkedNode1369 :
    Dead 1 [1,6,12,14,14,11,3,9,1] = true :=
  dead_succ_of_cover 0 [1,6,12,14,14,11,3,9,1] []
    (by decide +kernel) rfl

private theorem checkedNode1370 :
    Dead 2 [2,13,5,10,10,3,7,18,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,10,3,7,18,2] [[1,6,12,14,14,11,3,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1369 rfl)

private theorem checkedNode1371 :
    Dead 3 [5,6,12,1,1,7,15,16,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,1,7,15,16,5] [[2,13,5,10,10,3,7,18,2]]
    (by decide +kernel) (dead_all_cons checkedNode1370 rfl)

private theorem checkedNode1372 :
    Dead 4 [10,13,4,3,2,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,2,15,11,13,11] [[5,6,12,1,1,7,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode1371 rfl)

private theorem checkedNode1373 :
    Dead 1 [1,6,12,14,15,12,9,13,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,9,13,0] []
    (by decide +kernel) rfl

private theorem checkedNode1374 :
    Dead 2 [2,13,5,10,12,6,0,7,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,0,7,2] [[1,6,12,14,15,12,9,13,0]]
    (by decide +kernel) (dead_all_cons checkedNode1373 rfl)

private theorem checkedNode1375 :
    Dead 3 [5,6,12,1,5,13,0,14,4] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,14,4] [[2,13,5,10,12,6,0,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode1374 rfl)

private theorem checkedNode1376 :
    Dead 4 [10,13,4,3,11,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,8,10] [[5,6,12,1,5,13,0,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1375 rfl)

private theorem checkedNode1377 :
    Dead 3 [5,6,12,1,5,13,0,14,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,14,5] [[2,13,5,10,12,6,0,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode1374 rfl)

private theorem checkedNode1378 :
    Dead 4 [10,13,4,3,11,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,8,11] [[5,6,12,1,5,13,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1377 rfl)

private theorem checkedNode1379 :
    Dead 4 [10,13,4,3,11,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,8,12] [[5,6,12,1,5,13,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1377 rfl)

private theorem checkedNode1380 :
    Dead 1 [1,6,12,14,15,12,9,11,17] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,9,11,17] []
    (by decide +kernel) rfl

private theorem checkedNode1381 :
    Dead 2 [2,13,5,10,12,6,0,4,15] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,0,4,15] [[1,6,12,14,15,12,9,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode1380 rfl)

private theorem checkedNode1382 :
    Dead 3 [5,6,12,1,5,13,0,9,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,9,11] [[2,13,5,10,12,6,0,4,15]]
    (by decide +kernel) (dead_all_cons checkedNode1381 rfl)

private theorem checkedNode1383 :
    Dead 1 [1,6,12,14,15,12,9,13,2] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,9,13,2] []
    (by decide +kernel) rfl

private theorem checkedNode1384 :
    Dead 2 [2,13,5,10,12,6,0,7,5] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,0,7,5] [[1,6,12,14,15,12,9,13,2]]
    (by decide +kernel) (dead_all_cons checkedNode1383 rfl)

private theorem checkedNode1385 :
    Dead 3 [5,6,12,1,5,13,0,14,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,14,11] [[2,13,5,10,12,6,0,7,5]]
    (by decide +kernel) (dead_all_cons checkedNode1384 rfl)

private theorem checkedNode1386 :
    Dead 4 [10,13,4,3,11,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,9,3] [[5,6,12,1,5,13,0,9,11],[5,6,12,1,5,13,0,14,11]]
    (by decide +kernel) (dead_all_cons checkedNode1382 (dead_all_cons checkedNode1385 rfl))

private theorem checkedNode1387 :
    Dead 2 [2,13,5,10,12,6,0,4,16] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,0,4,16] [[1,6,12,14,15,12,9,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode1380 rfl)

private theorem checkedNode1388 :
    Dead 3 [5,6,12,1,5,13,0,9,12] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,9,12] [[2,13,5,10,12,6,0,4,16]]
    (by decide +kernel) (dead_all_cons checkedNode1387 rfl)

private theorem checkedNode1389 :
    Dead 4 [10,13,4,3,11,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,9,4] [[5,6,12,1,5,13,0,9,12],[5,6,12,1,5,13,0,14,11]]
    (by decide +kernel) (dead_all_cons checkedNode1388 (dead_all_cons checkedNode1385 rfl))

private theorem checkedNode1390 :
    Dead 1 [1,6,12,14,15,12,9,14,2] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,9,14,2] []
    (by decide +kernel) rfl

private theorem checkedNode1391 :
    Dead 2 [2,13,5,10,12,6,0,9,5] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,0,9,5] [[1,6,12,14,15,12,9,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode1390 rfl)

private theorem checkedNode1392 :
    Dead 3 [5,6,12,1,5,13,0,18,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,18,10] [[2,13,5,10,12,6,0,9,5]]
    (by decide +kernel) (dead_all_cons checkedNode1391 rfl)

private theorem checkedNode1393 :
    Dead 4 [10,13,4,3,11,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,17,1] [[5,6,12,1,5,13,0,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode1392 rfl)

private theorem checkedNode1394 :
    Dead 4 [10,13,4,3,11,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,17,2] [[5,6,12,1,5,13,0,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode1392 rfl)

private theorem checkedNode1395 :
    Dead 3 [5,6,12,1,5,13,0,18,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,18,11] [[2,13,5,10,12,6,0,9,5]]
    (by decide +kernel) (dead_all_cons checkedNode1391 rfl)

private theorem checkedNode1396 :
    Dead 4 [10,13,4,3,11,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,17,3] [[5,6,12,1,5,13,0,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode1395 rfl)

private theorem checkedNode1397 :
    Dead 1 [1,6,12,14,15,12,9,14,3] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,9,14,3] []
    (by decide +kernel) rfl

private theorem checkedNode1398 :
    Dead 2 [2,13,5,10,12,6,0,9,7] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,0,9,7] [[1,6,12,14,15,12,9,14,3]]
    (by decide +kernel) (dead_all_cons checkedNode1397 rfl)

private theorem checkedNode1399 :
    Dead 3 [5,6,12,1,5,13,0,18,14] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,18,14] [[2,13,5,10,12,6,0,9,7]]
    (by decide +kernel) (dead_all_cons checkedNode1398 rfl)

private theorem checkedNode1400 :
    Dead 4 [10,13,4,3,11,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,17,10] [[5,6,12,1,5,13,0,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode1399 rfl)

private theorem checkedNode1401 :
    Dead 3 [5,6,12,1,5,13,0,18,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,0,18,15] [[2,13,5,10,12,6,0,9,7]]
    (by decide +kernel) (dead_all_cons checkedNode1398 rfl)

private theorem checkedNode1402 :
    Dead 4 [10,13,4,3,11,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,17,11] [[5,6,12,1,5,13,0,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode1401 rfl)

private theorem checkedNode1403 :
    Dead 4 [10,13,4,3,11,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,2,17,12] [[5,6,12,1,5,13,0,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode1401 rfl)

private theorem checkedNode1404 :
    Dead 1 [1,6,12,14,15,12,10,15,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,15,0] []
    (by decide +kernel) rfl

private theorem checkedNode1405 :
    Dead 2 [2,13,5,10,12,6,2,11,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,11,2] [[1,6,12,14,15,12,10,15,0]]
    (by decide +kernel) (dead_all_cons checkedNode1404 rfl)

private theorem checkedNode1406 :
    Dead 3 [5,6,12,1,5,13,5,2,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,5,2,5] [[2,13,5,10,12,6,2,11,2]]
    (by decide +kernel) (dead_all_cons checkedNode1405 rfl)

private theorem checkedNode1407 :
    Dead 4 [10,13,4,3,11,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,4,10] [[5,6,12,1,5,13,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1406 rfl)

private theorem checkedNode1408 :
    Dead 4 [10,13,4,3,11,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,4,11] [[5,6,12,1,5,13,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1406 rfl)

private theorem checkedNode1409 :
    Dead 1 [1,6,12,14,15,12,10,16,11] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,16,11] []
    (by decide +kernel) rfl

private theorem checkedNode1410 :
    Dead 2 [2,13,5,10,12,6,2,14,4] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,14,4] [[1,6,12,14,15,12,10,16,11]]
    (by decide +kernel) (dead_all_cons checkedNode1409 rfl)

private theorem checkedNode1411 :
    Dead 3 [5,6,12,1,5,13,5,8,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,5,8,10] [[2,13,5,10,12,6,2,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1410 rfl)

private theorem checkedNode1412 :
    Dead 4 [10,13,4,3,11,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,17,1] [[5,6,12,1,5,13,5,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode1411 rfl)

private theorem checkedNode1413 :
    Dead 1 [1,6,12,14,15,12,10,16,12] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,16,12] []
    (by decide +kernel) rfl

private theorem checkedNode1414 :
    Dead 2 [2,13,5,10,12,6,2,14,5] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,14,5] [[1,6,12,14,15,12,10,16,12]]
    (by decide +kernel) (dead_all_cons checkedNode1413 rfl)

private theorem checkedNode1415 :
    Dead 3 [5,6,12,1,5,13,5,8,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,5,8,11] [[2,13,5,10,12,6,2,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1414 rfl)

private theorem checkedNode1416 :
    Dead 4 [10,13,4,3,11,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,17,2] [[5,6,12,1,5,13,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1415 rfl)

private theorem checkedNode1417 :
    Dead 4 [10,13,4,3,11,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,17,3] [[5,6,12,1,5,13,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1415 rfl)

private theorem checkedNode1418 :
    Dead 1 [1,6,12,14,15,12,10,16,13] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,16,13] []
    (by decide +kernel) rfl

private theorem checkedNode1419 :
    Dead 2 [2,13,5,10,12,6,2,14,7] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,14,7] [[1,6,12,14,15,12,10,16,13]]
    (by decide +kernel) (dead_all_cons checkedNode1418 rfl)

private theorem checkedNode1420 :
    Dead 3 [5,6,12,1,5,13,5,8,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,5,8,15] [[2,13,5,10,12,6,2,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1419 rfl)

private theorem checkedNode1421 :
    Dead 4 [10,13,4,3,11,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,17,10] [[5,6,12,1,5,13,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1420 rfl)

private theorem checkedNode1422 :
    Dead 4 [10,13,4,3,11,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,17,11] [[5,6,12,1,5,13,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1420 rfl)

private theorem checkedNode1423 :
    Dead 3 [5,6,12,1,5,13,5,8,16] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,5,8,16] [[2,13,5,10,12,6,2,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1419 rfl)

private theorem checkedNode1424 :
    Dead 4 [10,13,4,3,11,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,17,12] [[5,6,12,1,5,13,5,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1423 rfl)

private theorem checkedNode1425 :
    Dead 1 [1,6,12,14,15,12,10,14,4] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,14,4] []
    (by decide +kernel) rfl

private theorem checkedNode1426 :
    Dead 2 [2,13,5,10,12,6,2,9,10] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,9,10] [[1,6,12,14,15,12,10,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1425 rfl)

private theorem checkedNode1427 :
    Dead 1 [1,6,12,14,15,12,10,16,14] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode1428 :
    Dead 2 [2,13,5,10,12,6,2,14,10] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,14,10] [[1,6,12,14,15,12,10,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1427 rfl)

private theorem checkedNode1429 :
    Dead 3 [5,6,12,1,5,13,5,9,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,5,9,1] [[2,13,5,10,12,6,2,9,10],[2,13,5,10,12,6,2,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1426 (dead_all_cons checkedNode1428 rfl))

private theorem checkedNode1430 :
    Dead 4 [10,13,4,3,11,6,11,18,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,18,3] [[5,6,12,1,5,13,5,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1429 rfl)

private theorem checkedNode1431 :
    Dead 1 [1,6,12,14,15,12,10,14,5] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,14,5] []
    (by decide +kernel) rfl

private theorem checkedNode1432 :
    Dead 2 [2,13,5,10,12,6,2,9,11] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,9,11] [[1,6,12,14,15,12,10,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1431 rfl)

private theorem checkedNode1433 :
    Dead 3 [5,6,12,1,5,13,5,9,2] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,5,9,2] [[2,13,5,10,12,6,2,9,11],[2,13,5,10,12,6,2,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1432 (dead_all_cons checkedNode1428 rfl))

private theorem checkedNode1434 :
    Dead 4 [10,13,4,3,11,6,11,18,4] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,18,4] [[5,6,12,1,5,13,5,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1433 rfl)

private theorem checkedNode1435 :
    Dead 1 [1,6,12,14,15,12,10,14,6] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,14,6] []
    (by decide +kernel) rfl

private theorem checkedNode1436 :
    Dead 2 [2,13,5,10,12,6,2,9,13] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,9,13] [[1,6,12,14,15,12,10,14,6]]
    (by decide +kernel) (dead_all_cons checkedNode1435 rfl)

private theorem checkedNode1437 :
    Dead 1 [1,6,12,14,15,12,10,16,15] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,12,10,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode1438 :
    Dead 2 [2,13,5,10,12,6,2,14,12] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,6,2,14,12] [[1,6,12,14,15,12,10,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1437 rfl)

private theorem checkedNode1439 :
    Dead 3 [5,6,12,1,5,13,5,9,6] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,13,5,9,6] [[2,13,5,10,12,6,2,9,13],[2,13,5,10,12,6,2,14,12]]
    (by decide +kernel) (dead_all_cons checkedNode1436 (dead_all_cons checkedNode1438 rfl))

private theorem checkedNode1440 :
    Dead 4 [10,13,4,3,11,6,11,18,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,18,12] [[5,6,12,1,5,13,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1439 rfl)

private theorem checkedNode1441 :
    Dead 4 [10,13,4,3,11,6,11,18,13] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,6,11,18,13] [[5,6,12,1,5,13,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1439 rfl)

private theorem checkedNode1442 :
    Dead 1 [1,6,12,14,15,13,12,2,7] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,2,7] []
    (by decide +kernel) rfl

private theorem checkedNode1443 :
    Dead 2 [2,13,5,10,12,8,5,5,15] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,5,15] [[1,6,12,14,15,13,12,2,7]]
    (by decide +kernel) (dead_all_cons checkedNode1442 rfl)

private theorem checkedNode1444 :
    Dead 3 [5,6,12,1,5,17,10,11,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,11,10] [[2,13,5,10,12,8,5,5,15]]
    (by decide +kernel) (dead_all_cons checkedNode1443 rfl)

private theorem checkedNode1445 :
    Dead 4 [10,13,4,3,11,15,2,4,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,4,1] [[5,6,12,1,5,17,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1444 rfl)

private theorem checkedNode1446 :
    Dead 4 [10,13,4,3,11,15,2,4,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,4,2] [[5,6,12,1,5,17,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode1444 rfl)

private theorem checkedNode1447 :
    Dead 1 [1,6,12,14,15,13,12,2,8] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,2,8] []
    (by decide +kernel) rfl

private theorem checkedNode1448 :
    Dead 2 [2,13,5,10,12,8,5,5,17] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,5,17] [[1,6,12,14,15,13,12,2,8]]
    (by decide +kernel) (dead_all_cons checkedNode1447 rfl)

private theorem checkedNode1449 :
    Dead 3 [5,6,12,1,5,17,10,11,14] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,11,14] [[2,13,5,10,12,8,5,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode1448 rfl)

private theorem checkedNode1450 :
    Dead 4 [10,13,4,3,11,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,4,10] [[5,6,12,1,5,17,10,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode1449 rfl)

private theorem checkedNode1451 :
    Dead 3 [5,6,12,1,5,17,10,11,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,11,15] [[2,13,5,10,12,8,5,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode1448 rfl)

private theorem checkedNode1452 :
    Dead 4 [10,13,4,3,11,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,4,11] [[5,6,12,1,5,17,10,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode1451 rfl)

private theorem checkedNode1453 :
    Dead 1 [1,6,12,14,15,13,12,2,17] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,2,17] []
    (by decide +kernel) rfl

private theorem checkedNode1454 :
    Dead 2 [2,13,5,10,12,8,5,6,15] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,6,15] [[1,6,12,14,15,13,12,2,17]]
    (by decide +kernel) (dead_all_cons checkedNode1453 rfl)

private theorem checkedNode1455 :
    Dead 3 [5,6,12,1,5,17,10,13,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,13,10] [[2,13,5,10,12,8,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1454 rfl)

private theorem checkedNode1456 :
    Dead 4 [10,13,4,3,11,15,2,8,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,8,1] [[5,6,12,1,5,17,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1455 rfl)

private theorem checkedNode1457 :
    Dead 4 [10,13,4,3,11,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,8,2] [[5,6,12,1,5,17,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1455 rfl)

private theorem checkedNode1458 :
    Dead 3 [5,6,12,1,5,17,10,13,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,13,11] [[2,13,5,10,12,8,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1454 rfl)

private theorem checkedNode1459 :
    Dead 4 [10,13,4,3,11,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,8,3] [[5,6,12,1,5,17,10,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode1458 rfl)

private theorem checkedNode1460 :
    Dead 1 [1,6,12,14,15,13,12,2,18] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,2,18] []
    (by decide +kernel) rfl

private theorem checkedNode1461 :
    Dead 2 [2,13,5,10,12,8,5,6,17] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,6,17] [[1,6,12,14,15,13,12,2,18]]
    (by decide +kernel) (dead_all_cons checkedNode1460 rfl)

private theorem checkedNode1462 :
    Dead 3 [5,6,12,1,5,17,10,13,14] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,13,14] [[2,13,5,10,12,8,5,6,17]]
    (by decide +kernel) (dead_all_cons checkedNode1461 rfl)

private theorem checkedNode1463 :
    Dead 4 [10,13,4,3,11,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,8,10] [[5,6,12,1,5,17,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode1462 rfl)

private theorem checkedNode1464 :
    Dead 3 [5,6,12,1,5,17,10,13,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,13,15] [[2,13,5,10,12,8,5,6,17]]
    (by decide +kernel) (dead_all_cons checkedNode1461 rfl)

private theorem checkedNode1465 :
    Dead 4 [10,13,4,3,11,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,8,11] [[5,6,12,1,5,17,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1464 rfl)

private theorem checkedNode1466 :
    Dead 4 [10,13,4,3,11,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,8,12] [[5,6,12,1,5,17,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1464 rfl)

private theorem checkedNode1467 :
    Dead 1 [1,6,12,14,15,13,12,3,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,3,0] []
    (by decide +kernel) rfl

private theorem checkedNode1468 :
    Dead 2 [2,13,5,10,12,8,5,7,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,7,0] [[1,6,12,14,15,13,12,3,0]]
    (by decide +kernel) (dead_all_cons checkedNode1467 rfl)

private theorem checkedNode1469 :
    Dead 3 [5,6,12,1,5,17,10,14,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,14,1] [[2,13,5,10,12,8,5,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode1468 rfl)

private theorem checkedNode1470 :
    Dead 4 [10,13,4,3,11,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,9,3] [[5,6,12,1,5,17,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1469 rfl)

private theorem checkedNode1471 :
    Dead 4 [10,13,4,3,11,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,9,4] [[5,6,12,1,5,17,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1469 rfl)

private theorem checkedNode1472 :
    Dead 1 [1,6,12,14,15,13,12,3,10] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,3,10] []
    (by decide +kernel) rfl

private theorem checkedNode1473 :
    Dead 2 [2,13,5,10,12,8,5,8,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,8,0] [[1,6,12,14,15,13,12,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode1472 rfl)

private theorem checkedNode1474 :
    Dead 3 [5,6,12,1,5,17,10,16,0] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,16,0] [[2,13,5,10,12,8,5,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode1473 rfl)

private theorem checkedNode1475 :
    Dead 4 [10,13,4,3,11,15,2,13,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,13,1] [[5,6,12,1,5,17,10,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode1474 rfl)

private theorem checkedNode1476 :
    Dead 4 [10,13,4,3,11,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,13,2] [[5,6,12,1,5,17,10,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode1474 rfl)

private theorem checkedNode1477 :
    Dead 1 [1,6,12,14,15,13,12,3,11] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,3,11] []
    (by decide +kernel) rfl

private theorem checkedNode1478 :
    Dead 2 [2,13,5,10,12,8,5,8,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,8,2] [[1,6,12,14,15,13,12,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1477 rfl)

private theorem checkedNode1479 :
    Dead 3 [5,6,12,1,5,17,10,16,4] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,16,4] [[2,13,5,10,12,8,5,8,2]]
    (by decide +kernel) (dead_all_cons checkedNode1478 rfl)

private theorem checkedNode1480 :
    Dead 4 [10,13,4,3,11,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,13,10] [[5,6,12,1,5,17,10,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode1479 rfl)

private theorem checkedNode1481 :
    Dead 3 [5,6,12,1,5,17,10,16,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,16,5] [[2,13,5,10,12,8,5,8,2]]
    (by decide +kernel) (dead_all_cons checkedNode1478 rfl)

private theorem checkedNode1482 :
    Dead 4 [10,13,4,3,11,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,13,11] [[5,6,12,1,5,17,10,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode1481 rfl)

private theorem checkedNode1483 :
    Dead 1 [1,6,12,14,15,13,12,4,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,4,0] []
    (by decide +kernel) rfl

private theorem checkedNode1484 :
    Dead 2 [2,13,5,10,12,8,5,9,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,9,0] [[1,6,12,14,15,13,12,4,0]]
    (by decide +kernel) (dead_all_cons checkedNode1483 rfl)

private theorem checkedNode1485 :
    Dead 3 [5,6,12,1,5,17,10,18,0] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,18,0] [[2,13,5,10,12,8,5,9,0]]
    (by decide +kernel) (dead_all_cons checkedNode1484 rfl)

private theorem checkedNode1486 :
    Dead 4 [10,13,4,3,11,15,2,17,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,17,1] [[5,6,12,1,5,17,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode1485 rfl)

private theorem checkedNode1487 :
    Dead 4 [10,13,4,3,11,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,17,2] [[5,6,12,1,5,17,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode1485 rfl)

private theorem checkedNode1488 :
    Dead 3 [5,6,12,1,5,17,10,18,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,18,1] [[2,13,5,10,12,8,5,9,0]]
    (by decide +kernel) (dead_all_cons checkedNode1484 rfl)

private theorem checkedNode1489 :
    Dead 4 [10,13,4,3,11,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,17,3] [[5,6,12,1,5,17,10,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode1488 rfl)

private theorem checkedNode1490 :
    Dead 1 [1,6,12,14,15,13,12,4,1] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,4,1] []
    (by decide +kernel) rfl

private theorem checkedNode1491 :
    Dead 1 [1,6,12,14,15,13,12,9,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,12,9,0] []
    (by decide +kernel) rfl

private theorem checkedNode1492 :
    Dead 2 [2,13,5,10,12,8,5,9,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,5,9,2] [[1,6,12,14,15,13,12,4,1],[1,6,12,14,15,13,12,9,0]]
    (by decide +kernel) (dead_all_cons checkedNode1490 (dead_all_cons checkedNode1491 rfl))

private theorem checkedNode1493 :
    Dead 3 [5,6,12,1,5,17,10,18,4] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,18,4] [[2,13,5,10,12,8,5,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1492 rfl)

private theorem checkedNode1494 :
    Dead 4 [10,13,4,3,11,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,17,10] [[5,6,12,1,5,17,10,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode1493 rfl)

private theorem checkedNode1495 :
    Dead 3 [5,6,12,1,5,17,10,18,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,10,18,5] [[2,13,5,10,12,8,5,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1492 rfl)

private theorem checkedNode1496 :
    Dead 4 [10,13,4,3,11,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,17,11] [[5,6,12,1,5,17,10,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode1495 rfl)

private theorem checkedNode1497 :
    Dead 4 [10,13,4,3,11,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,2,17,12] [[5,6,12,1,5,17,10,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode1495 rfl)

private theorem checkedNode1498 :
    Dead 1 [1,6,12,14,15,13,13,4,17] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,4,17] []
    (by decide +kernel) rfl

private theorem checkedNode1499 :
    Dead 2 [2,13,5,10,12,8,7,10,14] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,10,14] [[1,6,12,14,15,13,13,4,17]]
    (by decide +kernel) (dead_all_cons checkedNode1498 rfl)

private theorem checkedNode1500 :
    Dead 3 [5,6,12,1,5,17,15,1,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,1,10] [[2,13,5,10,12,8,7,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode1499 rfl)

private theorem checkedNode1501 :
    Dead 4 [10,13,4,3,11,15,11,4,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,4,1] [[5,6,12,1,5,17,15,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode1500 rfl)

private theorem checkedNode1502 :
    Dead 2 [2,13,5,10,12,8,7,10,15] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,10,15] [[1,6,12,14,15,13,13,4,17]]
    (by decide +kernel) (dead_all_cons checkedNode1498 rfl)

private theorem checkedNode1503 :
    Dead 3 [5,6,12,1,5,17,15,1,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,1,11] [[2,13,5,10,12,8,7,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode1502 rfl)

private theorem checkedNode1504 :
    Dead 4 [10,13,4,3,11,15,11,4,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,4,2] [[5,6,12,1,5,17,15,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode1503 rfl)

private theorem checkedNode1505 :
    Dead 1 [1,6,12,14,15,13,13,4,18] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,4,18] []
    (by decide +kernel) rfl

private theorem checkedNode1506 :
    Dead 2 [2,13,5,10,12,8,7,10,17] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,10,17] [[1,6,12,14,15,13,13,4,18]]
    (by decide +kernel) (dead_all_cons checkedNode1505 rfl)

private theorem checkedNode1507 :
    Dead 3 [5,6,12,1,5,17,15,1,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,1,15] [[2,13,5,10,12,8,7,10,17]]
    (by decide +kernel) (dead_all_cons checkedNode1506 rfl)

private theorem checkedNode1508 :
    Dead 4 [10,13,4,3,11,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,4,10] [[5,6,12,1,5,17,15,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode1507 rfl)

private theorem checkedNode1509 :
    Dead 4 [10,13,4,3,11,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,4,11] [[5,6,12,1,5,17,15,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode1507 rfl)

private theorem checkedNode1510 :
    Dead 1 [1,6,12,14,15,13,13,5,7] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,5,7] []
    (by decide +kernel) rfl

private theorem checkedNode1511 :
    Dead 2 [2,13,5,10,12,8,7,11,14] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,11,14] [[1,6,12,14,15,13,13,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode1510 rfl)

private theorem checkedNode1512 :
    Dead 3 [5,6,12,1,5,17,15,3,10] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,3,10] [[2,13,5,10,12,8,7,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode1511 rfl)

private theorem checkedNode1513 :
    Dead 4 [10,13,4,3,11,15,11,8,1] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,8,1] [[5,6,12,1,5,17,15,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode1512 rfl)

private theorem checkedNode1514 :
    Dead 2 [2,13,5,10,12,8,7,11,15] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,11,15] [[1,6,12,14,15,13,13,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode1510 rfl)

private theorem checkedNode1515 :
    Dead 3 [5,6,12,1,5,17,15,3,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,3,11] [[2,13,5,10,12,8,7,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode1514 rfl)

private theorem checkedNode1516 :
    Dead 4 [10,13,4,3,11,15,11,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,8,2] [[5,6,12,1,5,17,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1515 rfl)

private theorem checkedNode1517 :
    Dead 4 [10,13,4,3,11,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,8,3] [[5,6,12,1,5,17,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1515 rfl)

private theorem checkedNode1518 :
    Dead 1 [1,6,12,14,15,13,13,5,8] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,5,8] []
    (by decide +kernel) rfl

private theorem checkedNode1519 :
    Dead 2 [2,13,5,10,12,8,7,11,17] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,11,17] [[1,6,12,14,15,13,13,5,8]]
    (by decide +kernel) (dead_all_cons checkedNode1518 rfl)

private theorem checkedNode1520 :
    Dead 3 [5,6,12,1,5,17,15,3,15] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,3,15] [[2,13,5,10,12,8,7,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode1519 rfl)

private theorem checkedNode1521 :
    Dead 4 [10,13,4,3,11,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,8,10] [[5,6,12,1,5,17,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode1520 rfl)

private theorem checkedNode1522 :
    Dead 4 [10,13,4,3,11,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,8,11] [[5,6,12,1,5,17,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode1520 rfl)

private theorem checkedNode1523 :
    Dead 3 [5,6,12,1,5,17,15,3,16] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,3,16] [[2,13,5,10,12,8,7,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode1519 rfl)

private theorem checkedNode1524 :
    Dead 4 [10,13,4,3,11,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,8,12] [[5,6,12,1,5,17,15,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode1523 rfl)

private theorem checkedNode1525 :
    Dead 1 [1,6,12,14,15,13,13,6,0] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,6,0] []
    (by decide +kernel) rfl

private theorem checkedNode1526 :
    Dead 2 [2,13,5,10,12,8,7,13,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,13,0] [[1,6,12,14,15,13,13,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode1525 rfl)

private theorem checkedNode1527 :
    Dead 3 [5,6,12,1,5,17,15,6,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,6,1] [[2,13,5,10,12,8,7,13,0]]
    (by decide +kernel) (dead_all_cons checkedNode1526 rfl)

private theorem checkedNode1528 :
    Dead 4 [10,13,4,3,11,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,13,2] [[5,6,12,1,5,17,15,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode1527 rfl)

private theorem checkedNode1529 :
    Dead 1 [1,6,12,14,15,13,13,6,1] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,6,1] []
    (by decide +kernel) rfl

private theorem checkedNode1530 :
    Dead 2 [2,13,5,10,12,8,7,13,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,13,2] [[1,6,12,14,15,13,13,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode1529 rfl)

private theorem checkedNode1531 :
    Dead 3 [5,6,12,1,5,17,15,6,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,6,5] [[2,13,5,10,12,8,7,13,2]]
    (by decide +kernel) (dead_all_cons checkedNode1530 rfl)

private theorem checkedNode1532 :
    Dead 4 [10,13,4,3,11,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,13,10] [[5,6,12,1,5,17,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1531 rfl)

private theorem checkedNode1533 :
    Dead 4 [10,13,4,3,11,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,13,11] [[5,6,12,1,5,17,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1531 rfl)

private theorem checkedNode1534 :
    Dead 1 [1,6,12,14,15,13,13,6,10] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,6,10] []
    (by decide +kernel) rfl

private theorem checkedNode1535 :
    Dead 2 [2,13,5,10,12,8,7,14,0] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,14,0] [[1,6,12,14,15,13,13,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode1534 rfl)

private theorem checkedNode1536 :
    Dead 3 [5,6,12,1,5,17,15,8,1] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,8,1] [[2,13,5,10,12,8,7,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode1535 rfl)

private theorem checkedNode1537 :
    Dead 4 [10,13,4,3,11,15,11,17,2] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,17,2] [[5,6,12,1,5,17,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1536 rfl)

private theorem checkedNode1538 :
    Dead 4 [10,13,4,3,11,15,11,17,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,17,3] [[5,6,12,1,5,17,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1536 rfl)

private theorem checkedNode1539 :
    Dead 1 [1,6,12,14,15,13,13,6,11] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,6,11] []
    (by decide +kernel) rfl

private theorem checkedNode1540 :
    Dead 2 [2,13,5,10,12,8,7,14,2] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,14,2] [[1,6,12,14,15,13,13,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode1539 rfl)

private theorem checkedNode1541 :
    Dead 3 [5,6,12,1,5,17,15,8,5] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,8,5] [[2,13,5,10,12,8,7,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode1540 rfl)

private theorem checkedNode1542 :
    Dead 4 [10,13,4,3,11,15,11,17,10] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,17,10] [[5,6,12,1,5,17,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1541 rfl)

private theorem checkedNode1543 :
    Dead 4 [10,13,4,3,11,15,11,17,11] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,17,11] [[5,6,12,1,5,17,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1541 rfl)

private theorem checkedNode1544 :
    Dead 3 [5,6,12,1,5,17,15,8,6] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,8,6] [[2,13,5,10,12,8,7,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode1540 rfl)

private theorem checkedNode1545 :
    Dead 4 [10,13,4,3,11,15,11,17,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,17,12] [[5,6,12,1,5,17,15,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode1544 rfl)

private theorem checkedNode1546 :
    Dead 1 [1,6,12,14,15,13,13,6,12] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,6,12] []
    (by decide +kernel) rfl

private theorem checkedNode1547 :
    Dead 2 [2,13,5,10,12,8,7,14,5] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,14,5] [[1,6,12,14,15,13,13,6,12]]
    (by decide +kernel) (dead_all_cons checkedNode1546 rfl)

private theorem checkedNode1548 :
    Dead 3 [5,6,12,1,5,17,15,8,11] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,8,11] [[2,13,5,10,12,8,7,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1547 rfl)

private theorem checkedNode1549 :
    Dead 4 [10,13,4,3,11,15,11,18,3] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,18,3] [[5,6,12,1,5,17,15,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1548 rfl)

private theorem checkedNode1550 :
    Dead 3 [5,6,12,1,5,17,15,8,12] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,8,12] [[2,13,5,10,12,8,7,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1547 rfl)

private theorem checkedNode1551 :
    Dead 4 [10,13,4,3,11,15,11,18,4] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,18,4] [[5,6,12,1,5,17,15,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode1550 rfl)

private theorem checkedNode1552 :
    Dead 1 [1,6,12,14,15,13,13,6,13] = true :=
  dead_succ_of_cover 0 [1,6,12,14,15,13,13,6,13] []
    (by decide +kernel) rfl

private theorem checkedNode1553 :
    Dead 2 [2,13,5,10,12,8,7,14,7] = true :=
  dead_succ_of_cover 1 [2,13,5,10,12,8,7,14,7] [[1,6,12,14,15,13,13,6,13]]
    (by decide +kernel) (dead_all_cons checkedNode1552 rfl)

private theorem checkedNode1554 :
    Dead 3 [5,6,12,1,5,17,15,8,16] = true :=
  dead_succ_of_cover 2 [5,6,12,1,5,17,15,8,16] [[2,13,5,10,12,8,7,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1553 rfl)

private theorem checkedNode1555 :
    Dead 4 [10,13,4,3,11,15,11,18,12] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,18,12] [[5,6,12,1,5,17,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1554 rfl)

private theorem checkedNode1556 :
    Dead 4 [10,13,4,3,11,15,11,18,13] = true :=
  dead_succ_of_cover 3 [10,13,4,3,11,15,11,18,13] [[5,6,12,1,5,17,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1554 rfl)

private theorem checkedNode1557 :
    Dead 1 [1,6,12,15,17,1,0,5,10] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,5,10] []
    (by decide +kernel) rfl

private theorem checkedNode1558 :
    Dead 2 [2,13,5,12,15,3,0,11,0] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,11,0] [[1,6,12,15,17,1,0,5,10]]
    (by decide +kernel) (dead_all_cons checkedNode1557 rfl)

private theorem checkedNode1559 :
    Dead 3 [5,6,12,5,11,7,1,2,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,2,1] [[2,13,5,12,15,3,0,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode1558 rfl)

private theorem checkedNode1560 :
    Dead 4 [10,13,4,12,2,15,2,4,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,4,2] [[5,6,12,5,11,7,1,2,1]]
    (by decide +kernel) (dead_all_cons checkedNode1559 rfl)

private theorem checkedNode1561 :
    Dead 1 [1,6,12,15,17,1,0,5,11] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,5,11] []
    (by decide +kernel) rfl

private theorem checkedNode1562 :
    Dead 2 [2,13,5,12,15,3,0,11,2] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,11,2] [[1,6,12,15,17,1,0,5,11]]
    (by decide +kernel) (dead_all_cons checkedNode1561 rfl)

private theorem checkedNode1563 :
    Dead 3 [5,6,12,5,11,7,1,2,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,2,5] [[2,13,5,12,15,3,0,11,2]]
    (by decide +kernel) (dead_all_cons checkedNode1562 rfl)

private theorem checkedNode1564 :
    Dead 4 [10,13,4,12,2,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,4,10] [[5,6,12,5,11,7,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1563 rfl)

private theorem checkedNode1565 :
    Dead 4 [10,13,4,12,2,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,4,11] [[5,6,12,5,11,7,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1563 rfl)

private theorem checkedNode1566 :
    Dead 1 [1,6,12,15,17,1,0,6,0] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,6,0] []
    (by decide +kernel) rfl

private theorem checkedNode1567 :
    Dead 2 [2,13,5,12,15,3,0,12,0] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,12,0] [[1,6,12,15,17,1,0,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode1566 rfl)

private theorem checkedNode1568 :
    Dead 3 [5,6,12,5,11,7,1,4,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,4,1] [[2,13,5,12,15,3,0,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode1567 rfl)

private theorem checkedNode1569 :
    Dead 4 [10,13,4,12,2,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,8,2] [[5,6,12,5,11,7,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1568 rfl)

private theorem checkedNode1570 :
    Dead 4 [10,13,4,12,2,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,8,3] [[5,6,12,5,11,7,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1568 rfl)

private theorem checkedNode1571 :
    Dead 1 [1,6,12,15,17,1,0,6,1] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,6,1] []
    (by decide +kernel) rfl

private theorem checkedNode1572 :
    Dead 2 [2,13,5,12,15,3,0,12,2] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,12,2] [[1,6,12,15,17,1,0,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode1571 rfl)

private theorem checkedNode1573 :
    Dead 3 [5,6,12,5,11,7,1,4,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,4,5] [[2,13,5,12,15,3,0,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode1572 rfl)

private theorem checkedNode1574 :
    Dead 4 [10,13,4,12,2,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,8,10] [[5,6,12,5,11,7,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1573 rfl)

private theorem checkedNode1575 :
    Dead 4 [10,13,4,12,2,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,8,11] [[5,6,12,5,11,7,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1573 rfl)

private theorem checkedNode1576 :
    Dead 3 [5,6,12,5,11,7,1,4,6] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,4,6] [[2,13,5,12,15,3,0,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode1572 rfl)

private theorem checkedNode1577 :
    Dead 4 [10,13,4,12,2,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,8,12] [[5,6,12,5,11,7,1,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode1576 rfl)

private theorem checkedNode1578 :
    Dead 1 [1,6,12,15,17,1,0,6,2] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,6,2] []
    (by decide +kernel) rfl

private theorem checkedNode1579 :
    Dead 2 [2,13,5,12,15,3,0,12,5] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,12,5] [[1,6,12,15,17,1,0,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode1578 rfl)

private theorem checkedNode1580 :
    Dead 3 [5,6,12,5,11,7,1,4,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,4,11] [[2,13,5,12,15,3,0,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode1579 rfl)

private theorem checkedNode1581 :
    Dead 4 [10,13,4,12,2,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,9,3] [[5,6,12,5,11,7,1,4,11]]
    (by decide +kernel) (dead_all_cons checkedNode1580 rfl)

private theorem checkedNode1582 :
    Dead 3 [5,6,12,5,11,7,1,4,12] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,4,12] [[2,13,5,12,15,3,0,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode1579 rfl)

private theorem checkedNode1583 :
    Dead 4 [10,13,4,12,2,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,9,4] [[5,6,12,5,11,7,1,4,12]]
    (by decide +kernel) (dead_all_cons checkedNode1582 rfl)

private theorem checkedNode1584 :
    Dead 1 [1,6,12,15,17,1,0,6,12] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,6,12] []
    (by decide +kernel) rfl

private theorem checkedNode1585 :
    Dead 2 [2,13,5,12,15,3,0,13,4] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,13,4] [[1,6,12,15,17,1,0,6,12]]
    (by decide +kernel) (dead_all_cons checkedNode1584 rfl)

private theorem checkedNode1586 :
    Dead 3 [5,6,12,5,11,7,1,6,10] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,6,10] [[2,13,5,12,15,3,0,13,4]]
    (by decide +kernel) (dead_all_cons checkedNode1585 rfl)

private theorem checkedNode1587 :
    Dead 4 [10,13,4,12,2,15,2,13,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,13,1] [[5,6,12,5,11,7,1,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode1586 rfl)

private theorem checkedNode1588 :
    Dead 2 [2,13,5,12,15,3,0,13,5] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,13,5] [[1,6,12,15,17,1,0,6,12]]
    (by decide +kernel) (dead_all_cons checkedNode1584 rfl)

private theorem checkedNode1589 :
    Dead 3 [5,6,12,5,11,7,1,6,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,6,11] [[2,13,5,12,15,3,0,13,5]]
    (by decide +kernel) (dead_all_cons checkedNode1588 rfl)

private theorem checkedNode1590 :
    Dead 4 [10,13,4,12,2,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,13,2] [[5,6,12,5,11,7,1,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode1589 rfl)

private theorem checkedNode1591 :
    Dead 1 [1,6,12,15,17,1,0,6,13] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,6,13] []
    (by decide +kernel) rfl

private theorem checkedNode1592 :
    Dead 2 [2,13,5,12,15,3,0,13,7] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,13,7] [[1,6,12,15,17,1,0,6,13]]
    (by decide +kernel) (dead_all_cons checkedNode1591 rfl)

private theorem checkedNode1593 :
    Dead 3 [5,6,12,5,11,7,1,6,15] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,6,15] [[2,13,5,12,15,3,0,13,7]]
    (by decide +kernel) (dead_all_cons checkedNode1592 rfl)

private theorem checkedNode1594 :
    Dead 4 [10,13,4,12,2,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,13,10] [[5,6,12,5,11,7,1,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1593 rfl)

private theorem checkedNode1595 :
    Dead 4 [10,13,4,12,2,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,13,11] [[5,6,12,5,11,7,1,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1593 rfl)

private theorem checkedNode1596 :
    Dead 1 [1,6,12,15,17,1,0,7,2] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,7,2] []
    (by decide +kernel) rfl

private theorem checkedNode1597 :
    Dead 2 [2,13,5,12,15,3,0,14,4] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,14,4] [[1,6,12,15,17,1,0,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode1596 rfl)

private theorem checkedNode1598 :
    Dead 3 [5,6,12,5,11,7,1,8,10] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,8,10] [[2,13,5,12,15,3,0,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1597 rfl)

private theorem checkedNode1599 :
    Dead 4 [10,13,4,12,2,15,2,17,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,17,1] [[5,6,12,5,11,7,1,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode1598 rfl)

private theorem checkedNode1600 :
    Dead 2 [2,13,5,12,15,3,0,14,5] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,14,5] [[1,6,12,15,17,1,0,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode1596 rfl)

private theorem checkedNode1601 :
    Dead 3 [5,6,12,5,11,7,1,8,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,8,11] [[2,13,5,12,15,3,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1600 rfl)

private theorem checkedNode1602 :
    Dead 4 [10,13,4,12,2,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,17,2] [[5,6,12,5,11,7,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1601 rfl)

private theorem checkedNode1603 :
    Dead 4 [10,13,4,12,2,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,17,3] [[5,6,12,5,11,7,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1601 rfl)

private theorem checkedNode1604 :
    Dead 1 [1,6,12,15,17,1,0,7,3] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,7,3] []
    (by decide +kernel) rfl

private theorem checkedNode1605 :
    Dead 2 [2,13,5,12,15,3,0,14,7] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,14,7] [[1,6,12,15,17,1,0,7,3]]
    (by decide +kernel) (dead_all_cons checkedNode1604 rfl)

private theorem checkedNode1606 :
    Dead 3 [5,6,12,5,11,7,1,8,15] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,8,15] [[2,13,5,12,15,3,0,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1605 rfl)

private theorem checkedNode1607 :
    Dead 4 [10,13,4,12,2,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,17,10] [[5,6,12,5,11,7,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1606 rfl)

private theorem checkedNode1608 :
    Dead 4 [10,13,4,12,2,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,17,11] [[5,6,12,5,11,7,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1606 rfl)

private theorem checkedNode1609 :
    Dead 3 [5,6,12,5,11,7,1,8,16] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,8,16] [[2,13,5,12,15,3,0,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1605 rfl)

private theorem checkedNode1610 :
    Dead 4 [10,13,4,12,2,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,17,12] [[5,6,12,5,11,7,1,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1609 rfl)

private theorem checkedNode1611 :
    Dead 1 [1,6,12,15,17,1,0,4,15] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,4,15] []
    (by decide +kernel) rfl

private theorem checkedNode1612 :
    Dead 2 [2,13,5,12,15,3,0,9,10] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,9,10] [[1,6,12,15,17,1,0,4,15]]
    (by decide +kernel) (dead_all_cons checkedNode1611 rfl)

private theorem checkedNode1613 :
    Dead 1 [1,6,12,15,17,1,0,7,5] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,7,5] []
    (by decide +kernel) rfl

private theorem checkedNode1614 :
    Dead 2 [2,13,5,12,15,3,0,14,10] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,14,10] [[1,6,12,15,17,1,0,7,5]]
    (by decide +kernel) (dead_all_cons checkedNode1613 rfl)

private theorem checkedNode1615 :
    Dead 3 [5,6,12,5,11,7,1,9,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,9,1] [[2,13,5,12,15,3,0,9,10],[2,13,5,12,15,3,0,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1612 (dead_all_cons checkedNode1614 rfl))

private theorem checkedNode1616 :
    Dead 4 [10,13,4,12,2,15,2,18,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,18,3] [[5,6,12,5,11,7,1,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1615 rfl)

private theorem checkedNode1617 :
    Dead 2 [2,13,5,12,15,3,0,9,11] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,9,11] [[1,6,12,15,17,1,0,4,15]]
    (by decide +kernel) (dead_all_cons checkedNode1611 rfl)

private theorem checkedNode1618 :
    Dead 3 [5,6,12,5,11,7,1,9,2] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,9,2] [[2,13,5,12,15,3,0,9,11],[2,13,5,12,15,3,0,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1617 (dead_all_cons checkedNode1614 rfl))

private theorem checkedNode1619 :
    Dead 4 [10,13,4,12,2,15,2,18,4] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,18,4] [[5,6,12,5,11,7,1,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1618 rfl)

private theorem checkedNode1620 :
    Dead 1 [1,6,12,15,17,1,0,4,16] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,4,16] []
    (by decide +kernel) rfl

private theorem checkedNode1621 :
    Dead 2 [2,13,5,12,15,3,0,9,13] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,9,13] [[1,6,12,15,17,1,0,4,16]]
    (by decide +kernel) (dead_all_cons checkedNode1620 rfl)

private theorem checkedNode1622 :
    Dead 1 [1,6,12,15,17,1,0,7,6] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,0,7,6] []
    (by decide +kernel) rfl

private theorem checkedNode1623 :
    Dead 2 [2,13,5,12,15,3,0,14,12] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,0,14,12] [[1,6,12,15,17,1,0,7,6]]
    (by decide +kernel) (dead_all_cons checkedNode1622 rfl)

private theorem checkedNode1624 :
    Dead 3 [5,6,12,5,11,7,1,9,6] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,1,9,6] [[2,13,5,12,15,3,0,9,13],[2,13,5,12,15,3,0,14,12]]
    (by decide +kernel) (dead_all_cons checkedNode1621 (dead_all_cons checkedNode1623 rfl))

private theorem checkedNode1625 :
    Dead 4 [10,13,4,12,2,15,2,18,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,18,12] [[5,6,12,5,11,7,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1624 rfl)

private theorem checkedNode1626 :
    Dead 4 [10,13,4,12,2,15,2,18,13] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,2,18,13] [[5,6,12,5,11,7,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1624 rfl)

private theorem checkedNode1627 :
    Dead 1 [1,6,12,15,17,1,1,8,0] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,1,8,0] []
    (by decide +kernel) rfl

private theorem checkedNode1628 :
    Dead 2 [2,13,5,12,15,3,2,16,1] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,2,16,1] [[1,6,12,15,17,1,1,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode1627 rfl)

private theorem checkedNode1629 :
    Dead 3 [5,6,12,5,11,7,5,12,4] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,5,12,4] [[2,13,5,12,15,3,2,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode1628 rfl)

private theorem checkedNode1630 :
    Dead 4 [10,13,4,12,2,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,4,10] [[5,6,12,5,11,7,5,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode1629 rfl)

private theorem checkedNode1631 :
    Dead 1 [1,6,12,15,17,1,1,8,1] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,1,8,1] []
    (by decide +kernel) rfl

private theorem checkedNode1632 :
    Dead 2 [2,13,5,12,15,3,2,16,2] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,2,16,2] [[1,6,12,15,17,1,1,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1631 rfl)

private theorem checkedNode1633 :
    Dead 3 [5,6,12,5,11,7,5,12,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,5,12,5] [[2,13,5,12,15,3,2,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode1632 rfl)

private theorem checkedNode1634 :
    Dead 4 [10,13,4,12,2,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,4,11] [[5,6,12,5,11,7,5,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode1633 rfl)

private theorem checkedNode1635 :
    Dead 1 [1,6,12,15,17,1,1,8,10] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,1,8,10] []
    (by decide +kernel) rfl

private theorem checkedNode1636 :
    Dead 2 [2,13,5,12,15,3,2,17,0] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,2,17,0] [[1,6,12,15,17,1,1,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode1635 rfl)

private theorem checkedNode1637 :
    Dead 3 [5,6,12,5,11,7,5,14,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,5,14,1] [[2,13,5,12,15,3,2,17,0]]
    (by decide +kernel) (dead_all_cons checkedNode1636 rfl)

private theorem checkedNode1638 :
    Dead 4 [10,13,4,12,2,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,8,3] [[5,6,12,5,11,7,5,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1637 rfl)

private theorem checkedNode1639 :
    Dead 2 [2,13,5,12,15,3,2,17,1] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,2,17,1] [[1,6,12,15,17,1,1,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode1635 rfl)

private theorem checkedNode1640 :
    Dead 3 [5,6,12,5,11,7,5,14,4] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,5,14,4] [[2,13,5,12,15,3,2,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode1639 rfl)

private theorem checkedNode1641 :
    Dead 4 [10,13,4,12,2,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,8,10] [[5,6,12,5,11,7,5,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1640 rfl)

private theorem checkedNode1642 :
    Dead 1 [1,6,12,15,17,1,1,8,11] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,1,8,11] []
    (by decide +kernel) rfl

private theorem checkedNode1643 :
    Dead 2 [2,13,5,12,15,3,2,17,2] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,2,17,2] [[1,6,12,15,17,1,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1642 rfl)

private theorem checkedNode1644 :
    Dead 3 [5,6,12,5,11,7,5,14,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,5,14,5] [[2,13,5,12,15,3,2,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode1643 rfl)

private theorem checkedNode1645 :
    Dead 4 [10,13,4,12,2,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,8,11] [[5,6,12,5,11,7,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1644 rfl)

private theorem checkedNode1646 :
    Dead 4 [10,13,4,12,2,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,8,12] [[5,6,12,5,11,7,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1644 rfl)

private theorem checkedNode1647 :
    Dead 1 [1,6,12,15,17,1,1,9,2] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,1,9,2] []
    (by decide +kernel) rfl

private theorem checkedNode1648 :
    Dead 2 [2,13,5,12,15,3,2,18,4] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,2,18,4] [[1,6,12,15,17,1,1,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1647 rfl)

private theorem checkedNode1649 :
    Dead 3 [5,6,12,5,11,7,5,16,10] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,5,16,10] [[2,13,5,12,15,3,2,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode1648 rfl)

private theorem checkedNode1650 :
    Dead 4 [10,13,4,12,2,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,13,1] [[5,6,12,5,11,7,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode1649 rfl)

private theorem checkedNode1651 :
    Dead 4 [10,13,4,12,2,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,13,2] [[5,6,12,5,11,7,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode1649 rfl)

private theorem checkedNode1652 :
    Dead 1 [1,6,12,15,17,1,1,9,3] = true :=
  dead_succ_of_cover 0 [1,6,12,15,17,1,1,9,3] []
    (by decide +kernel) rfl

private theorem checkedNode1653 :
    Dead 2 [2,13,5,12,15,3,2,18,6] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,2,18,6] [[1,6,12,15,17,1,1,9,3]]
    (by decide +kernel) (dead_all_cons checkedNode1652 rfl)

private theorem checkedNode1654 :
    Dead 3 [5,6,12,5,11,7,5,16,14] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,5,16,14] [[2,13,5,12,15,3,2,18,6]]
    (by decide +kernel) (dead_all_cons checkedNode1653 rfl)

private theorem checkedNode1655 :
    Dead 4 [10,13,4,12,2,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,13,10] [[5,6,12,5,11,7,5,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1654 rfl)

private theorem checkedNode1656 :
    Dead 2 [2,13,5,12,15,3,2,18,7] = true :=
  dead_succ_of_cover 1 [2,13,5,12,15,3,2,18,7] [[1,6,12,15,17,1,1,9,3]]
    (by decide +kernel) (dead_all_cons checkedNode1652 rfl)

private theorem checkedNode1657 :
    Dead 3 [5,6,12,5,11,7,5,16,15] = true :=
  dead_succ_of_cover 2 [5,6,12,5,11,7,5,16,15] [[2,13,5,12,15,3,2,18,7]]
    (by decide +kernel) (dead_all_cons checkedNode1656 rfl)

private theorem checkedNode1658 :
    Dead 4 [10,13,4,12,2,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,2,15,11,13,11] [[5,6,12,5,11,7,5,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1657 rfl)

private theorem checkedNode1659 :
    Dead 1 [1,6,12,15,18,2,7,13,2] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,7,13,2] []
    (by decide +kernel) rfl

private theorem checkedNode1660 :
    Dead 2 [2,13,5,12,17,5,15,6,5] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,15,6,5] [[1,6,12,15,18,2,7,13,2]]
    (by decide +kernel) (dead_all_cons checkedNode1659 rfl)

private theorem checkedNode1661 :
    Dead 3 [5,6,12,5,15,12,10,13,10] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,10,13,10] [[2,13,5,12,17,5,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1660 rfl)

private theorem checkedNode1662 :
    Dead 4 [10,13,4,12,11,6,2,8,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,2,8,1] [[5,6,12,5,15,12,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1661 rfl)

private theorem checkedNode1663 :
    Dead 4 [10,13,4,12,11,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,2,8,2] [[5,6,12,5,15,12,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1661 rfl)

private theorem checkedNode1664 :
    Dead 3 [5,6,12,5,15,12,10,13,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,10,13,11] [[2,13,5,12,17,5,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1660 rfl)

private theorem checkedNode1665 :
    Dead 4 [10,13,4,12,11,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,2,8,3] [[5,6,12,5,15,12,10,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode1664 rfl)

private theorem checkedNode1666 :
    Dead 1 [1,6,12,15,18,2,7,13,3] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,7,13,3] []
    (by decide +kernel) rfl

private theorem checkedNode1667 :
    Dead 2 [2,13,5,12,17,5,15,6,7] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,15,6,7] [[1,6,12,15,18,2,7,13,3]]
    (by decide +kernel) (dead_all_cons checkedNode1666 rfl)

private theorem checkedNode1668 :
    Dead 3 [5,6,12,5,15,12,10,13,14] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,10,13,14] [[2,13,5,12,17,5,15,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode1667 rfl)

private theorem checkedNode1669 :
    Dead 4 [10,13,4,12,11,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,2,8,10] [[5,6,12,5,15,12,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode1668 rfl)

private theorem checkedNode1670 :
    Dead 3 [5,6,12,5,15,12,10,13,15] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,10,13,15] [[2,13,5,12,17,5,15,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode1667 rfl)

private theorem checkedNode1671 :
    Dead 4 [10,13,4,12,11,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,2,8,11] [[5,6,12,5,15,12,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1670 rfl)

private theorem checkedNode1672 :
    Dead 4 [10,13,4,12,11,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,2,8,12] [[5,6,12,5,15,12,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1670 rfl)

private theorem checkedNode1673 :
    Dead 1 [1,6,12,15,18,2,7,13,4] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,7,13,4] []
    (by decide +kernel) rfl

private theorem checkedNode1674 :
    Dead 2 [2,13,5,12,17,5,15,6,10] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,15,6,10] [[1,6,12,15,18,2,7,13,4]]
    (by decide +kernel) (dead_all_cons checkedNode1673 rfl)

private theorem checkedNode1675 :
    Dead 3 [5,6,12,5,15,12,10,14,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,10,14,1] [[2,13,5,12,17,5,15,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode1674 rfl)

private theorem checkedNode1676 :
    Dead 4 [10,13,4,12,11,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,2,9,3] [[5,6,12,5,15,12,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1675 rfl)

private theorem checkedNode1677 :
    Dead 4 [10,13,4,12,11,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,2,9,4] [[5,6,12,5,15,12,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1675 rfl)

private theorem checkedNode1678 :
    Dead 1 [1,6,12,15,18,2,8,15,11] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,15,11] []
    (by decide +kernel) rfl

private theorem checkedNode1679 :
    Dead 2 [2,13,5,12,17,5,17,11,4] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,11,4] [[1,6,12,15,18,2,8,15,11]]
    (by decide +kernel) (dead_all_cons checkedNode1678 rfl)

private theorem checkedNode1680 :
    Dead 3 [5,6,12,5,15,12,15,3,10] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,3,10] [[2,13,5,12,17,5,17,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode1679 rfl)

private theorem checkedNode1681 :
    Dead 4 [10,13,4,12,11,6,11,8,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,8,1] [[5,6,12,5,15,12,15,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode1680 rfl)

private theorem checkedNode1682 :
    Dead 1 [1,6,12,15,18,2,8,15,12] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,15,12] []
    (by decide +kernel) rfl

private theorem checkedNode1683 :
    Dead 2 [2,13,5,12,17,5,17,11,5] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,11,5] [[1,6,12,15,18,2,8,15,12]]
    (by decide +kernel) (dead_all_cons checkedNode1682 rfl)

private theorem checkedNode1684 :
    Dead 3 [5,6,12,5,15,12,15,3,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,3,11] [[2,13,5,12,17,5,17,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode1683 rfl)

private theorem checkedNode1685 :
    Dead 4 [10,13,4,12,11,6,11,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,8,2] [[5,6,12,5,15,12,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1684 rfl)

private theorem checkedNode1686 :
    Dead 4 [10,13,4,12,11,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,8,3] [[5,6,12,5,15,12,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode1684 rfl)

private theorem checkedNode1687 :
    Dead 1 [1,6,12,15,18,2,8,15,13] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,15,13] []
    (by decide +kernel) rfl

private theorem checkedNode1688 :
    Dead 2 [2,13,5,12,17,5,17,11,7] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,11,7] [[1,6,12,15,18,2,8,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode1687 rfl)

private theorem checkedNode1689 :
    Dead 3 [5,6,12,5,15,12,15,3,15] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,3,15] [[2,13,5,12,17,5,17,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode1688 rfl)

private theorem checkedNode1690 :
    Dead 4 [10,13,4,12,11,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,8,10] [[5,6,12,5,15,12,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode1689 rfl)

private theorem checkedNode1691 :
    Dead 4 [10,13,4,12,11,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,8,11] [[5,6,12,5,15,12,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode1689 rfl)

private theorem checkedNode1692 :
    Dead 3 [5,6,12,5,15,12,15,3,16] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,3,16] [[2,13,5,12,17,5,17,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode1688 rfl)

private theorem checkedNode1693 :
    Dead 4 [10,13,4,12,11,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,8,12] [[5,6,12,5,15,12,15,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode1692 rfl)

private theorem checkedNode1694 :
    Dead 1 [1,6,12,15,18,2,8,16,4] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,16,4] []
    (by decide +kernel) rfl

private theorem checkedNode1695 :
    Dead 1 [1,6,12,15,18,2,8,16,9] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,16,9] []
    (by decide +kernel) rfl

private theorem checkedNode1696 :
    Dead 2 [2,13,5,12,17,5,17,12,9] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,12,9] [[1,6,12,15,18,2,8,16,4],[1,6,12,15,18,2,8,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode1694 (dead_all_cons checkedNode1695 rfl))

private theorem checkedNode1697 :
    Dead 3 [5,6,12,5,15,12,15,6,0] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,6,0] [[2,13,5,12,17,5,17,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode1696 rfl)

private theorem checkedNode1698 :
    Dead 4 [10,13,4,12,11,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,13,1] [[5,6,12,5,15,12,15,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode1697 rfl)

private theorem checkedNode1699 :
    Dead 2 [2,13,5,12,17,5,17,12,10] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,12,10] [[1,6,12,15,18,2,8,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode1694 rfl)

private theorem checkedNode1700 :
    Dead 3 [5,6,12,5,15,12,15,6,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,6,1] [[2,13,5,12,17,5,17,12,10]]
    (by decide +kernel) (dead_all_cons checkedNode1699 rfl)

private theorem checkedNode1701 :
    Dead 4 [10,13,4,12,11,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,13,2] [[5,6,12,5,15,12,15,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode1700 rfl)

private theorem checkedNode1702 :
    Dead 1 [1,6,12,15,18,2,8,16,5] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,16,5] []
    (by decide +kernel) rfl

private theorem checkedNode1703 :
    Dead 2 [2,13,5,12,17,5,17,12,12] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,12,12] [[1,6,12,15,18,2,8,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode1702 rfl)

private theorem checkedNode1704 :
    Dead 3 [5,6,12,5,15,12,15,6,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,6,5] [[2,13,5,12,17,5,17,12,12]]
    (by decide +kernel) (dead_all_cons checkedNode1703 rfl)

private theorem checkedNode1705 :
    Dead 4 [10,13,4,12,11,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,13,10] [[5,6,12,5,15,12,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1704 rfl)

private theorem checkedNode1706 :
    Dead 4 [10,13,4,12,11,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,13,11] [[5,6,12,5,15,12,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1704 rfl)

private theorem checkedNode1707 :
    Dead 1 [1,6,12,15,18,2,8,16,14] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode1708 :
    Dead 2 [2,13,5,12,17,5,17,13,9] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,13,9] [[1,6,12,15,18,2,8,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1707 rfl)

private theorem checkedNode1709 :
    Dead 3 [5,6,12,5,15,12,15,8,0] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,8,0] [[2,13,5,12,17,5,17,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode1708 rfl)

private theorem checkedNode1710 :
    Dead 4 [10,13,4,12,11,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,17,1] [[5,6,12,5,15,12,15,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode1709 rfl)

private theorem checkedNode1711 :
    Dead 2 [2,13,5,12,17,5,17,13,10] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,13,10] [[1,6,12,15,18,2,8,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1707 rfl)

private theorem checkedNode1712 :
    Dead 3 [5,6,12,5,15,12,15,8,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,8,1] [[2,13,5,12,17,5,17,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1711 rfl)

private theorem checkedNode1713 :
    Dead 4 [10,13,4,12,11,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,17,2] [[5,6,12,5,15,12,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1712 rfl)

private theorem checkedNode1714 :
    Dead 4 [10,13,4,12,11,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,17,3] [[5,6,12,5,15,12,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode1712 rfl)

private theorem checkedNode1715 :
    Dead 1 [1,6,12,15,18,2,8,16,15] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode1716 :
    Dead 2 [2,13,5,12,17,5,17,13,12] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,13,12] [[1,6,12,15,18,2,8,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1715 rfl)

private theorem checkedNode1717 :
    Dead 3 [5,6,12,5,15,12,15,8,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,8,5] [[2,13,5,12,17,5,17,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode1716 rfl)

private theorem checkedNode1718 :
    Dead 4 [10,13,4,12,11,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,17,10] [[5,6,12,5,15,12,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1717 rfl)

private theorem checkedNode1719 :
    Dead 4 [10,13,4,12,11,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,17,11] [[5,6,12,5,15,12,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1717 rfl)

private theorem checkedNode1720 :
    Dead 3 [5,6,12,5,15,12,15,8,6] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,8,6] [[2,13,5,12,17,5,17,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode1716 rfl)

private theorem checkedNode1721 :
    Dead 4 [10,13,4,12,11,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,17,12] [[5,6,12,5,15,12,15,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode1720 rfl)

private theorem checkedNode1722 :
    Dead 1 [1,6,12,15,18,2,8,16,17] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,16,17] []
    (by decide +kernel) rfl

private theorem checkedNode1723 :
    Dead 2 [2,13,5,12,17,5,17,13,15] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,13,15] [[1,6,12,15,18,2,8,16,17]]
    (by decide +kernel) (dead_all_cons checkedNode1722 rfl)

private theorem checkedNode1724 :
    Dead 3 [5,6,12,5,15,12,15,8,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,8,11] [[2,13,5,12,17,5,17,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1723 rfl)

private theorem checkedNode1725 :
    Dead 4 [10,13,4,12,11,6,11,18,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,18,3] [[5,6,12,5,15,12,15,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1724 rfl)

private theorem checkedNode1726 :
    Dead 3 [5,6,12,5,15,12,15,8,12] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,8,12] [[2,13,5,12,17,5,17,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1723 rfl)

private theorem checkedNode1727 :
    Dead 4 [10,13,4,12,11,6,11,18,4] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,18,4] [[5,6,12,5,15,12,15,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode1726 rfl)

private theorem checkedNode1728 :
    Dead 1 [1,6,12,15,18,2,8,16,18] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,2,8,16,18] []
    (by decide +kernel) rfl

private theorem checkedNode1729 :
    Dead 2 [2,13,5,12,17,5,17,13,17] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,5,17,13,17] [[1,6,12,15,18,2,8,16,18]]
    (by decide +kernel) (dead_all_cons checkedNode1728 rfl)

private theorem checkedNode1730 :
    Dead 3 [5,6,12,5,15,12,15,8,16] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,12,15,8,16] [[2,13,5,12,17,5,17,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode1729 rfl)

private theorem checkedNode1731 :
    Dead 4 [10,13,4,12,11,6,11,18,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,18,12] [[5,6,12,5,15,12,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1730 rfl)

private theorem checkedNode1732 :
    Dead 4 [10,13,4,12,11,6,11,18,13] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,6,11,18,13] [[5,6,12,5,15,12,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1730 rfl)

private theorem checkedNode1733 :
    Dead 1 [1,6,12,15,18,3,10,2,10] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,2,10] []
    (by decide +kernel) rfl

private theorem checkedNode1734 :
    Dead 2 [2,13,5,12,17,8,0,6,0] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,6,0] [[1,6,12,15,18,3,10,2,10]]
    (by decide +kernel) (dead_all_cons checkedNode1733 rfl)

private theorem checkedNode1735 :
    Dead 3 [5,6,12,5,15,17,0,12,0] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,12,0] [[2,13,5,12,17,8,0,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode1734 rfl)

private theorem checkedNode1736 :
    Dead 4 [10,13,4,12,11,15,2,4,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,4,1] [[5,6,12,5,15,17,0,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode1735 rfl)

private theorem checkedNode1737 :
    Dead 4 [10,13,4,12,11,15,2,4,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,4,2] [[5,6,12,5,15,17,0,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode1735 rfl)

private theorem checkedNode1738 :
    Dead 1 [1,6,12,15,18,3,10,2,11] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,2,11] []
    (by decide +kernel) rfl

private theorem checkedNode1739 :
    Dead 2 [2,13,5,12,17,8,0,6,2] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,6,2] [[1,6,12,15,18,3,10,2,11]]
    (by decide +kernel) (dead_all_cons checkedNode1738 rfl)

private theorem checkedNode1740 :
    Dead 3 [5,6,12,5,15,17,0,12,4] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,12,4] [[2,13,5,12,17,8,0,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode1739 rfl)

private theorem checkedNode1741 :
    Dead 4 [10,13,4,12,11,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,4,10] [[5,6,12,5,15,17,0,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode1740 rfl)

private theorem checkedNode1742 :
    Dead 3 [5,6,12,5,15,17,0,12,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,12,5] [[2,13,5,12,17,8,0,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode1739 rfl)

private theorem checkedNode1743 :
    Dead 4 [10,13,4,12,11,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,4,11] [[5,6,12,5,15,17,0,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode1742 rfl)

private theorem checkedNode1744 :
    Dead 1 [1,6,12,15,18,3,10,3,0] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,3,0] []
    (by decide +kernel) rfl

private theorem checkedNode1745 :
    Dead 2 [2,13,5,12,17,8,0,7,0] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,7,0] [[1,6,12,15,18,3,10,3,0]]
    (by decide +kernel) (dead_all_cons checkedNode1744 rfl)

private theorem checkedNode1746 :
    Dead 3 [5,6,12,5,15,17,0,14,0] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,14,0] [[2,13,5,12,17,8,0,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode1745 rfl)

private theorem checkedNode1747 :
    Dead 4 [10,13,4,12,11,15,2,8,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,8,1] [[5,6,12,5,15,17,0,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode1746 rfl)

private theorem checkedNode1748 :
    Dead 4 [10,13,4,12,11,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,8,2] [[5,6,12,5,15,17,0,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode1746 rfl)

private theorem checkedNode1749 :
    Dead 3 [5,6,12,5,15,17,0,14,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,14,1] [[2,13,5,12,17,8,0,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode1745 rfl)

private theorem checkedNode1750 :
    Dead 4 [10,13,4,12,11,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,8,3] [[5,6,12,5,15,17,0,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1749 rfl)

private theorem checkedNode1751 :
    Dead 1 [1,6,12,15,18,3,10,3,1] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,3,1] []
    (by decide +kernel) rfl

private theorem checkedNode1752 :
    Dead 2 [2,13,5,12,17,8,0,7,2] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,7,2] [[1,6,12,15,18,3,10,3,1]]
    (by decide +kernel) (dead_all_cons checkedNode1751 rfl)

private theorem checkedNode1753 :
    Dead 3 [5,6,12,5,15,17,0,14,4] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,14,4] [[2,13,5,12,17,8,0,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode1752 rfl)

private theorem checkedNode1754 :
    Dead 4 [10,13,4,12,11,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,8,10] [[5,6,12,5,15,17,0,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1753 rfl)

private theorem checkedNode1755 :
    Dead 3 [5,6,12,5,15,17,0,14,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,14,5] [[2,13,5,12,17,8,0,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode1752 rfl)

private theorem checkedNode1756 :
    Dead 4 [10,13,4,12,11,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,8,11] [[5,6,12,5,15,17,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1755 rfl)

private theorem checkedNode1757 :
    Dead 4 [10,13,4,12,11,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,8,12] [[5,6,12,5,15,17,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1755 rfl)

private theorem checkedNode1758 :
    Dead 1 [1,6,12,15,18,3,10,1,17] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,1,17] []
    (by decide +kernel) rfl

private theorem checkedNode1759 :
    Dead 2 [2,13,5,12,17,8,0,4,15] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,4,15] [[1,6,12,15,18,3,10,1,17]]
    (by decide +kernel) (dead_all_cons checkedNode1758 rfl)

private theorem checkedNode1760 :
    Dead 3 [5,6,12,5,15,17,0,9,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,9,11] [[2,13,5,12,17,8,0,4,15]]
    (by decide +kernel) (dead_all_cons checkedNode1759 rfl)

private theorem checkedNode1761 :
    Dead 1 [1,6,12,15,18,3,10,3,2] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,3,2] []
    (by decide +kernel) rfl

private theorem checkedNode1762 :
    Dead 2 [2,13,5,12,17,8,0,7,5] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,7,5] [[1,6,12,15,18,3,10,3,2]]
    (by decide +kernel) (dead_all_cons checkedNode1761 rfl)

private theorem checkedNode1763 :
    Dead 3 [5,6,12,5,15,17,0,14,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,14,11] [[2,13,5,12,17,8,0,7,5]]
    (by decide +kernel) (dead_all_cons checkedNode1762 rfl)

private theorem checkedNode1764 :
    Dead 4 [10,13,4,12,11,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,9,3] [[5,6,12,5,15,17,0,9,11],[5,6,12,5,15,17,0,14,11]]
    (by decide +kernel) (dead_all_cons checkedNode1760 (dead_all_cons checkedNode1763 rfl))

private theorem checkedNode1765 :
    Dead 1 [1,6,12,15,18,3,10,1,18] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,1,18] []
    (by decide +kernel) rfl

private theorem checkedNode1766 :
    Dead 2 [2,13,5,12,17,8,0,4,16] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,4,16] [[1,6,12,15,18,3,10,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode1765 rfl)

private theorem checkedNode1767 :
    Dead 3 [5,6,12,5,15,17,0,9,12] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,9,12] [[2,13,5,12,17,8,0,4,16]]
    (by decide +kernel) (dead_all_cons checkedNode1766 rfl)

private theorem checkedNode1768 :
    Dead 4 [10,13,4,12,11,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,9,4] [[5,6,12,5,15,17,0,9,12],[5,6,12,5,15,17,0,14,11]]
    (by decide +kernel) (dead_all_cons checkedNode1767 (dead_all_cons checkedNode1763 rfl))

private theorem checkedNode1769 :
    Dead 1 [1,6,12,15,18,3,10,3,12] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,3,12] []
    (by decide +kernel) rfl

private theorem checkedNode1770 :
    Dead 2 [2,13,5,12,17,8,0,8,5] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,8,5] [[1,6,12,15,18,3,10,3,12]]
    (by decide +kernel) (dead_all_cons checkedNode1769 rfl)

private theorem checkedNode1771 :
    Dead 3 [5,6,12,5,15,17,0,16,10] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,16,10] [[2,13,5,12,17,8,0,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode1770 rfl)

private theorem checkedNode1772 :
    Dead 4 [10,13,4,12,11,15,2,13,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,13,1] [[5,6,12,5,15,17,0,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode1771 rfl)

private theorem checkedNode1773 :
    Dead 4 [10,13,4,12,11,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,13,2] [[5,6,12,5,15,17,0,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode1771 rfl)

private theorem checkedNode1774 :
    Dead 1 [1,6,12,15,18,3,10,3,13] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,10,3,13] []
    (by decide +kernel) rfl

private theorem checkedNode1775 :
    Dead 2 [2,13,5,12,17,8,0,8,7] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,0,8,7] [[1,6,12,15,18,3,10,3,13]]
    (by decide +kernel) (dead_all_cons checkedNode1774 rfl)

private theorem checkedNode1776 :
    Dead 3 [5,6,12,5,15,17,0,16,14] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,16,14] [[2,13,5,12,17,8,0,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode1775 rfl)

private theorem checkedNode1777 :
    Dead 4 [10,13,4,12,11,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,13,10] [[5,6,12,5,15,17,0,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1776 rfl)

private theorem checkedNode1778 :
    Dead 3 [5,6,12,5,15,17,0,16,15] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,0,16,15] [[2,13,5,12,17,8,0,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode1775 rfl)

private theorem checkedNode1779 :
    Dead 4 [10,13,4,12,11,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,2,13,11] [[5,6,12,5,15,17,0,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1778 rfl)

private theorem checkedNode1780 :
    Dead 1 [1,6,12,15,18,3,11,5,0] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,11,5,0] []
    (by decide +kernel) rfl

private theorem checkedNode1781 :
    Dead 2 [2,13,5,12,17,8,2,11,0] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,2,11,0] [[1,6,12,15,18,3,11,5,0]]
    (by decide +kernel) (dead_all_cons checkedNode1780 rfl)

private theorem checkedNode1782 :
    Dead 3 [5,6,12,5,15,17,5,2,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,5,2,1] [[2,13,5,12,17,8,2,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode1781 rfl)

private theorem checkedNode1783 :
    Dead 4 [10,13,4,12,11,15,11,4,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,4,2] [[5,6,12,5,15,17,5,2,1]]
    (by decide +kernel) (dead_all_cons checkedNode1782 rfl)

private theorem checkedNode1784 :
    Dead 1 [1,6,12,15,18,3,11,5,1] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,11,5,1] []
    (by decide +kernel) rfl

private theorem checkedNode1785 :
    Dead 2 [2,13,5,12,17,8,2,11,2] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,2,11,2] [[1,6,12,15,18,3,11,5,1]]
    (by decide +kernel) (dead_all_cons checkedNode1784 rfl)

private theorem checkedNode1786 :
    Dead 3 [5,6,12,5,15,17,5,2,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,5,2,5] [[2,13,5,12,17,8,2,11,2]]
    (by decide +kernel) (dead_all_cons checkedNode1785 rfl)

private theorem checkedNode1787 :
    Dead 4 [10,13,4,12,11,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,4,10] [[5,6,12,5,15,17,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1786 rfl)

private theorem checkedNode1788 :
    Dead 4 [10,13,4,12,11,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,4,11] [[5,6,12,5,15,17,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1786 rfl)

private theorem checkedNode1789 :
    Dead 1 [1,6,12,15,18,3,11,5,10] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,11,5,10] []
    (by decide +kernel) rfl

private theorem checkedNode1790 :
    Dead 2 [2,13,5,12,17,8,2,12,0] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,2,12,0] [[1,6,12,15,18,3,11,5,10]]
    (by decide +kernel) (dead_all_cons checkedNode1789 rfl)

private theorem checkedNode1791 :
    Dead 3 [5,6,12,5,15,17,5,4,1] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,5,4,1] [[2,13,5,12,17,8,2,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode1790 rfl)

private theorem checkedNode1792 :
    Dead 4 [10,13,4,12,11,15,11,8,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,8,2] [[5,6,12,5,15,17,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1791 rfl)

private theorem checkedNode1793 :
    Dead 4 [10,13,4,12,11,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,8,3] [[5,6,12,5,15,17,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1791 rfl)

private theorem checkedNode1794 :
    Dead 1 [1,6,12,15,18,3,11,5,11] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,11,5,11] []
    (by decide +kernel) rfl

private theorem checkedNode1795 :
    Dead 2 [2,13,5,12,17,8,2,12,2] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,2,12,2] [[1,6,12,15,18,3,11,5,11]]
    (by decide +kernel) (dead_all_cons checkedNode1794 rfl)

private theorem checkedNode1796 :
    Dead 3 [5,6,12,5,15,17,5,4,5] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,5,4,5] [[2,13,5,12,17,8,2,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode1795 rfl)

private theorem checkedNode1797 :
    Dead 4 [10,13,4,12,11,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,8,10] [[5,6,12,5,15,17,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1796 rfl)

private theorem checkedNode1798 :
    Dead 4 [10,13,4,12,11,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,8,11] [[5,6,12,5,15,17,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1796 rfl)

private theorem checkedNode1799 :
    Dead 3 [5,6,12,5,15,17,5,4,6] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,5,4,6] [[2,13,5,12,17,8,2,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode1795 rfl)

private theorem checkedNode1800 :
    Dead 4 [10,13,4,12,11,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,8,12] [[5,6,12,5,15,17,5,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode1799 rfl)

private theorem checkedNode1801 :
    Dead 1 [1,6,12,15,18,3,11,6,2] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,11,6,2] []
    (by decide +kernel) rfl

private theorem checkedNode1802 :
    Dead 2 [2,13,5,12,17,8,2,13,4] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,2,13,4] [[1,6,12,15,18,3,11,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode1801 rfl)

private theorem checkedNode1803 :
    Dead 3 [5,6,12,5,15,17,5,6,10] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,5,6,10] [[2,13,5,12,17,8,2,13,4]]
    (by decide +kernel) (dead_all_cons checkedNode1802 rfl)

private theorem checkedNode1804 :
    Dead 4 [10,13,4,12,11,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,13,1] [[5,6,12,5,15,17,5,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode1803 rfl)

private theorem checkedNode1805 :
    Dead 2 [2,13,5,12,17,8,2,13,5] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,2,13,5] [[1,6,12,15,18,3,11,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode1801 rfl)

private theorem checkedNode1806 :
    Dead 3 [5,6,12,5,15,17,5,6,11] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,5,6,11] [[2,13,5,12,17,8,2,13,5]]
    (by decide +kernel) (dead_all_cons checkedNode1805 rfl)

private theorem checkedNode1807 :
    Dead 4 [10,13,4,12,11,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,13,2] [[5,6,12,5,15,17,5,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode1806 rfl)

private theorem checkedNode1808 :
    Dead 1 [1,6,12,15,18,3,11,6,3] = true :=
  dead_succ_of_cover 0 [1,6,12,15,18,3,11,6,3] []
    (by decide +kernel) rfl

private theorem checkedNode1809 :
    Dead 2 [2,13,5,12,17,8,2,13,7] = true :=
  dead_succ_of_cover 1 [2,13,5,12,17,8,2,13,7] [[1,6,12,15,18,3,11,6,3]]
    (by decide +kernel) (dead_all_cons checkedNode1808 rfl)

private theorem checkedNode1810 :
    Dead 3 [5,6,12,5,15,17,5,6,15] = true :=
  dead_succ_of_cover 2 [5,6,12,5,15,17,5,6,15] [[2,13,5,12,17,8,2,13,7]]
    (by decide +kernel) (dead_all_cons checkedNode1809 rfl)

private theorem checkedNode1811 :
    Dead 4 [10,13,4,12,11,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,13,10] [[5,6,12,5,15,17,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1810 rfl)

private theorem checkedNode1812 :
    Dead 4 [10,13,4,12,11,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,4,12,11,15,11,13,11] [[5,6,12,5,15,17,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1810 rfl)

private theorem checkedNode1813 :
    Dead 1 [1,6,13,17,4,8,1,0,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,0,10] []
    (by decide +kernel) rfl

private theorem checkedNode1814 :
    Dead 1 [1,6,13,17,9,7,11,0,0] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,0,0] []
    (by decide +kernel) rfl

private theorem checkedNode1815 :
    Dead 2 [2,13,7,15,9,16,2,1,0] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,1,0] [[1,6,13,17,4,8,1,0,10],[1,6,13,17,9,7,11,0,0]]
    (by decide +kernel) (dead_all_cons checkedNode1813 (dead_all_cons checkedNode1814 rfl))

private theorem checkedNode1816 :
    Dead 3 [5,6,16,11,0,13,5,2,0] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,2,0] [[2,13,7,15,9,16,2,1,0]]
    (by decide +kernel) (dead_all_cons checkedNode1815 rfl)

private theorem checkedNode1817 :
    Dead 4 [10,13,13,3,2,6,11,4,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,4,1] [[5,6,16,11,0,13,5,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode1816 rfl)

private theorem checkedNode1818 :
    Dead 3 [5,6,16,11,0,13,5,2,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,2,1] [[2,13,7,15,9,16,2,1,0]]
    (by decide +kernel) (dead_all_cons checkedNode1815 rfl)

private theorem checkedNode1819 :
    Dead 4 [10,13,13,3,2,6,11,4,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,4,2] [[5,6,16,11,0,13,5,2,1]]
    (by decide +kernel) (dead_all_cons checkedNode1818 rfl)

private theorem checkedNode1820 :
    Dead 1 [1,6,13,17,4,8,1,0,11] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,0,11] []
    (by decide +kernel) rfl

private theorem checkedNode1821 :
    Dead 1 [1,6,13,17,9,7,11,0,1] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,0,1] []
    (by decide +kernel) rfl

private theorem checkedNode1822 :
    Dead 2 [2,13,7,15,9,16,2,1,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,1,2] [[1,6,13,17,4,8,1,0,11],[1,6,13,17,9,7,11,0,1]]
    (by decide +kernel) (dead_all_cons checkedNode1820 (dead_all_cons checkedNode1821 rfl))

private theorem checkedNode1823 :
    Dead 3 [5,6,16,11,0,13,5,2,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,2,5] [[2,13,7,15,9,16,2,1,2]]
    (by decide +kernel) (dead_all_cons checkedNode1822 rfl)

private theorem checkedNode1824 :
    Dead 4 [10,13,13,3,2,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,4,10] [[5,6,16,11,0,13,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1823 rfl)

private theorem checkedNode1825 :
    Dead 4 [10,13,13,3,2,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,4,11] [[5,6,16,11,0,13,5,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1823 rfl)

private theorem checkedNode1826 :
    Dead 1 [1,6,13,17,4,8,1,1,0] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,1,0] []
    (by decide +kernel) rfl

private theorem checkedNode1827 :
    Dead 1 [1,6,13,17,9,7,11,0,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,0,10] []
    (by decide +kernel) rfl

private theorem checkedNode1828 :
    Dead 2 [2,13,7,15,9,16,2,2,0] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,2,0] [[1,6,13,17,4,8,1,1,0],[1,6,13,17,9,7,11,0,10]]
    (by decide +kernel) (dead_all_cons checkedNode1826 (dead_all_cons checkedNode1827 rfl))

private theorem checkedNode1829 :
    Dead 3 [5,6,16,11,0,13,5,4,0] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,4,0] [[2,13,7,15,9,16,2,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode1828 rfl)

private theorem checkedNode1830 :
    Dead 4 [10,13,13,3,2,6,11,8,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,8,1] [[5,6,16,11,0,13,5,4,0]]
    (by decide +kernel) (dead_all_cons checkedNode1829 rfl)

private theorem checkedNode1831 :
    Dead 3 [5,6,16,11,0,13,5,4,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,4,1] [[2,13,7,15,9,16,2,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode1828 rfl)

private theorem checkedNode1832 :
    Dead 4 [10,13,13,3,2,6,11,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,8,2] [[5,6,16,11,0,13,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1831 rfl)

private theorem checkedNode1833 :
    Dead 4 [10,13,13,3,2,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,8,3] [[5,6,16,11,0,13,5,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1831 rfl)

private theorem checkedNode1834 :
    Dead 1 [1,6,13,17,4,8,1,1,1] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,1,1] []
    (by decide +kernel) rfl

private theorem checkedNode1835 :
    Dead 1 [1,6,13,17,9,7,11,0,11] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,0,11] []
    (by decide +kernel) rfl

private theorem checkedNode1836 :
    Dead 2 [2,13,7,15,9,16,2,2,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,2,2] [[1,6,13,17,4,8,1,1,1],[1,6,13,17,9,7,11,0,11]]
    (by decide +kernel) (dead_all_cons checkedNode1834 (dead_all_cons checkedNode1835 rfl))

private theorem checkedNode1837 :
    Dead 3 [5,6,16,11,0,13,5,4,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,4,5] [[2,13,7,15,9,16,2,2,2]]
    (by decide +kernel) (dead_all_cons checkedNode1836 rfl)

private theorem checkedNode1838 :
    Dead 4 [10,13,13,3,2,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,8,10] [[5,6,16,11,0,13,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1837 rfl)

private theorem checkedNode1839 :
    Dead 4 [10,13,13,3,2,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,8,11] [[5,6,16,11,0,13,5,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1837 rfl)

private theorem checkedNode1840 :
    Dead 2 [2,13,7,15,9,16,2,2,3] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,2,3] [[1,6,13,17,4,8,1,1,1],[1,6,13,17,9,7,11,0,11]]
    (by decide +kernel) (dead_all_cons checkedNode1834 (dead_all_cons checkedNode1835 rfl))

private theorem checkedNode1841 :
    Dead 3 [5,6,16,11,0,13,5,4,6] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,4,6] [[2,13,7,15,9,16,2,2,3]]
    (by decide +kernel) (dead_all_cons checkedNode1840 rfl)

private theorem checkedNode1842 :
    Dead 4 [10,13,13,3,2,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,8,12] [[5,6,16,11,0,13,5,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode1841 rfl)

private theorem checkedNode1843 :
    Dead 1 [1,6,13,17,4,8,1,1,12] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,1,12] []
    (by decide +kernel) rfl

private theorem checkedNode1844 :
    Dead 1 [1,6,13,17,9,7,11,1,2] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,1,2] []
    (by decide +kernel) rfl

private theorem checkedNode1845 :
    Dead 2 [2,13,7,15,9,16,2,3,5] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,3,5] [[1,6,13,17,4,8,1,1,12],[1,6,13,17,9,7,11,1,2]]
    (by decide +kernel) (dead_all_cons checkedNode1843 (dead_all_cons checkedNode1844 rfl))

private theorem checkedNode1846 :
    Dead 3 [5,6,16,11,0,13,5,6,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,6,10] [[2,13,7,15,9,16,2,3,5]]
    (by decide +kernel) (dead_all_cons checkedNode1845 rfl)

private theorem checkedNode1847 :
    Dead 4 [10,13,13,3,2,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,13,1] [[5,6,16,11,0,13,5,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode1846 rfl)

private theorem checkedNode1848 :
    Dead 3 [5,6,16,11,0,13,5,6,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,6,11] [[2,13,7,15,9,16,2,3,5]]
    (by decide +kernel) (dead_all_cons checkedNode1845 rfl)

private theorem checkedNode1849 :
    Dead 4 [10,13,13,3,2,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,13,2] [[5,6,16,11,0,13,5,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode1848 rfl)

private theorem checkedNode1850 :
    Dead 1 [1,6,13,17,4,8,1,1,13] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,1,13] []
    (by decide +kernel) rfl

private theorem checkedNode1851 :
    Dead 1 [1,6,13,17,9,7,11,1,3] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,1,3] []
    (by decide +kernel) rfl

private theorem checkedNode1852 :
    Dead 2 [2,13,7,15,9,16,2,3,7] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,3,7] [[1,6,13,17,4,8,1,1,13],[1,6,13,17,9,7,11,1,3]]
    (by decide +kernel) (dead_all_cons checkedNode1850 (dead_all_cons checkedNode1851 rfl))

private theorem checkedNode1853 :
    Dead 3 [5,6,16,11,0,13,5,6,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,6,15] [[2,13,7,15,9,16,2,3,7]]
    (by decide +kernel) (dead_all_cons checkedNode1852 rfl)

private theorem checkedNode1854 :
    Dead 4 [10,13,13,3,2,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,13,10] [[5,6,16,11,0,13,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1853 rfl)

private theorem checkedNode1855 :
    Dead 4 [10,13,13,3,2,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,13,11] [[5,6,16,11,0,13,5,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1853 rfl)

private theorem checkedNode1856 :
    Dead 1 [1,6,13,17,4,8,1,2,2] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,2,2] []
    (by decide +kernel) rfl

private theorem checkedNode1857 :
    Dead 1 [1,6,13,17,9,7,11,1,12] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,1,12] []
    (by decide +kernel) rfl

private theorem checkedNode1858 :
    Dead 2 [2,13,7,15,9,16,2,4,5] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,4,5] [[1,6,13,17,4,8,1,2,2],[1,6,13,17,9,7,11,1,12]]
    (by decide +kernel) (dead_all_cons checkedNode1856 (dead_all_cons checkedNode1857 rfl))

private theorem checkedNode1859 :
    Dead 3 [5,6,16,11,0,13,5,8,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,8,10] [[2,13,7,15,9,16,2,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1858 rfl)

private theorem checkedNode1860 :
    Dead 4 [10,13,13,3,2,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,17,1] [[5,6,16,11,0,13,5,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode1859 rfl)

private theorem checkedNode1861 :
    Dead 3 [5,6,16,11,0,13,5,8,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,8,11] [[2,13,7,15,9,16,2,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1858 rfl)

private theorem checkedNode1862 :
    Dead 4 [10,13,13,3,2,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,17,2] [[5,6,16,11,0,13,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1861 rfl)

private theorem checkedNode1863 :
    Dead 4 [10,13,13,3,2,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,17,3] [[5,6,16,11,0,13,5,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1861 rfl)

private theorem checkedNode1864 :
    Dead 1 [1,6,13,17,4,8,1,2,3] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,2,3] []
    (by decide +kernel) rfl

private theorem checkedNode1865 :
    Dead 1 [1,6,13,17,9,7,11,1,13] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,1,13] []
    (by decide +kernel) rfl

private theorem checkedNode1866 :
    Dead 2 [2,13,7,15,9,16,2,4,7] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,4,7] [[1,6,13,17,4,8,1,2,3],[1,6,13,17,9,7,11,1,13]]
    (by decide +kernel) (dead_all_cons checkedNode1864 (dead_all_cons checkedNode1865 rfl))

private theorem checkedNode1867 :
    Dead 3 [5,6,16,11,0,13,5,8,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,8,15] [[2,13,7,15,9,16,2,4,7]]
    (by decide +kernel) (dead_all_cons checkedNode1866 rfl)

private theorem checkedNode1868 :
    Dead 4 [10,13,13,3,2,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,17,10] [[5,6,16,11,0,13,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1867 rfl)

private theorem checkedNode1869 :
    Dead 4 [10,13,13,3,2,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,17,11] [[5,6,16,11,0,13,5,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1867 rfl)

private theorem checkedNode1870 :
    Dead 1 [1,6,13,17,4,8,1,2,4] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,2,4] []
    (by decide +kernel) rfl

private theorem checkedNode1871 :
    Dead 1 [1,6,13,17,9,7,11,1,14] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,1,14] []
    (by decide +kernel) rfl

private theorem checkedNode1872 :
    Dead 2 [2,13,7,15,9,16,2,4,8] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,4,8] [[1,6,13,17,4,8,1,2,4],[1,6,13,17,9,7,11,1,14]]
    (by decide +kernel) (dead_all_cons checkedNode1870 (dead_all_cons checkedNode1871 rfl))

private theorem checkedNode1873 :
    Dead 3 [5,6,16,11,0,13,5,8,16] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,8,16] [[2,13,7,15,9,16,2,4,8]]
    (by decide +kernel) (dead_all_cons checkedNode1872 rfl)

private theorem checkedNode1874 :
    Dead 4 [10,13,13,3,2,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,17,12] [[5,6,16,11,0,13,5,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1873 rfl)

private theorem checkedNode1875 :
    Dead 1 [1,6,13,17,4,8,1,2,5] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,2,5] []
    (by decide +kernel) rfl

private theorem checkedNode1876 :
    Dead 1 [1,6,13,17,9,7,11,1,15] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,1,15] []
    (by decide +kernel) rfl

private theorem checkedNode1877 :
    Dead 2 [2,13,7,15,9,16,2,4,10] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,4,10] [[1,6,13,17,4,8,1,2,5],[1,6,13,17,9,7,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode1875 (dead_all_cons checkedNode1876 rfl))

private theorem checkedNode1878 :
    Dead 3 [5,6,16,11,0,13,5,9,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,9,1] [[2,13,7,15,9,16,2,4,10]]
    (by decide +kernel) (dead_all_cons checkedNode1877 rfl)

private theorem checkedNode1879 :
    Dead 4 [10,13,13,3,2,6,11,18,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,18,3] [[5,6,16,11,0,13,5,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1878 rfl)

private theorem checkedNode1880 :
    Dead 2 [2,13,7,15,9,16,2,4,11] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,4,11] [[1,6,13,17,4,8,1,2,5],[1,6,13,17,9,7,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode1875 (dead_all_cons checkedNode1876 rfl))

private theorem checkedNode1881 :
    Dead 3 [5,6,16,11,0,13,5,9,2] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,9,2] [[2,13,7,15,9,16,2,4,11]]
    (by decide +kernel) (dead_all_cons checkedNode1880 rfl)

private theorem checkedNode1882 :
    Dead 4 [10,13,13,3,2,6,11,18,4] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,18,4] [[5,6,16,11,0,13,5,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1881 rfl)

private theorem checkedNode1883 :
    Dead 1 [1,6,13,17,4,8,1,2,6] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,8,1,2,6] []
    (by decide +kernel) rfl

private theorem checkedNode1884 :
    Dead 1 [1,6,13,17,9,7,11,1,16] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,7,11,1,16] []
    (by decide +kernel) rfl

private theorem checkedNode1885 :
    Dead 2 [2,13,7,15,9,16,2,4,13] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,16,2,4,13] [[1,6,13,17,4,8,1,2,6],[1,6,13,17,9,7,11,1,16]]
    (by decide +kernel) (dead_all_cons checkedNode1883 (dead_all_cons checkedNode1884 rfl))

private theorem checkedNode1886 :
    Dead 3 [5,6,16,11,0,13,5,9,6] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,13,5,9,6] [[2,13,7,15,9,16,2,4,13]]
    (by decide +kernel) (dead_all_cons checkedNode1885 rfl)

private theorem checkedNode1887 :
    Dead 4 [10,13,13,3,2,6,11,18,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,18,12] [[5,6,16,11,0,13,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1886 rfl)

private theorem checkedNode1888 :
    Dead 4 [10,13,13,3,2,6,11,18,13] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,6,11,18,13] [[5,6,16,11,0,13,5,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode1886 rfl)

private theorem checkedNode1889 :
    Dead 1 [1,6,13,17,4,9,2,8,7] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,9,2,8,7] []
    (by decide +kernel) rfl

private theorem checkedNode1890 :
    Dead 1 [1,6,13,17,9,8,12,7,17] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,8,12,7,17] []
    (by decide +kernel) rfl

private theorem checkedNode1891 :
    Dead 2 [2,13,7,15,9,18,4,16,14] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,4,16,14] [[1,6,13,17,4,9,2,8,7],[1,6,13,17,9,8,12,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode1889 (dead_all_cons checkedNode1890 rfl))

private theorem checkedNode1892 :
    Dead 3 [5,6,16,11,0,17,10,13,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,10,13,10] [[2,13,7,15,9,18,4,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1891 rfl)

private theorem checkedNode1893 :
    Dead 4 [10,13,13,3,2,15,2,8,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,2,8,1] [[5,6,16,11,0,17,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1892 rfl)

private theorem checkedNode1894 :
    Dead 4 [10,13,13,3,2,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,2,8,2] [[5,6,16,11,0,17,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode1892 rfl)

private theorem checkedNode1895 :
    Dead 2 [2,13,7,15,9,18,4,16,15] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,4,16,15] [[1,6,13,17,4,9,2,8,7],[1,6,13,17,9,8,12,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode1889 (dead_all_cons checkedNode1890 rfl))

private theorem checkedNode1896 :
    Dead 3 [5,6,16,11,0,17,10,13,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,10,13,11] [[2,13,7,15,9,18,4,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode1895 rfl)

private theorem checkedNode1897 :
    Dead 4 [10,13,13,3,2,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,2,8,3] [[5,6,16,11,0,17,10,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode1896 rfl)

private theorem checkedNode1898 :
    Dead 1 [1,6,13,17,4,9,2,8,8] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,9,2,8,8] []
    (by decide +kernel) rfl

private theorem checkedNode1899 :
    Dead 1 [1,6,13,17,9,8,12,7,18] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,8,12,7,18] []
    (by decide +kernel) rfl

private theorem checkedNode1900 :
    Dead 2 [2,13,7,15,9,18,4,16,16] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,4,16,16] [[1,6,13,17,4,9,2,8,8],[1,6,13,17,9,8,12,7,18]]
    (by decide +kernel) (dead_all_cons checkedNode1898 (dead_all_cons checkedNode1899 rfl))

private theorem checkedNode1901 :
    Dead 3 [5,6,16,11,0,17,10,13,14] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,10,13,14] [[2,13,7,15,9,18,4,16,16]]
    (by decide +kernel) (dead_all_cons checkedNode1900 rfl)

private theorem checkedNode1902 :
    Dead 4 [10,13,13,3,2,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,2,8,10] [[5,6,16,11,0,17,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode1901 rfl)

private theorem checkedNode1903 :
    Dead 2 [2,13,7,15,9,18,4,16,17] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,4,16,17] [[1,6,13,17,4,9,2,8,8],[1,6,13,17,9,8,12,7,18]]
    (by decide +kernel) (dead_all_cons checkedNode1898 (dead_all_cons checkedNode1899 rfl))

private theorem checkedNode1904 :
    Dead 3 [5,6,16,11,0,17,10,13,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,10,13,15] [[2,13,7,15,9,18,4,16,17]]
    (by decide +kernel) (dead_all_cons checkedNode1903 rfl)

private theorem checkedNode1905 :
    Dead 4 [10,13,13,3,2,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,2,8,11] [[5,6,16,11,0,17,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1904 rfl)

private theorem checkedNode1906 :
    Dead 4 [10,13,13,3,2,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,2,8,12] [[5,6,16,11,0,17,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode1904 rfl)

private theorem checkedNode1907 :
    Dead 1 [1,6,13,17,4,9,2,8,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,9,2,8,10] []
    (by decide +kernel) rfl

private theorem checkedNode1908 :
    Dead 1 [1,6,13,17,9,8,12,8,0] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,8,12,8,0] []
    (by decide +kernel) rfl

private theorem checkedNode1909 :
    Dead 2 [2,13,7,15,9,18,4,17,0] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,4,17,0] [[1,6,13,17,4,9,2,8,10],[1,6,13,17,9,8,12,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode1907 (dead_all_cons checkedNode1908 rfl))

private theorem checkedNode1910 :
    Dead 3 [5,6,16,11,0,17,10,14,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,10,14,1] [[2,13,7,15,9,18,4,17,0]]
    (by decide +kernel) (dead_all_cons checkedNode1909 rfl)

private theorem checkedNode1911 :
    Dead 4 [10,13,13,3,2,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,2,9,3] [[5,6,16,11,0,17,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1910 rfl)

private theorem checkedNode1912 :
    Dead 4 [10,13,13,3,2,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,2,9,4] [[5,6,16,11,0,17,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode1910 rfl)

private theorem checkedNode1913 :
    Dead 1 [1,6,13,17,4,9,3,10,7] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,9,3,10,7] []
    (by decide +kernel) rfl

private theorem checkedNode1914 :
    Dead 1 [1,6,13,17,9,8,13,9,17] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,8,13,9,17] []
    (by decide +kernel) rfl

private theorem checkedNode1915 :
    Dead 2 [2,13,7,15,9,18,7,0,15] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,7,0,15] [[1,6,13,17,4,9,3,10,7],[1,6,13,17,9,8,13,9,17]]
    (by decide +kernel) (dead_all_cons checkedNode1913 (dead_all_cons checkedNode1914 rfl))

private theorem checkedNode1916 :
    Dead 3 [5,6,16,11,0,17,15,1,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,15,1,10] [[2,13,7,15,9,18,7,0,15]]
    (by decide +kernel) (dead_all_cons checkedNode1915 rfl)

private theorem checkedNode1917 :
    Dead 4 [10,13,13,3,2,15,11,4,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,11,4,1] [[5,6,16,11,0,17,15,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode1916 rfl)

private theorem checkedNode1918 :
    Dead 3 [5,6,16,11,0,17,15,1,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,15,1,11] [[2,13,7,15,9,18,7,0,15]]
    (by decide +kernel) (dead_all_cons checkedNode1915 rfl)

private theorem checkedNode1919 :
    Dead 4 [10,13,13,3,2,15,11,4,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,11,4,2] [[5,6,16,11,0,17,15,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode1918 rfl)

private theorem checkedNode1920 :
    Dead 1 [1,6,13,17,4,9,3,10,8] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,9,3,10,8] []
    (by decide +kernel) rfl

private theorem checkedNode1921 :
    Dead 1 [1,6,13,17,9,8,13,9,18] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,8,13,9,18] []
    (by decide +kernel) rfl

private theorem checkedNode1922 :
    Dead 2 [2,13,7,15,9,18,7,0,17] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,7,0,17] [[1,6,13,17,4,9,3,10,8],[1,6,13,17,9,8,13,9,18]]
    (by decide +kernel) (dead_all_cons checkedNode1920 (dead_all_cons checkedNode1921 rfl))

private theorem checkedNode1923 :
    Dead 3 [5,6,16,11,0,17,15,1,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,15,1,15] [[2,13,7,15,9,18,7,0,17]]
    (by decide +kernel) (dead_all_cons checkedNode1922 rfl)

private theorem checkedNode1924 :
    Dead 4 [10,13,13,3,2,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,11,4,10] [[5,6,16,11,0,17,15,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode1923 rfl)

private theorem checkedNode1925 :
    Dead 4 [10,13,13,3,2,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,11,4,11] [[5,6,16,11,0,17,15,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode1923 rfl)

private theorem checkedNode1926 :
    Dead 1 [1,6,13,17,4,9,3,11,9] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,9,3,11,9] []
    (by decide +kernel) rfl

private theorem checkedNode1927 :
    Dead 2 [2,13,7,15,9,18,7,3,0] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,7,3,0] [[1,6,13,17,4,9,3,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode1926 rfl)

private theorem checkedNode1928 :
    Dead 3 [5,6,16,11,0,17,15,6,0] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,15,6,0] [[2,13,7,15,9,18,7,3,0]]
    (by decide +kernel) (dead_all_cons checkedNode1927 rfl)

private theorem checkedNode1929 :
    Dead 4 [10,13,13,3,2,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,11,13,1] [[5,6,16,11,0,17,15,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode1928 rfl)

private theorem checkedNode1930 :
    Dead 3 [5,6,16,11,0,17,15,6,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,15,6,1] [[2,13,7,15,9,18,7,3,0]]
    (by decide +kernel) (dead_all_cons checkedNode1927 rfl)

private theorem checkedNode1931 :
    Dead 4 [10,13,13,3,2,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,11,13,2] [[5,6,16,11,0,17,15,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode1930 rfl)

private theorem checkedNode1932 :
    Dead 1 [1,6,13,17,4,9,3,11,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,4,9,3,11,10] []
    (by decide +kernel) rfl

private theorem checkedNode1933 :
    Dead 1 [1,6,13,17,9,8,13,11,0] = true :=
  dead_succ_of_cover 0 [1,6,13,17,9,8,13,11,0] []
    (by decide +kernel) rfl

private theorem checkedNode1934 :
    Dead 2 [2,13,7,15,9,18,7,3,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,9,18,7,3,2] [[1,6,13,17,4,9,3,11,10],[1,6,13,17,9,8,13,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode1932 (dead_all_cons checkedNode1933 rfl))

private theorem checkedNode1935 :
    Dead 3 [5,6,16,11,0,17,15,6,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,0,17,15,6,5] [[2,13,7,15,9,18,7,3,2]]
    (by decide +kernel) (dead_all_cons checkedNode1934 rfl)

private theorem checkedNode1936 :
    Dead 4 [10,13,13,3,2,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,11,13,10] [[5,6,16,11,0,17,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1935 rfl)

private theorem checkedNode1937 :
    Dead 4 [10,13,13,3,2,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,2,15,11,13,11] [[5,6,16,11,0,17,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode1935 rfl)

private theorem checkedNode1938 :
    Dead 1 [1,6,13,17,5,10,9,15,0] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,15,0] []
    (by decide +kernel) rfl

private theorem checkedNode1939 :
    Dead 2 [2,13,7,15,12,1,0,11,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,11,2] [[1,6,13,17,5,10,9,15,0]]
    (by decide +kernel) (dead_all_cons checkedNode1938 rfl)

private theorem checkedNode1940 :
    Dead 3 [5,6,16,11,5,3,1,2,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,2,5] [[2,13,7,15,12,1,0,11,2]]
    (by decide +kernel) (dead_all_cons checkedNode1939 rfl)

private theorem checkedNode1941 :
    Dead 4 [10,13,13,3,11,6,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,4,10] [[5,6,16,11,5,3,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1940 rfl)

private theorem checkedNode1942 :
    Dead 4 [10,13,13,3,11,6,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,4,11] [[5,6,16,11,5,3,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode1940 rfl)

private theorem checkedNode1943 :
    Dead 1 [1,6,13,17,5,10,9,15,9] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,15,9] []
    (by decide +kernel) rfl

private theorem checkedNode1944 :
    Dead 2 [2,13,7,15,12,1,0,12,0] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,12,0] [[1,6,13,17,5,10,9,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode1943 rfl)

private theorem checkedNode1945 :
    Dead 3 [5,6,16,11,5,3,1,4,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,4,1] [[2,13,7,15,12,1,0,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode1944 rfl)

private theorem checkedNode1946 :
    Dead 4 [10,13,13,3,11,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,8,2] [[5,6,16,11,5,3,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1945 rfl)

private theorem checkedNode1947 :
    Dead 4 [10,13,13,3,11,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,8,3] [[5,6,16,11,5,3,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode1945 rfl)

private theorem checkedNode1948 :
    Dead 1 [1,6,13,17,5,10,9,15,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,15,10] []
    (by decide +kernel) rfl

private theorem checkedNode1949 :
    Dead 2 [2,13,7,15,12,1,0,12,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,12,2] [[1,6,13,17,5,10,9,15,10]]
    (by decide +kernel) (dead_all_cons checkedNode1948 rfl)

private theorem checkedNode1950 :
    Dead 3 [5,6,16,11,5,3,1,4,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,4,5] [[2,13,7,15,12,1,0,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode1949 rfl)

private theorem checkedNode1951 :
    Dead 4 [10,13,13,3,11,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,8,10] [[5,6,16,11,5,3,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1950 rfl)

private theorem checkedNode1952 :
    Dead 4 [10,13,13,3,11,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,8,11] [[5,6,16,11,5,3,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode1950 rfl)

private theorem checkedNode1953 :
    Dead 3 [5,6,16,11,5,3,1,4,6] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,4,6] [[2,13,7,15,12,1,0,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode1949 rfl)

private theorem checkedNode1954 :
    Dead 4 [10,13,13,3,11,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,8,12] [[5,6,16,11,5,3,1,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode1953 rfl)

private theorem checkedNode1955 :
    Dead 1 [1,6,13,17,5,10,9,15,12] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,15,12] []
    (by decide +kernel) rfl

private theorem checkedNode1956 :
    Dead 2 [2,13,7,15,12,1,0,12,5] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,12,5] [[1,6,13,17,5,10,9,15,12]]
    (by decide +kernel) (dead_all_cons checkedNode1955 rfl)

private theorem checkedNode1957 :
    Dead 3 [5,6,16,11,5,3,1,4,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,4,11] [[2,13,7,15,12,1,0,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode1956 rfl)

private theorem checkedNode1958 :
    Dead 4 [10,13,13,3,11,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,9,3] [[5,6,16,11,5,3,1,4,11]]
    (by decide +kernel) (dead_all_cons checkedNode1957 rfl)

private theorem checkedNode1959 :
    Dead 3 [5,6,16,11,5,3,1,4,12] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,4,12] [[2,13,7,15,12,1,0,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode1956 rfl)

private theorem checkedNode1960 :
    Dead 4 [10,13,13,3,11,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,9,4] [[5,6,16,11,5,3,1,4,12]]
    (by decide +kernel) (dead_all_cons checkedNode1959 rfl)

private theorem checkedNode1961 :
    Dead 1 [1,6,13,17,5,10,9,16,1] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,16,1] []
    (by decide +kernel) rfl

private theorem checkedNode1962 :
    Dead 2 [2,13,7,15,12,1,0,13,4] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,13,4] [[1,6,13,17,5,10,9,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode1961 rfl)

private theorem checkedNode1963 :
    Dead 3 [5,6,16,11,5,3,1,6,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,6,10] [[2,13,7,15,12,1,0,13,4]]
    (by decide +kernel) (dead_all_cons checkedNode1962 rfl)

private theorem checkedNode1964 :
    Dead 4 [10,13,13,3,11,6,2,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,13,1] [[5,6,16,11,5,3,1,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode1963 rfl)

private theorem checkedNode1965 :
    Dead 1 [1,6,13,17,5,10,9,16,2] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,16,2] []
    (by decide +kernel) rfl

private theorem checkedNode1966 :
    Dead 2 [2,13,7,15,12,1,0,13,5] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,13,5] [[1,6,13,17,5,10,9,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode1965 rfl)

private theorem checkedNode1967 :
    Dead 3 [5,6,16,11,5,3,1,6,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,6,11] [[2,13,7,15,12,1,0,13,5]]
    (by decide +kernel) (dead_all_cons checkedNode1966 rfl)

private theorem checkedNode1968 :
    Dead 4 [10,13,13,3,11,6,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,13,2] [[5,6,16,11,5,3,1,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode1967 rfl)

private theorem checkedNode1969 :
    Dead 1 [1,6,13,17,5,10,9,16,3] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,16,3] []
    (by decide +kernel) rfl

private theorem checkedNode1970 :
    Dead 2 [2,13,7,15,12,1,0,13,7] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,13,7] [[1,6,13,17,5,10,9,16,3]]
    (by decide +kernel) (dead_all_cons checkedNode1969 rfl)

private theorem checkedNode1971 :
    Dead 3 [5,6,16,11,5,3,1,6,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,6,15] [[2,13,7,15,12,1,0,13,7]]
    (by decide +kernel) (dead_all_cons checkedNode1970 rfl)

private theorem checkedNode1972 :
    Dead 4 [10,13,13,3,11,6,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,13,10] [[5,6,16,11,5,3,1,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1971 rfl)

private theorem checkedNode1973 :
    Dead 4 [10,13,13,3,11,6,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,13,11] [[5,6,16,11,5,3,1,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode1971 rfl)

private theorem checkedNode1974 :
    Dead 1 [1,6,13,17,5,10,9,16,11] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,16,11] []
    (by decide +kernel) rfl

private theorem checkedNode1975 :
    Dead 2 [2,13,7,15,12,1,0,14,4] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,14,4] [[1,6,13,17,5,10,9,16,11]]
    (by decide +kernel) (dead_all_cons checkedNode1974 rfl)

private theorem checkedNode1976 :
    Dead 3 [5,6,16,11,5,3,1,8,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,8,10] [[2,13,7,15,12,1,0,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1975 rfl)

private theorem checkedNode1977 :
    Dead 4 [10,13,13,3,11,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,17,1] [[5,6,16,11,5,3,1,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode1976 rfl)

private theorem checkedNode1978 :
    Dead 1 [1,6,13,17,5,10,9,16,12] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,16,12] []
    (by decide +kernel) rfl

private theorem checkedNode1979 :
    Dead 2 [2,13,7,15,12,1,0,14,5] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,14,5] [[1,6,13,17,5,10,9,16,12]]
    (by decide +kernel) (dead_all_cons checkedNode1978 rfl)

private theorem checkedNode1980 :
    Dead 3 [5,6,16,11,5,3,1,8,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,8,11] [[2,13,7,15,12,1,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1979 rfl)

private theorem checkedNode1981 :
    Dead 4 [10,13,13,3,11,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,17,2] [[5,6,16,11,5,3,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1980 rfl)

private theorem checkedNode1982 :
    Dead 4 [10,13,13,3,11,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,17,3] [[5,6,16,11,5,3,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode1980 rfl)

private theorem checkedNode1983 :
    Dead 1 [1,6,13,17,5,10,9,16,13] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,16,13] []
    (by decide +kernel) rfl

private theorem checkedNode1984 :
    Dead 2 [2,13,7,15,12,1,0,14,7] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,14,7] [[1,6,13,17,5,10,9,16,13]]
    (by decide +kernel) (dead_all_cons checkedNode1983 rfl)

private theorem checkedNode1985 :
    Dead 3 [5,6,16,11,5,3,1,8,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,8,15] [[2,13,7,15,12,1,0,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1984 rfl)

private theorem checkedNode1986 :
    Dead 4 [10,13,13,3,11,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,17,10] [[5,6,16,11,5,3,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1985 rfl)

private theorem checkedNode1987 :
    Dead 4 [10,13,13,3,11,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,17,11] [[5,6,16,11,5,3,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode1985 rfl)

private theorem checkedNode1988 :
    Dead 3 [5,6,16,11,5,3,1,8,16] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,8,16] [[2,13,7,15,12,1,0,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode1984 rfl)

private theorem checkedNode1989 :
    Dead 4 [10,13,13,3,11,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,17,12] [[5,6,16,11,5,3,1,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode1988 rfl)

private theorem checkedNode1990 :
    Dead 1 [1,6,13,17,5,10,9,14,4] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,14,4] []
    (by decide +kernel) rfl

private theorem checkedNode1991 :
    Dead 2 [2,13,7,15,12,1,0,9,10] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,9,10] [[1,6,13,17,5,10,9,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode1990 rfl)

private theorem checkedNode1992 :
    Dead 1 [1,6,13,17,5,10,9,16,14] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode1993 :
    Dead 2 [2,13,7,15,12,1,0,14,10] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,14,10] [[1,6,13,17,5,10,9,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode1992 rfl)

private theorem checkedNode1994 :
    Dead 3 [5,6,16,11,5,3,1,9,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,9,1] [[2,13,7,15,12,1,0,9,10],[2,13,7,15,12,1,0,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1991 (dead_all_cons checkedNode1993 rfl))

private theorem checkedNode1995 :
    Dead 4 [10,13,13,3,11,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,18,3] [[5,6,16,11,5,3,1,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode1994 rfl)

private theorem checkedNode1996 :
    Dead 1 [1,6,13,17,5,10,9,14,5] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,14,5] []
    (by decide +kernel) rfl

private theorem checkedNode1997 :
    Dead 2 [2,13,7,15,12,1,0,9,11] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,9,11] [[1,6,13,17,5,10,9,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode1996 rfl)

private theorem checkedNode1998 :
    Dead 3 [5,6,16,11,5,3,1,9,2] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,9,2] [[2,13,7,15,12,1,0,9,11],[2,13,7,15,12,1,0,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode1997 (dead_all_cons checkedNode1993 rfl))

private theorem checkedNode1999 :
    Dead 4 [10,13,13,3,11,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,18,4] [[5,6,16,11,5,3,1,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode1998 rfl)

private theorem checkedNode2000 :
    Dead 1 [1,6,13,17,5,10,9,14,6] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,14,6] []
    (by decide +kernel) rfl

private theorem checkedNode2001 :
    Dead 2 [2,13,7,15,12,1,0,9,13] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,9,13] [[1,6,13,17,5,10,9,14,6]]
    (by decide +kernel) (dead_all_cons checkedNode2000 rfl)

private theorem checkedNode2002 :
    Dead 1 [1,6,13,17,5,10,9,16,15] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,9,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode2003 :
    Dead 2 [2,13,7,15,12,1,0,14,12] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,0,14,12] [[1,6,13,17,5,10,9,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode2002 rfl)

private theorem checkedNode2004 :
    Dead 3 [5,6,16,11,5,3,1,9,6] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,1,9,6] [[2,13,7,15,12,1,0,9,13],[2,13,7,15,12,1,0,14,12]]
    (by decide +kernel) (dead_all_cons checkedNode2001 (dead_all_cons checkedNode2003 rfl))

private theorem checkedNode2005 :
    Dead 4 [10,13,13,3,11,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,18,12] [[5,6,16,11,5,3,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode2004 rfl)

private theorem checkedNode2006 :
    Dead 4 [10,13,13,3,11,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,2,18,13] [[5,6,16,11,5,3,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode2004 rfl)

private theorem checkedNode2007 :
    Dead 1 [1,6,13,17,5,10,10,17,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,10,17,10] []
    (by decide +kernel) rfl

private theorem checkedNode2008 :
    Dead 2 [2,13,7,15,12,1,2,16,1] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,2,16,1] [[1,6,13,17,5,10,10,17,10]]
    (by decide +kernel) (dead_all_cons checkedNode2007 rfl)

private theorem checkedNode2009 :
    Dead 3 [5,6,16,11,5,3,5,12,4] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,5,12,4] [[2,13,7,15,12,1,2,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode2008 rfl)

private theorem checkedNode2010 :
    Dead 4 [10,13,13,3,11,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,4,10] [[5,6,16,11,5,3,5,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode2009 rfl)

private theorem checkedNode2011 :
    Dead 2 [2,13,7,15,12,1,2,16,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,2,16,2] [[1,6,13,17,5,10,10,17,10]]
    (by decide +kernel) (dead_all_cons checkedNode2007 rfl)

private theorem checkedNode2012 :
    Dead 3 [5,6,16,11,5,3,5,12,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,5,12,5] [[2,13,7,15,12,1,2,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode2011 rfl)

private theorem checkedNode2013 :
    Dead 4 [10,13,13,3,11,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,4,11] [[5,6,16,11,5,3,5,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode2012 rfl)

private theorem checkedNode2014 :
    Dead 1 [1,6,13,17,5,10,10,18,0] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,10,18,0] []
    (by decide +kernel) rfl

private theorem checkedNode2015 :
    Dead 2 [2,13,7,15,12,1,2,17,1] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,2,17,1] [[1,6,13,17,5,10,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode2014 rfl)

private theorem checkedNode2016 :
    Dead 3 [5,6,16,11,5,3,5,14,4] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,5,14,4] [[2,13,7,15,12,1,2,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode2015 rfl)

private theorem checkedNode2017 :
    Dead 4 [10,13,13,3,11,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,8,10] [[5,6,16,11,5,3,5,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode2016 rfl)

private theorem checkedNode2018 :
    Dead 2 [2,13,7,15,12,1,2,17,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,2,17,2] [[1,6,13,17,5,10,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode2014 rfl)

private theorem checkedNode2019 :
    Dead 3 [5,6,16,11,5,3,5,14,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,5,14,5] [[2,13,7,15,12,1,2,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode2018 rfl)

private theorem checkedNode2020 :
    Dead 4 [10,13,13,3,11,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,8,11] [[5,6,16,11,5,3,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2019 rfl)

private theorem checkedNode2021 :
    Dead 4 [10,13,13,3,11,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,8,12] [[5,6,16,11,5,3,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2019 rfl)

private theorem checkedNode2022 :
    Dead 1 [1,6,13,17,5,10,10,18,11] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,10,18,11] []
    (by decide +kernel) rfl

private theorem checkedNode2023 :
    Dead 2 [2,13,7,15,12,1,2,18,4] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,2,18,4] [[1,6,13,17,5,10,10,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode2022 rfl)

private theorem checkedNode2024 :
    Dead 3 [5,6,16,11,5,3,5,16,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,5,16,10] [[2,13,7,15,12,1,2,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode2023 rfl)

private theorem checkedNode2025 :
    Dead 4 [10,13,13,3,11,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,13,1] [[5,6,16,11,5,3,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode2024 rfl)

private theorem checkedNode2026 :
    Dead 4 [10,13,13,3,11,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,13,2] [[5,6,16,11,5,3,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode2024 rfl)

private theorem checkedNode2027 :
    Dead 1 [1,6,13,17,5,10,10,18,12] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,10,18,12] []
    (by decide +kernel) rfl

private theorem checkedNode2028 :
    Dead 2 [2,13,7,15,12,1,2,18,6] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,2,18,6] [[1,6,13,17,5,10,10,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode2027 rfl)

private theorem checkedNode2029 :
    Dead 3 [5,6,16,11,5,3,5,16,14] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,5,16,14] [[2,13,7,15,12,1,2,18,6]]
    (by decide +kernel) (dead_all_cons checkedNode2028 rfl)

private theorem checkedNode2030 :
    Dead 4 [10,13,13,3,11,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,13,10] [[5,6,16,11,5,3,5,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode2029 rfl)

private theorem checkedNode2031 :
    Dead 1 [1,6,13,17,5,10,10,18,13] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,10,10,18,13] []
    (by decide +kernel) rfl

private theorem checkedNode2032 :
    Dead 2 [2,13,7,15,12,1,2,18,7] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,1,2,18,7] [[1,6,13,17,5,10,10,18,13]]
    (by decide +kernel) (dead_all_cons checkedNode2031 rfl)

private theorem checkedNode2033 :
    Dead 3 [5,6,16,11,5,3,5,16,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,3,5,16,15] [[2,13,7,15,12,1,2,18,7]]
    (by decide +kernel) (dead_all_cons checkedNode2032 rfl)

private theorem checkedNode2034 :
    Dead 4 [10,13,13,3,11,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,6,11,13,11] [[5,6,16,11,5,3,5,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode2033 rfl)

private theorem checkedNode2035 :
    Dead 1 [1,6,13,17,5,11,12,4,17] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,4,17] []
    (by decide +kernel) rfl

private theorem checkedNode2036 :
    Dead 2 [2,13,7,15,12,3,5,10,14] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,10,14] [[1,6,13,17,5,11,12,4,17]]
    (by decide +kernel) (dead_all_cons checkedNode2035 rfl)

private theorem checkedNode2037 :
    Dead 3 [5,6,16,11,5,7,11,1,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,1,10] [[2,13,7,15,12,3,5,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode2036 rfl)

private theorem checkedNode2038 :
    Dead 4 [10,13,13,3,11,15,2,4,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,4,1] [[5,6,16,11,5,7,11,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode2037 rfl)

private theorem checkedNode2039 :
    Dead 2 [2,13,7,15,12,3,5,10,15] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,10,15] [[1,6,13,17,5,11,12,4,17]]
    (by decide +kernel) (dead_all_cons checkedNode2035 rfl)

private theorem checkedNode2040 :
    Dead 3 [5,6,16,11,5,7,11,1,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,1,11] [[2,13,7,15,12,3,5,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode2039 rfl)

private theorem checkedNode2041 :
    Dead 4 [10,13,13,3,11,15,2,4,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,4,2] [[5,6,16,11,5,7,11,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode2040 rfl)

private theorem checkedNode2042 :
    Dead 1 [1,6,13,17,5,11,12,4,18] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,4,18] []
    (by decide +kernel) rfl

private theorem checkedNode2043 :
    Dead 2 [2,13,7,15,12,3,5,10,17] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,10,17] [[1,6,13,17,5,11,12,4,18]]
    (by decide +kernel) (dead_all_cons checkedNode2042 rfl)

private theorem checkedNode2044 :
    Dead 3 [5,6,16,11,5,7,11,1,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,1,15] [[2,13,7,15,12,3,5,10,17]]
    (by decide +kernel) (dead_all_cons checkedNode2043 rfl)

private theorem checkedNode2045 :
    Dead 4 [10,13,13,3,11,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,4,10] [[5,6,16,11,5,7,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode2044 rfl)

private theorem checkedNode2046 :
    Dead 4 [10,13,13,3,11,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,4,11] [[5,6,16,11,5,7,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode2044 rfl)

private theorem checkedNode2047 :
    Dead 1 [1,6,13,17,5,11,12,5,7] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,5,7] []
    (by decide +kernel) rfl

private theorem checkedNode2048 :
    Dead 2 [2,13,7,15,12,3,5,11,14] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,11,14] [[1,6,13,17,5,11,12,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode2047 rfl)

private theorem checkedNode2049 :
    Dead 3 [5,6,16,11,5,7,11,3,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,3,10] [[2,13,7,15,12,3,5,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode2048 rfl)

private theorem checkedNode2050 :
    Dead 4 [10,13,13,3,11,15,2,8,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,8,1] [[5,6,16,11,5,7,11,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode2049 rfl)

private theorem checkedNode2051 :
    Dead 2 [2,13,7,15,12,3,5,11,15] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,11,15] [[1,6,13,17,5,11,12,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode2047 rfl)

private theorem checkedNode2052 :
    Dead 3 [5,6,16,11,5,7,11,3,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,3,11] [[2,13,7,15,12,3,5,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode2051 rfl)

private theorem checkedNode2053 :
    Dead 4 [10,13,13,3,11,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,8,2] [[5,6,16,11,5,7,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode2052 rfl)

private theorem checkedNode2054 :
    Dead 4 [10,13,13,3,11,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,8,3] [[5,6,16,11,5,7,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode2052 rfl)

private theorem checkedNode2055 :
    Dead 1 [1,6,13,17,5,11,12,5,8] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,5,8] []
    (by decide +kernel) rfl

private theorem checkedNode2056 :
    Dead 2 [2,13,7,15,12,3,5,11,17] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,11,17] [[1,6,13,17,5,11,12,5,8]]
    (by decide +kernel) (dead_all_cons checkedNode2055 rfl)

private theorem checkedNode2057 :
    Dead 3 [5,6,16,11,5,7,11,3,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,3,15] [[2,13,7,15,12,3,5,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode2056 rfl)

private theorem checkedNode2058 :
    Dead 4 [10,13,13,3,11,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,8,10] [[5,6,16,11,5,7,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2057 rfl)

private theorem checkedNode2059 :
    Dead 4 [10,13,13,3,11,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,8,11] [[5,6,16,11,5,7,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2057 rfl)

private theorem checkedNode2060 :
    Dead 3 [5,6,16,11,5,7,11,3,16] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,3,16] [[2,13,7,15,12,3,5,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode2056 rfl)

private theorem checkedNode2061 :
    Dead 4 [10,13,13,3,11,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,8,12] [[5,6,16,11,5,7,11,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode2060 rfl)

private theorem checkedNode2062 :
    Dead 1 [1,6,13,17,5,11,12,5,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,5,10] []
    (by decide +kernel) rfl

private theorem checkedNode2063 :
    Dead 2 [2,13,7,15,12,3,5,12,0] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,12,0] [[1,6,13,17,5,11,12,5,10]]
    (by decide +kernel) (dead_all_cons checkedNode2062 rfl)

private theorem checkedNode2064 :
    Dead 3 [5,6,16,11,5,7,11,4,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,4,1] [[2,13,7,15,12,3,5,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode2063 rfl)

private theorem checkedNode2065 :
    Dead 1 [1,6,13,17,5,11,12,4,5] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,4,5] []
    (by decide +kernel) rfl

private theorem checkedNode2066 :
    Dead 1 [1,6,13,17,5,11,12,9,4] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,9,4] []
    (by decide +kernel) rfl

private theorem checkedNode2067 :
    Dead 2 [2,13,7,15,12,3,5,9,10] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,9,10] [[1,6,13,17,5,11,12,4,5],[1,6,13,17,5,11,12,9,4]]
    (by decide +kernel) (dead_all_cons checkedNode2065 (dead_all_cons checkedNode2066 rfl))

private theorem checkedNode2068 :
    Dead 1 [1,6,13,17,5,11,12,6,15] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,6,15] []
    (by decide +kernel) rfl

private theorem checkedNode2069 :
    Dead 2 [2,13,7,15,12,3,5,14,10] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,14,10] [[1,6,13,17,5,11,12,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode2068 rfl)

private theorem checkedNode2070 :
    Dead 3 [5,6,16,11,5,7,11,9,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,9,1] [[2,13,7,15,12,3,5,9,10],[2,13,7,15,12,3,5,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode2067 (dead_all_cons checkedNode2069 rfl))

private theorem checkedNode2071 :
    Dead 4 [10,13,13,3,11,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,9,3] [[5,6,16,11,5,7,11,4,1],[5,6,16,11,5,7,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode2064 (dead_all_cons checkedNode2070 rfl))

private theorem checkedNode2072 :
    Dead 3 [5,6,16,11,5,7,11,4,2] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,4,2] [[2,13,7,15,12,3,5,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode2063 rfl)

private theorem checkedNode2073 :
    Dead 4 [10,13,13,3,11,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,9,4] [[5,6,16,11,5,7,11,4,2],[5,6,16,11,5,7,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode2072 (dead_all_cons checkedNode2070 rfl))

private theorem checkedNode2074 :
    Dead 1 [1,6,13,17,5,11,12,6,0] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,6,0] []
    (by decide +kernel) rfl

private theorem checkedNode2075 :
    Dead 2 [2,13,7,15,12,3,5,13,0] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,13,0] [[1,6,13,17,5,11,12,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode2074 rfl)

private theorem checkedNode2076 :
    Dead 3 [5,6,16,11,5,7,11,6,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,6,1] [[2,13,7,15,12,3,5,13,0]]
    (by decide +kernel) (dead_all_cons checkedNode2075 rfl)

private theorem checkedNode2077 :
    Dead 4 [10,13,13,3,11,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,13,2] [[5,6,16,11,5,7,11,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode2076 rfl)

private theorem checkedNode2078 :
    Dead 1 [1,6,13,17,5,11,12,6,1] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,6,1] []
    (by decide +kernel) rfl

private theorem checkedNode2079 :
    Dead 2 [2,13,7,15,12,3,5,13,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,13,2] [[1,6,13,17,5,11,12,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode2078 rfl)

private theorem checkedNode2080 :
    Dead 3 [5,6,16,11,5,7,11,6,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,6,5] [[2,13,7,15,12,3,5,13,2]]
    (by decide +kernel) (dead_all_cons checkedNode2079 rfl)

private theorem checkedNode2081 :
    Dead 4 [10,13,13,3,11,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,13,10] [[5,6,16,11,5,7,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode2080 rfl)

private theorem checkedNode2082 :
    Dead 4 [10,13,13,3,11,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,13,11] [[5,6,16,11,5,7,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode2080 rfl)

private theorem checkedNode2083 :
    Dead 1 [1,6,13,17,5,11,12,6,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,6,10] []
    (by decide +kernel) rfl

private theorem checkedNode2084 :
    Dead 2 [2,13,7,15,12,3,5,14,0] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,14,0] [[1,6,13,17,5,11,12,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode2083 rfl)

private theorem checkedNode2085 :
    Dead 3 [5,6,16,11,5,7,11,8,1] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,8,1] [[2,13,7,15,12,3,5,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode2084 rfl)

private theorem checkedNode2086 :
    Dead 4 [10,13,13,3,11,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,17,2] [[5,6,16,11,5,7,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2085 rfl)

private theorem checkedNode2087 :
    Dead 4 [10,13,13,3,11,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,17,3] [[5,6,16,11,5,7,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2085 rfl)

private theorem checkedNode2088 :
    Dead 1 [1,6,13,17,5,11,12,6,11] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,6,11] []
    (by decide +kernel) rfl

private theorem checkedNode2089 :
    Dead 2 [2,13,7,15,12,3,5,14,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,14,2] [[1,6,13,17,5,11,12,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode2088 rfl)

private theorem checkedNode2090 :
    Dead 3 [5,6,16,11,5,7,11,8,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,8,5] [[2,13,7,15,12,3,5,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode2089 rfl)

private theorem checkedNode2091 :
    Dead 4 [10,13,13,3,11,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,17,10] [[5,6,16,11,5,7,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode2090 rfl)

private theorem checkedNode2092 :
    Dead 4 [10,13,13,3,11,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,17,11] [[5,6,16,11,5,7,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode2090 rfl)

private theorem checkedNode2093 :
    Dead 3 [5,6,16,11,5,7,11,8,6] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,8,6] [[2,13,7,15,12,3,5,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode2089 rfl)

private theorem checkedNode2094 :
    Dead 4 [10,13,13,3,11,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,17,12] [[5,6,16,11,5,7,11,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode2093 rfl)

private theorem checkedNode2095 :
    Dead 1 [1,6,13,17,5,11,12,6,12] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,6,12] []
    (by decide +kernel) rfl

private theorem checkedNode2096 :
    Dead 2 [2,13,7,15,12,3,5,14,5] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,14,5] [[1,6,13,17,5,11,12,6,12]]
    (by decide +kernel) (dead_all_cons checkedNode2095 rfl)

private theorem checkedNode2097 :
    Dead 3 [5,6,16,11,5,7,11,8,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,8,11] [[2,13,7,15,12,3,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2096 rfl)

private theorem checkedNode2098 :
    Dead 4 [10,13,13,3,11,15,2,18,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,18,3] [[5,6,16,11,5,7,11,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2097 rfl)

private theorem checkedNode2099 :
    Dead 3 [5,6,16,11,5,7,11,8,12] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,8,12] [[2,13,7,15,12,3,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2096 rfl)

private theorem checkedNode2100 :
    Dead 4 [10,13,13,3,11,15,2,18,4] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,18,4] [[5,6,16,11,5,7,11,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode2099 rfl)

private theorem checkedNode2101 :
    Dead 1 [1,6,13,17,5,11,12,6,13] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,12,6,13] []
    (by decide +kernel) rfl

private theorem checkedNode2102 :
    Dead 2 [2,13,7,15,12,3,5,14,7] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,5,14,7] [[1,6,13,17,5,11,12,6,13]]
    (by decide +kernel) (dead_all_cons checkedNode2101 rfl)

private theorem checkedNode2103 :
    Dead 3 [5,6,16,11,5,7,11,8,16] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,11,8,16] [[2,13,7,15,12,3,5,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode2102 rfl)

private theorem checkedNode2104 :
    Dead 4 [10,13,13,3,11,15,2,18,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,18,12] [[5,6,16,11,5,7,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode2103 rfl)

private theorem checkedNode2105 :
    Dead 4 [10,13,13,3,11,15,2,18,13] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,2,18,13] [[5,6,16,11,5,7,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode2103 rfl)

private theorem checkedNode2106 :
    Dead 1 [1,6,13,17,5,11,13,7,7] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,13,7,7] []
    (by decide +kernel) rfl

private theorem checkedNode2107 :
    Dead 2 [2,13,7,15,12,3,7,15,14] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,15,14] [[1,6,13,17,5,11,13,7,7]]
    (by decide +kernel) (dead_all_cons checkedNode2106 rfl)

private theorem checkedNode2108 :
    Dead 3 [5,6,16,11,5,7,15,11,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,11,10] [[2,13,7,15,12,3,7,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode2107 rfl)

private theorem checkedNode2109 :
    Dead 4 [10,13,13,3,11,15,11,4,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,4,1] [[5,6,16,11,5,7,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2108 rfl)

private theorem checkedNode2110 :
    Dead 4 [10,13,13,3,11,15,11,4,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,4,2] [[5,6,16,11,5,7,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2108 rfl)

private theorem checkedNode2111 :
    Dead 1 [1,6,13,17,5,11,13,7,8] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,13,7,8] []
    (by decide +kernel) rfl

private theorem checkedNode2112 :
    Dead 2 [2,13,7,15,12,3,7,15,16] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,15,16] [[1,6,13,17,5,11,13,7,8]]
    (by decide +kernel) (dead_all_cons checkedNode2111 rfl)

private theorem checkedNode2113 :
    Dead 3 [5,6,16,11,5,7,15,11,14] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,11,14] [[2,13,7,15,12,3,7,15,16]]
    (by decide +kernel) (dead_all_cons checkedNode2112 rfl)

private theorem checkedNode2114 :
    Dead 4 [10,13,13,3,11,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,4,10] [[5,6,16,11,5,7,15,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode2113 rfl)

private theorem checkedNode2115 :
    Dead 2 [2,13,7,15,12,3,7,15,17] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,15,17] [[1,6,13,17,5,11,13,7,8]]
    (by decide +kernel) (dead_all_cons checkedNode2111 rfl)

private theorem checkedNode2116 :
    Dead 3 [5,6,16,11,5,7,15,11,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,11,15] [[2,13,7,15,12,3,7,15,17]]
    (by decide +kernel) (dead_all_cons checkedNode2115 rfl)

private theorem checkedNode2117 :
    Dead 4 [10,13,13,3,11,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,4,11] [[5,6,16,11,5,7,15,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode2116 rfl)

private theorem checkedNode2118 :
    Dead 1 [1,6,13,17,5,11,13,7,17] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,13,7,17] []
    (by decide +kernel) rfl

private theorem checkedNode2119 :
    Dead 2 [2,13,7,15,12,3,7,16,14] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,16,14] [[1,6,13,17,5,11,13,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode2118 rfl)

private theorem checkedNode2120 :
    Dead 3 [5,6,16,11,5,7,15,13,10] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,13,10] [[2,13,7,15,12,3,7,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode2119 rfl)

private theorem checkedNode2121 :
    Dead 4 [10,13,13,3,11,15,11,8,1] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,8,1] [[5,6,16,11,5,7,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2120 rfl)

private theorem checkedNode2122 :
    Dead 4 [10,13,13,3,11,15,11,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,8,2] [[5,6,16,11,5,7,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2120 rfl)

private theorem checkedNode2123 :
    Dead 2 [2,13,7,15,12,3,7,16,15] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,16,15] [[1,6,13,17,5,11,13,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode2118 rfl)

private theorem checkedNode2124 :
    Dead 3 [5,6,16,11,5,7,15,13,11] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,13,11] [[2,13,7,15,12,3,7,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode2123 rfl)

private theorem checkedNode2125 :
    Dead 4 [10,13,13,3,11,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,8,3] [[5,6,16,11,5,7,15,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode2124 rfl)

private theorem checkedNode2126 :
    Dead 1 [1,6,13,17,5,11,13,7,18] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,13,7,18] []
    (by decide +kernel) rfl

private theorem checkedNode2127 :
    Dead 2 [2,13,7,15,12,3,7,16,16] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,16,16] [[1,6,13,17,5,11,13,7,18]]
    (by decide +kernel) (dead_all_cons checkedNode2126 rfl)

private theorem checkedNode2128 :
    Dead 3 [5,6,16,11,5,7,15,13,14] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,13,14] [[2,13,7,15,12,3,7,16,16]]
    (by decide +kernel) (dead_all_cons checkedNode2127 rfl)

private theorem checkedNode2129 :
    Dead 4 [10,13,13,3,11,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,8,10] [[5,6,16,11,5,7,15,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode2128 rfl)

private theorem checkedNode2130 :
    Dead 2 [2,13,7,15,12,3,7,16,17] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,16,17] [[1,6,13,17,5,11,13,7,18]]
    (by decide +kernel) (dead_all_cons checkedNode2126 rfl)

private theorem checkedNode2131 :
    Dead 3 [5,6,16,11,5,7,15,13,15] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,13,15] [[2,13,7,15,12,3,7,16,17]]
    (by decide +kernel) (dead_all_cons checkedNode2130 rfl)

private theorem checkedNode2132 :
    Dead 4 [10,13,13,3,11,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,8,11] [[5,6,16,11,5,7,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2131 rfl)

private theorem checkedNode2133 :
    Dead 4 [10,13,13,3,11,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,8,12] [[5,6,16,11,5,7,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2131 rfl)

private theorem checkedNode2134 :
    Dead 1 [1,6,13,17,5,11,13,8,10] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,13,8,10] []
    (by decide +kernel) rfl

private theorem checkedNode2135 :
    Dead 2 [2,13,7,15,12,3,7,18,1] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,18,1] [[1,6,13,17,5,11,13,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode2134 rfl)

private theorem checkedNode2136 :
    Dead 3 [5,6,16,11,5,7,15,16,4] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,16,4] [[2,13,7,15,12,3,7,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode2135 rfl)

private theorem checkedNode2137 :
    Dead 4 [10,13,13,3,11,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,13,10] [[5,6,16,11,5,7,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode2136 rfl)

private theorem checkedNode2138 :
    Dead 1 [1,6,13,17,5,11,13,8,11] = true :=
  dead_succ_of_cover 0 [1,6,13,17,5,11,13,8,11] []
    (by decide +kernel) rfl

private theorem checkedNode2139 :
    Dead 2 [2,13,7,15,12,3,7,18,2] = true :=
  dead_succ_of_cover 1 [2,13,7,15,12,3,7,18,2] [[1,6,13,17,5,11,13,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2138 rfl)

private theorem checkedNode2140 :
    Dead 3 [5,6,16,11,5,7,15,16,5] = true :=
  dead_succ_of_cover 2 [5,6,16,11,5,7,15,16,5] [[2,13,7,15,12,3,7,18,2]]
    (by decide +kernel) (dead_all_cons checkedNode2139 rfl)

private theorem checkedNode2141 :
    Dead 4 [10,13,13,3,11,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,3,11,15,11,13,11] [[5,6,16,11,5,7,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode2140 rfl)

private theorem checkedNode2142 :
    Dead 1 [1,6,13,18,6,17,16,17,1] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,17,1] []
    (by decide +kernel) rfl

private theorem checkedNode2143 :
    Dead 2 [2,13,7,17,14,15,14,15,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,15,4] [[1,6,13,18,6,17,16,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode2142 rfl)

private theorem checkedNode2144 :
    Dead 3 [5,6,16,15,10,12,10,11,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,11,10] [[2,13,7,17,14,15,14,15,4]]
    (by decide +kernel) (dead_all_cons checkedNode2143 rfl)

private theorem checkedNode2145 :
    Dead 4 [10,13,13,12,2,6,2,4,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,4,1] [[5,6,16,15,10,12,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2144 rfl)

private theorem checkedNode2146 :
    Dead 4 [10,13,13,12,2,6,2,4,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,4,2] [[5,6,16,15,10,12,10,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2144 rfl)

private theorem checkedNode2147 :
    Dead 1 [1,6,13,18,6,17,16,17,2] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,17,2] []
    (by decide +kernel) rfl

private theorem checkedNode2148 :
    Dead 2 [2,13,7,17,14,15,14,15,6] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,15,6] [[1,6,13,18,6,17,16,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode2147 rfl)

private theorem checkedNode2149 :
    Dead 3 [5,6,16,15,10,12,10,11,14] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,11,14] [[2,13,7,17,14,15,14,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode2148 rfl)

private theorem checkedNode2150 :
    Dead 4 [10,13,13,12,2,6,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,4,10] [[5,6,16,15,10,12,10,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode2149 rfl)

private theorem checkedNode2151 :
    Dead 1 [1,6,13,18,6,17,16,17,3] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,17,3] []
    (by decide +kernel) rfl

private theorem checkedNode2152 :
    Dead 2 [2,13,7,17,14,15,14,15,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,15,7] [[1,6,13,18,6,17,16,17,3]]
    (by decide +kernel) (dead_all_cons checkedNode2151 rfl)

private theorem checkedNode2153 :
    Dead 3 [5,6,16,15,10,12,10,11,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,11,15] [[2,13,7,17,14,15,14,15,7]]
    (by decide +kernel) (dead_all_cons checkedNode2152 rfl)

private theorem checkedNode2154 :
    Dead 4 [10,13,13,12,2,6,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,4,11] [[5,6,16,15,10,12,10,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode2153 rfl)

private theorem checkedNode2155 :
    Dead 1 [1,6,13,18,6,17,16,17,11] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,17,11] []
    (by decide +kernel) rfl

private theorem checkedNode2156 :
    Dead 2 [2,13,7,17,14,15,14,16,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,16,4] [[1,6,13,18,6,17,16,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode2155 rfl)

private theorem checkedNode2157 :
    Dead 3 [5,6,16,15,10,12,10,13,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,13,10] [[2,13,7,17,14,15,14,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode2156 rfl)

private theorem checkedNode2158 :
    Dead 4 [10,13,13,12,2,6,2,8,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,8,1] [[5,6,16,15,10,12,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2157 rfl)

private theorem checkedNode2159 :
    Dead 4 [10,13,13,12,2,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,8,2] [[5,6,16,15,10,12,10,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2157 rfl)

private theorem checkedNode2160 :
    Dead 1 [1,6,13,18,6,17,16,17,12] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,17,12] []
    (by decide +kernel) rfl

private theorem checkedNode2161 :
    Dead 2 [2,13,7,17,14,15,14,16,5] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,16,5] [[1,6,13,18,6,17,16,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode2160 rfl)

private theorem checkedNode2162 :
    Dead 3 [5,6,16,15,10,12,10,13,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,13,11] [[2,13,7,17,14,15,14,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode2161 rfl)

private theorem checkedNode2163 :
    Dead 4 [10,13,13,12,2,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,8,3] [[5,6,16,15,10,12,10,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode2162 rfl)

private theorem checkedNode2164 :
    Dead 2 [2,13,7,17,14,15,14,16,6] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,16,6] [[1,6,13,18,6,17,16,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode2160 rfl)

private theorem checkedNode2165 :
    Dead 3 [5,6,16,15,10,12,10,13,14] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,13,14] [[2,13,7,17,14,15,14,16,6]]
    (by decide +kernel) (dead_all_cons checkedNode2164 rfl)

private theorem checkedNode2166 :
    Dead 4 [10,13,13,12,2,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,8,10] [[5,6,16,15,10,12,10,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode2165 rfl)

private theorem checkedNode2167 :
    Dead 1 [1,6,13,18,6,17,16,17,13] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,17,13] []
    (by decide +kernel) rfl

private theorem checkedNode2168 :
    Dead 2 [2,13,7,17,14,15,14,16,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,16,7] [[1,6,13,18,6,17,16,17,13]]
    (by decide +kernel) (dead_all_cons checkedNode2167 rfl)

private theorem checkedNode2169 :
    Dead 3 [5,6,16,15,10,12,10,13,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,13,15] [[2,13,7,17,14,15,14,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode2168 rfl)

private theorem checkedNode2170 :
    Dead 4 [10,13,13,12,2,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,8,11] [[5,6,16,15,10,12,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2169 rfl)

private theorem checkedNode2171 :
    Dead 4 [10,13,13,12,2,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,8,12] [[5,6,16,15,10,12,10,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2169 rfl)

private theorem checkedNode2172 :
    Dead 1 [1,6,13,18,6,17,16,17,14] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,17,14] []
    (by decide +kernel) rfl

private theorem checkedNode2173 :
    Dead 2 [2,13,7,17,14,15,14,16,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,16,10] [[1,6,13,18,6,17,16,17,14]]
    (by decide +kernel) (dead_all_cons checkedNode2172 rfl)

private theorem checkedNode2174 :
    Dead 3 [5,6,16,15,10,12,10,14,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,14,1] [[2,13,7,17,14,15,14,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode2173 rfl)

private theorem checkedNode2175 :
    Dead 4 [10,13,13,12,2,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,9,3] [[5,6,16,15,10,12,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode2174 rfl)

private theorem checkedNode2176 :
    Dead 4 [10,13,13,12,2,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,9,4] [[5,6,16,15,10,12,10,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode2174 rfl)

private theorem checkedNode2177 :
    Dead 1 [1,6,13,18,6,17,16,18,4] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,18,4] []
    (by decide +kernel) rfl

private theorem checkedNode2178 :
    Dead 1 [1,6,13,18,6,17,16,18,9] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,18,9] []
    (by decide +kernel) rfl

private theorem checkedNode2179 :
    Dead 2 [2,13,7,17,14,15,14,17,9] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,17,9] [[1,6,13,18,6,17,16,18,4],[1,6,13,18,6,17,16,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode2177 (dead_all_cons checkedNode2178 rfl))

private theorem checkedNode2180 :
    Dead 3 [5,6,16,15,10,12,10,16,0] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,16,0] [[2,13,7,17,14,15,14,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode2179 rfl)

private theorem checkedNode2181 :
    Dead 4 [10,13,13,12,2,6,2,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,13,1] [[5,6,16,15,10,12,10,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode2180 rfl)

private theorem checkedNode2182 :
    Dead 4 [10,13,13,12,2,6,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,13,2] [[5,6,16,15,10,12,10,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode2180 rfl)

private theorem checkedNode2183 :
    Dead 1 [1,6,13,18,6,17,16,18,5] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,18,5] []
    (by decide +kernel) rfl

private theorem checkedNode2184 :
    Dead 2 [2,13,7,17,14,15,14,17,11] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,17,11] [[1,6,13,18,6,17,16,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode2183 rfl)

private theorem checkedNode2185 :
    Dead 3 [5,6,16,15,10,12,10,16,4] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,16,4] [[2,13,7,17,14,15,14,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode2184 rfl)

private theorem checkedNode2186 :
    Dead 4 [10,13,13,12,2,6,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,13,10] [[5,6,16,15,10,12,10,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode2185 rfl)

private theorem checkedNode2187 :
    Dead 2 [2,13,7,17,14,15,14,17,12] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,17,12] [[1,6,13,18,6,17,16,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode2183 rfl)

private theorem checkedNode2188 :
    Dead 3 [5,6,16,15,10,12,10,16,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,16,5] [[2,13,7,17,14,15,14,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode2187 rfl)

private theorem checkedNode2189 :
    Dead 4 [10,13,13,12,2,6,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,13,11] [[5,6,16,15,10,12,10,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode2188 rfl)

private theorem checkedNode2190 :
    Dead 1 [1,6,13,18,6,17,16,18,14] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,18,14] []
    (by decide +kernel) rfl

private theorem checkedNode2191 :
    Dead 2 [2,13,7,17,14,15,14,18,9] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,18,9] [[1,6,13,18,6,17,16,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode2190 rfl)

private theorem checkedNode2192 :
    Dead 3 [5,6,16,15,10,12,10,18,0] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,18,0] [[2,13,7,17,14,15,14,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode2191 rfl)

private theorem checkedNode2193 :
    Dead 4 [10,13,13,12,2,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,17,1] [[5,6,16,15,10,12,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode2192 rfl)

private theorem checkedNode2194 :
    Dead 4 [10,13,13,12,2,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,17,2] [[5,6,16,15,10,12,10,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode2192 rfl)

private theorem checkedNode2195 :
    Dead 2 [2,13,7,17,14,15,14,18,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,18,10] [[1,6,13,18,6,17,16,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode2190 rfl)

private theorem checkedNode2196 :
    Dead 3 [5,6,16,15,10,12,10,18,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,18,1] [[2,13,7,17,14,15,14,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode2195 rfl)

private theorem checkedNode2197 :
    Dead 4 [10,13,13,12,2,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,17,3] [[5,6,16,15,10,12,10,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode2196 rfl)

private theorem checkedNode2198 :
    Dead 1 [1,6,13,18,6,17,16,18,15] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,18,15] []
    (by decide +kernel) rfl

private theorem checkedNode2199 :
    Dead 2 [2,13,7,17,14,15,14,18,11] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,18,11] [[1,6,13,18,6,17,16,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2198 rfl)

private theorem checkedNode2200 :
    Dead 3 [5,6,16,15,10,12,10,18,4] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,18,4] [[2,13,7,17,14,15,14,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode2199 rfl)

private theorem checkedNode2201 :
    Dead 4 [10,13,13,12,2,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,17,10] [[5,6,16,15,10,12,10,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode2200 rfl)

private theorem checkedNode2202 :
    Dead 2 [2,13,7,17,14,15,14,18,12] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,18,12] [[1,6,13,18,6,17,16,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2198 rfl)

private theorem checkedNode2203 :
    Dead 3 [5,6,16,15,10,12,10,18,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,18,5] [[2,13,7,17,14,15,14,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode2202 rfl)

private theorem checkedNode2204 :
    Dead 4 [10,13,13,12,2,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,17,11] [[5,6,16,15,10,12,10,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode2203 rfl)

private theorem checkedNode2205 :
    Dead 4 [10,13,13,12,2,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,17,12] [[5,6,16,15,10,12,10,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode2203 rfl)

private theorem checkedNode2206 :
    Dead 1 [1,6,13,18,6,17,16,18,17] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,18,17] []
    (by decide +kernel) rfl

private theorem checkedNode2207 :
    Dead 2 [2,13,7,17,14,15,14,18,15] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,18,15] [[1,6,13,18,6,17,16,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode2206 rfl)

private theorem checkedNode2208 :
    Dead 3 [5,6,16,15,10,12,10,18,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,18,11] [[2,13,7,17,14,15,14,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2207 rfl)

private theorem checkedNode2209 :
    Dead 4 [10,13,13,12,2,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,18,3] [[5,6,16,15,10,12,10,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode2208 rfl)

private theorem checkedNode2210 :
    Dead 4 [10,13,13,12,2,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,18,4] [[5,6,16,15,10,12,10,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode2208 rfl)

private theorem checkedNode2211 :
    Dead 1 [1,6,13,18,6,17,16,18,18] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,16,18,18] []
    (by decide +kernel) rfl

private theorem checkedNode2212 :
    Dead 2 [2,13,7,17,14,15,14,18,17] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,14,18,17] [[1,6,13,18,6,17,16,18,18]]
    (by decide +kernel) (dead_all_cons checkedNode2211 rfl)

private theorem checkedNode2213 :
    Dead 3 [5,6,16,15,10,12,10,18,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,18,15] [[2,13,7,17,14,15,14,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode2212 rfl)

private theorem checkedNode2214 :
    Dead 4 [10,13,13,12,2,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,18,12] [[5,6,16,15,10,12,10,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2213 rfl)

private theorem checkedNode2215 :
    Dead 3 [5,6,16,15,10,12,10,18,16] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,10,18,16] [[2,13,7,17,14,15,14,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode2212 rfl)

private theorem checkedNode2216 :
    Dead 4 [10,13,13,12,2,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,2,18,13] [[5,6,16,15,10,12,10,18,16]]
    (by decide +kernel) (dead_all_cons checkedNode2215 rfl)

private theorem checkedNode2217 :
    Dead 1 [1,6,13,18,6,17,18,0,2] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,0,2] []
    (by decide +kernel) rfl

private theorem checkedNode2218 :
    Dead 2 [2,13,7,17,14,15,17,1,5] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,1,5] [[1,6,13,18,6,17,18,0,2]]
    (by decide +kernel) (dead_all_cons checkedNode2217 rfl)

private theorem checkedNode2219 :
    Dead 3 [5,6,16,15,10,12,15,3,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,3,10] [[2,13,7,17,14,15,17,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode2218 rfl)

private theorem checkedNode2220 :
    Dead 4 [10,13,13,12,2,6,11,8,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,8,1] [[5,6,16,15,10,12,15,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode2219 rfl)

private theorem checkedNode2221 :
    Dead 3 [5,6,16,15,10,12,15,3,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,3,11] [[2,13,7,17,14,15,17,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode2218 rfl)

private theorem checkedNode2222 :
    Dead 4 [10,13,13,12,2,6,11,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,8,2] [[5,6,16,15,10,12,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode2221 rfl)

private theorem checkedNode2223 :
    Dead 4 [10,13,13,12,2,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,8,3] [[5,6,16,15,10,12,15,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode2221 rfl)

private theorem checkedNode2224 :
    Dead 1 [1,6,13,18,6,17,18,0,3] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,0,3] []
    (by decide +kernel) rfl

private theorem checkedNode2225 :
    Dead 2 [2,13,7,17,14,15,17,1,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,1,7] [[1,6,13,18,6,17,18,0,3]]
    (by decide +kernel) (dead_all_cons checkedNode2224 rfl)

private theorem checkedNode2226 :
    Dead 3 [5,6,16,15,10,12,15,3,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,3,15] [[2,13,7,17,14,15,17,1,7]]
    (by decide +kernel) (dead_all_cons checkedNode2225 rfl)

private theorem checkedNode2227 :
    Dead 4 [10,13,13,12,2,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,8,10] [[5,6,16,15,10,12,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2226 rfl)

private theorem checkedNode2228 :
    Dead 4 [10,13,13,12,2,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,8,11] [[5,6,16,15,10,12,15,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2226 rfl)

private theorem checkedNode2229 :
    Dead 1 [1,6,13,18,6,17,18,0,4] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,0,4] []
    (by decide +kernel) rfl

private theorem checkedNode2230 :
    Dead 2 [2,13,7,17,14,15,17,1,8] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,1,8] [[1,6,13,18,6,17,18,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode2229 rfl)

private theorem checkedNode2231 :
    Dead 3 [5,6,16,15,10,12,15,3,16] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,3,16] [[2,13,7,17,14,15,17,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode2230 rfl)

private theorem checkedNode2232 :
    Dead 4 [10,13,13,12,2,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,8,12] [[5,6,16,15,10,12,15,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode2231 rfl)

private theorem checkedNode2233 :
    Dead 1 [1,6,13,18,6,17,18,0,15] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,0,15] []
    (by decide +kernel) rfl

private theorem checkedNode2234 :
    Dead 2 [2,13,7,17,14,15,17,2,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,2,10] [[1,6,13,18,6,17,18,0,15]]
    (by decide +kernel) (dead_all_cons checkedNode2233 rfl)

private theorem checkedNode2235 :
    Dead 3 [5,6,16,15,10,12,15,6,0] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,6,0] [[2,13,7,17,14,15,17,2,10]]
    (by decide +kernel) (dead_all_cons checkedNode2234 rfl)

private theorem checkedNode2236 :
    Dead 4 [10,13,13,12,2,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,13,1] [[5,6,16,15,10,12,15,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode2235 rfl)

private theorem checkedNode2237 :
    Dead 3 [5,6,16,15,10,12,15,6,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,6,1] [[2,13,7,17,14,15,17,2,10]]
    (by decide +kernel) (dead_all_cons checkedNode2234 rfl)

private theorem checkedNode2238 :
    Dead 4 [10,13,13,12,2,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,13,2] [[5,6,16,15,10,12,15,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode2237 rfl)

private theorem checkedNode2239 :
    Dead 1 [1,6,13,18,6,17,18,0,16] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,0,16] []
    (by decide +kernel) rfl

private theorem checkedNode2240 :
    Dead 2 [2,13,7,17,14,15,17,2,12] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,2,12] [[1,6,13,18,6,17,18,0,16]]
    (by decide +kernel) (dead_all_cons checkedNode2239 rfl)

private theorem checkedNode2241 :
    Dead 3 [5,6,16,15,10,12,15,6,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,6,5] [[2,13,7,17,14,15,17,2,12]]
    (by decide +kernel) (dead_all_cons checkedNode2240 rfl)

private theorem checkedNode2242 :
    Dead 4 [10,13,13,12,2,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,13,10] [[5,6,16,15,10,12,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode2241 rfl)

private theorem checkedNode2243 :
    Dead 4 [10,13,13,12,2,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,13,11] [[5,6,16,15,10,12,15,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode2241 rfl)

private theorem checkedNode2244 :
    Dead 1 [1,6,13,18,6,17,18,1,5] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,1,5] []
    (by decide +kernel) rfl

private theorem checkedNode2245 :
    Dead 2 [2,13,7,17,14,15,17,3,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,3,10] [[1,6,13,18,6,17,18,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode2244 rfl)

private theorem checkedNode2246 :
    Dead 3 [5,6,16,15,10,12,15,8,0] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,8,0] [[2,13,7,17,14,15,17,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode2245 rfl)

private theorem checkedNode2247 :
    Dead 4 [10,13,13,12,2,6,11,17,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,17,1] [[5,6,16,15,10,12,15,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode2246 rfl)

private theorem checkedNode2248 :
    Dead 3 [5,6,16,15,10,12,15,8,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,8,1] [[2,13,7,17,14,15,17,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode2245 rfl)

private theorem checkedNode2249 :
    Dead 4 [10,13,13,12,2,6,11,17,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,17,2] [[5,6,16,15,10,12,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2248 rfl)

private theorem checkedNode2250 :
    Dead 4 [10,13,13,12,2,6,11,17,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,17,3] [[5,6,16,15,10,12,15,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2248 rfl)

private theorem checkedNode2251 :
    Dead 1 [1,6,13,18,6,17,18,1,6] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,1,6] []
    (by decide +kernel) rfl

private theorem checkedNode2252 :
    Dead 2 [2,13,7,17,14,15,17,3,12] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,3,12] [[1,6,13,18,6,17,18,1,6]]
    (by decide +kernel) (dead_all_cons checkedNode2251 rfl)

private theorem checkedNode2253 :
    Dead 3 [5,6,16,15,10,12,15,8,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,8,5] [[2,13,7,17,14,15,17,3,12]]
    (by decide +kernel) (dead_all_cons checkedNode2252 rfl)

private theorem checkedNode2254 :
    Dead 4 [10,13,13,12,2,6,11,17,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,17,10] [[5,6,16,15,10,12,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode2253 rfl)

private theorem checkedNode2255 :
    Dead 4 [10,13,13,12,2,6,11,17,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,17,11] [[5,6,16,15,10,12,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode2253 rfl)

private theorem checkedNode2256 :
    Dead 2 [2,13,7,17,14,15,17,3,13] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,3,13] [[1,6,13,18,6,17,18,1,6]]
    (by decide +kernel) (dead_all_cons checkedNode2251 rfl)

private theorem checkedNode2257 :
    Dead 3 [5,6,16,15,10,12,15,8,6] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,8,6] [[2,13,7,17,14,15,17,3,13]]
    (by decide +kernel) (dead_all_cons checkedNode2256 rfl)

private theorem checkedNode2258 :
    Dead 4 [10,13,13,12,2,6,11,17,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,17,12] [[5,6,16,15,10,12,15,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode2257 rfl)

private theorem checkedNode2259 :
    Dead 1 [1,6,13,18,6,17,18,1,7] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,1,7] []
    (by decide +kernel) rfl

private theorem checkedNode2260 :
    Dead 2 [2,13,7,17,14,15,17,3,15] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,3,15] [[1,6,13,18,6,17,18,1,7]]
    (by decide +kernel) (dead_all_cons checkedNode2259 rfl)

private theorem checkedNode2261 :
    Dead 3 [5,6,16,15,10,12,15,8,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,8,11] [[2,13,7,17,14,15,17,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2260 rfl)

private theorem checkedNode2262 :
    Dead 4 [10,13,13,12,2,6,11,18,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,18,3] [[5,6,16,15,10,12,15,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2261 rfl)

private theorem checkedNode2263 :
    Dead 1 [1,6,13,18,6,17,18,1,8] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,1,8] []
    (by decide +kernel) rfl

private theorem checkedNode2264 :
    Dead 2 [2,13,7,17,14,15,17,3,16] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,3,16] [[1,6,13,18,6,17,18,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode2263 rfl)

private theorem checkedNode2265 :
    Dead 3 [5,6,16,15,10,12,15,8,12] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,8,12] [[2,13,7,17,14,15,17,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode2264 rfl)

private theorem checkedNode2266 :
    Dead 4 [10,13,13,12,2,6,11,18,4] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,18,4] [[5,6,16,15,10,12,15,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode2265 rfl)

private theorem checkedNode2267 :
    Dead 1 [1,6,13,18,6,17,18,1,9] = true :=
  dead_succ_of_cover 0 [1,6,13,18,6,17,18,1,9] []
    (by decide +kernel) rfl

private theorem checkedNode2268 :
    Dead 2 [2,13,7,17,14,15,17,3,18] = true :=
  dead_succ_of_cover 1 [2,13,7,17,14,15,17,3,18] [[1,6,13,18,6,17,18,1,9]]
    (by decide +kernel) (dead_all_cons checkedNode2267 rfl)

private theorem checkedNode2269 :
    Dead 3 [5,6,16,15,10,12,15,8,16] = true :=
  dead_succ_of_cover 2 [5,6,16,15,10,12,15,8,16] [[2,13,7,17,14,15,17,3,18]]
    (by decide +kernel) (dead_all_cons checkedNode2268 rfl)

private theorem checkedNode2270 :
    Dead 4 [10,13,13,12,2,6,11,18,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,18,12] [[5,6,16,15,10,12,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode2269 rfl)

private theorem checkedNode2271 :
    Dead 4 [10,13,13,12,2,6,11,18,13] = true :=
  dead_succ_of_cover 3 [10,13,13,12,2,6,11,18,13] [[5,6,16,15,10,12,15,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode2269 rfl)

private theorem checkedNode2272 :
    Dead 1 [1,6,13,18,8,0,7,15,1] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,15,1] []
    (by decide +kernel) rfl

private theorem checkedNode2273 :
    Dead 2 [2,13,7,17,17,0,15,10,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,10,4] [[1,6,13,18,8,0,7,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode2272 rfl)

private theorem checkedNode2274 :
    Dead 3 [5,6,16,15,15,2,11,1,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,1,10] [[2,13,7,17,17,0,15,10,4]]
    (by decide +kernel) (dead_all_cons checkedNode2273 rfl)

private theorem checkedNode2275 :
    Dead 4 [10,13,13,12,11,6,2,4,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,4,1] [[5,6,16,15,15,2,11,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode2274 rfl)

private theorem checkedNode2276 :
    Dead 1 [1,6,13,18,8,0,7,15,2] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,15,2] []
    (by decide +kernel) rfl

private theorem checkedNode2277 :
    Dead 2 [2,13,7,17,17,0,15,10,5] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,10,5] [[1,6,13,18,8,0,7,15,2]]
    (by decide +kernel) (dead_all_cons checkedNode2276 rfl)

private theorem checkedNode2278 :
    Dead 3 [5,6,16,15,15,2,11,1,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,1,11] [[2,13,7,17,17,0,15,10,5]]
    (by decide +kernel) (dead_all_cons checkedNode2277 rfl)

private theorem checkedNode2279 :
    Dead 4 [10,13,13,12,11,6,2,4,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,4,2] [[5,6,16,15,15,2,11,1,11]]
    (by decide +kernel) (dead_all_cons checkedNode2278 rfl)

private theorem checkedNode2280 :
    Dead 1 [1,6,13,18,8,0,7,15,3] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,15,3] []
    (by decide +kernel) rfl

private theorem checkedNode2281 :
    Dead 2 [2,13,7,17,17,0,15,10,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,10,7] [[1,6,13,18,8,0,7,15,3]]
    (by decide +kernel) (dead_all_cons checkedNode2280 rfl)

private theorem checkedNode2282 :
    Dead 3 [5,6,16,15,15,2,11,1,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,1,15] [[2,13,7,17,17,0,15,10,7]]
    (by decide +kernel) (dead_all_cons checkedNode2281 rfl)

private theorem checkedNode2283 :
    Dead 4 [10,13,13,12,11,6,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,4,10] [[5,6,16,15,15,2,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode2282 rfl)

private theorem checkedNode2284 :
    Dead 4 [10,13,13,12,11,6,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,4,11] [[5,6,16,15,15,2,11,1,15]]
    (by decide +kernel) (dead_all_cons checkedNode2282 rfl)

private theorem checkedNode2285 :
    Dead 1 [1,6,13,18,8,0,7,15,11] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,15,11] []
    (by decide +kernel) rfl

private theorem checkedNode2286 :
    Dead 2 [2,13,7,17,17,0,15,11,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,11,4] [[1,6,13,18,8,0,7,15,11]]
    (by decide +kernel) (dead_all_cons checkedNode2285 rfl)

private theorem checkedNode2287 :
    Dead 3 [5,6,16,15,15,2,11,3,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,3,10] [[2,13,7,17,17,0,15,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode2286 rfl)

private theorem checkedNode2288 :
    Dead 4 [10,13,13,12,11,6,2,8,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,8,1] [[5,6,16,15,15,2,11,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode2287 rfl)

private theorem checkedNode2289 :
    Dead 1 [1,6,13,18,8,0,7,15,12] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,15,12] []
    (by decide +kernel) rfl

private theorem checkedNode2290 :
    Dead 2 [2,13,7,17,17,0,15,11,5] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,11,5] [[1,6,13,18,8,0,7,15,12]]
    (by decide +kernel) (dead_all_cons checkedNode2289 rfl)

private theorem checkedNode2291 :
    Dead 3 [5,6,16,15,15,2,11,3,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,3,11] [[2,13,7,17,17,0,15,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode2290 rfl)

private theorem checkedNode2292 :
    Dead 4 [10,13,13,12,11,6,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,8,2] [[5,6,16,15,15,2,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode2291 rfl)

private theorem checkedNode2293 :
    Dead 4 [10,13,13,12,11,6,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,8,3] [[5,6,16,15,15,2,11,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode2291 rfl)

private theorem checkedNode2294 :
    Dead 1 [1,6,13,18,8,0,7,15,13] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,15,13] []
    (by decide +kernel) rfl

private theorem checkedNode2295 :
    Dead 2 [2,13,7,17,17,0,15,11,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,11,7] [[1,6,13,18,8,0,7,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode2294 rfl)

private theorem checkedNode2296 :
    Dead 3 [5,6,16,15,15,2,11,3,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,3,15] [[2,13,7,17,17,0,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode2295 rfl)

private theorem checkedNode2297 :
    Dead 4 [10,13,13,12,11,6,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,8,10] [[5,6,16,15,15,2,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2296 rfl)

private theorem checkedNode2298 :
    Dead 4 [10,13,13,12,11,6,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,8,11] [[5,6,16,15,15,2,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2296 rfl)

private theorem checkedNode2299 :
    Dead 3 [5,6,16,15,15,2,11,3,16] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,3,16] [[2,13,7,17,17,0,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode2295 rfl)

private theorem checkedNode2300 :
    Dead 4 [10,13,13,12,11,6,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,8,12] [[5,6,16,15,15,2,11,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode2299 rfl)

private theorem checkedNode2301 :
    Dead 1 [1,6,13,18,8,0,7,15,14] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,15,14] []
    (by decide +kernel) rfl

private theorem checkedNode2302 :
    Dead 2 [2,13,7,17,17,0,15,11,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,11,10] [[1,6,13,18,8,0,7,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode2301 rfl)

private theorem checkedNode2303 :
    Dead 3 [5,6,16,15,15,2,11,4,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,4,1] [[2,13,7,17,17,0,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2302 rfl)

private theorem checkedNode2304 :
    Dead 2 [2,13,7,17,17,0,15,14,0] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,14,0] []
    (by decide +kernel) rfl

private theorem checkedNode2305 :
    Dead 3 [5,6,16,15,15,2,11,9,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,9,1] [[2,13,7,17,17,0,15,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode2304 rfl)

private theorem checkedNode2306 :
    Dead 4 [10,13,13,12,11,6,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,9,3] [[5,6,16,15,15,2,11,4,1],[5,6,16,15,15,2,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode2303 (dead_all_cons checkedNode2305 rfl))

private theorem checkedNode2307 :
    Dead 3 [5,6,16,15,15,2,11,4,2] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,4,2] [[2,13,7,17,17,0,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2302 rfl)

private theorem checkedNode2308 :
    Dead 4 [10,13,13,12,11,6,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,9,4] [[5,6,16,15,15,2,11,4,2],[5,6,16,15,15,2,11,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode2307 (dead_all_cons checkedNode2305 rfl))

private theorem checkedNode2309 :
    Dead 1 [1,6,13,18,8,0,7,16,4] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,16,4] []
    (by decide +kernel) rfl

private theorem checkedNode2310 :
    Dead 1 [1,6,13,18,8,0,7,16,9] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,16,9] []
    (by decide +kernel) rfl

private theorem checkedNode2311 :
    Dead 2 [2,13,7,17,17,0,15,12,9] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,12,9] [[1,6,13,18,8,0,7,16,4],[1,6,13,18,8,0,7,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode2309 (dead_all_cons checkedNode2310 rfl))

private theorem checkedNode2312 :
    Dead 3 [5,6,16,15,15,2,11,6,0] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,6,0] [[2,13,7,17,17,0,15,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode2311 rfl)

private theorem checkedNode2313 :
    Dead 4 [10,13,13,12,11,6,2,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,13,1] [[5,6,16,15,15,2,11,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode2312 rfl)

private theorem checkedNode2314 :
    Dead 2 [2,13,7,17,17,0,15,12,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,12,10] [[1,6,13,18,8,0,7,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode2309 rfl)

private theorem checkedNode2315 :
    Dead 3 [5,6,16,15,15,2,11,6,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,6,1] [[2,13,7,17,17,0,15,12,10]]
    (by decide +kernel) (dead_all_cons checkedNode2314 rfl)

private theorem checkedNode2316 :
    Dead 4 [10,13,13,12,11,6,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,13,2] [[5,6,16,15,15,2,11,6,1]]
    (by decide +kernel) (dead_all_cons checkedNode2315 rfl)

private theorem checkedNode2317 :
    Dead 1 [1,6,13,18,8,0,7,16,5] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,16,5] []
    (by decide +kernel) rfl

private theorem checkedNode2318 :
    Dead 2 [2,13,7,17,17,0,15,12,12] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,12,12] [[1,6,13,18,8,0,7,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode2317 rfl)

private theorem checkedNode2319 :
    Dead 3 [5,6,16,15,15,2,11,6,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,6,5] [[2,13,7,17,17,0,15,12,12]]
    (by decide +kernel) (dead_all_cons checkedNode2318 rfl)

private theorem checkedNode2320 :
    Dead 4 [10,13,13,12,11,6,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,13,10] [[5,6,16,15,15,2,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode2319 rfl)

private theorem checkedNode2321 :
    Dead 4 [10,13,13,12,11,6,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,13,11] [[5,6,16,15,15,2,11,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode2319 rfl)

private theorem checkedNode2322 :
    Dead 1 [1,6,13,18,8,0,7,16,14] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode2323 :
    Dead 2 [2,13,7,17,17,0,15,13,9] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,13,9] [[1,6,13,18,8,0,7,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode2322 rfl)

private theorem checkedNode2324 :
    Dead 3 [5,6,16,15,15,2,11,8,0] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,8,0] [[2,13,7,17,17,0,15,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode2323 rfl)

private theorem checkedNode2325 :
    Dead 4 [10,13,13,12,11,6,2,17,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,17,1] [[5,6,16,15,15,2,11,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode2324 rfl)

private theorem checkedNode2326 :
    Dead 2 [2,13,7,17,17,0,15,13,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,13,10] [[1,6,13,18,8,0,7,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode2322 rfl)

private theorem checkedNode2327 :
    Dead 3 [5,6,16,15,15,2,11,8,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,8,1] [[2,13,7,17,17,0,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2326 rfl)

private theorem checkedNode2328 :
    Dead 4 [10,13,13,12,11,6,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,17,2] [[5,6,16,15,15,2,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2327 rfl)

private theorem checkedNode2329 :
    Dead 4 [10,13,13,12,11,6,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,17,3] [[5,6,16,15,15,2,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2327 rfl)

private theorem checkedNode2330 :
    Dead 1 [1,6,13,18,8,0,7,16,15] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode2331 :
    Dead 2 [2,13,7,17,17,0,15,13,12] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,13,12] [[1,6,13,18,8,0,7,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode2330 rfl)

private theorem checkedNode2332 :
    Dead 3 [5,6,16,15,15,2,11,8,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,8,5] [[2,13,7,17,17,0,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode2331 rfl)

private theorem checkedNode2333 :
    Dead 4 [10,13,13,12,11,6,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,17,10] [[5,6,16,15,15,2,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode2332 rfl)

private theorem checkedNode2334 :
    Dead 4 [10,13,13,12,11,6,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,17,11] [[5,6,16,15,15,2,11,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode2332 rfl)

private theorem checkedNode2335 :
    Dead 3 [5,6,16,15,15,2,11,8,6] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,8,6] [[2,13,7,17,17,0,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode2331 rfl)

private theorem checkedNode2336 :
    Dead 4 [10,13,13,12,11,6,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,17,12] [[5,6,16,15,15,2,11,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode2335 rfl)

private theorem checkedNode2337 :
    Dead 1 [1,6,13,18,8,0,7,16,17] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,16,17] []
    (by decide +kernel) rfl

private theorem checkedNode2338 :
    Dead 2 [2,13,7,17,17,0,15,13,15] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,13,15] [[1,6,13,18,8,0,7,16,17]]
    (by decide +kernel) (dead_all_cons checkedNode2337 rfl)

private theorem checkedNode2339 :
    Dead 3 [5,6,16,15,15,2,11,8,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,8,11] [[2,13,7,17,17,0,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2338 rfl)

private theorem checkedNode2340 :
    Dead 4 [10,13,13,12,11,6,2,18,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,18,3] [[5,6,16,15,15,2,11,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2339 rfl)

private theorem checkedNode2341 :
    Dead 3 [5,6,16,15,15,2,11,8,12] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,8,12] [[2,13,7,17,17,0,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2338 rfl)

private theorem checkedNode2342 :
    Dead 4 [10,13,13,12,11,6,2,18,4] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,18,4] [[5,6,16,15,15,2,11,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode2341 rfl)

private theorem checkedNode2343 :
    Dead 1 [1,6,13,18,8,0,7,16,18] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,7,16,18] []
    (by decide +kernel) rfl

private theorem checkedNode2344 :
    Dead 2 [2,13,7,17,17,0,15,13,17] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,15,13,17] [[1,6,13,18,8,0,7,16,18]]
    (by decide +kernel) (dead_all_cons checkedNode2343 rfl)

private theorem checkedNode2345 :
    Dead 3 [5,6,16,15,15,2,11,8,16] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,11,8,16] [[2,13,7,17,17,0,15,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode2344 rfl)

private theorem checkedNode2346 :
    Dead 4 [10,13,13,12,11,6,2,18,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,18,12] [[5,6,16,15,15,2,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode2345 rfl)

private theorem checkedNode2347 :
    Dead 4 [10,13,13,12,11,6,2,18,13] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,2,18,13] [[5,6,16,15,15,2,11,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode2345 rfl)

private theorem checkedNode2348 :
    Dead 1 [1,6,13,18,8,0,8,17,11] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,8,17,11] []
    (by decide +kernel) rfl

private theorem checkedNode2349 :
    Dead 2 [2,13,7,17,17,0,17,15,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,15,4] [[1,6,13,18,8,0,8,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode2348 rfl)

private theorem checkedNode2350 :
    Dead 3 [5,6,16,15,15,2,15,11,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,11,10] [[2,13,7,17,17,0,17,15,4]]
    (by decide +kernel) (dead_all_cons checkedNode2349 rfl)

private theorem checkedNode2351 :
    Dead 4 [10,13,13,12,11,6,11,4,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,4,1] [[5,6,16,15,15,2,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2350 rfl)

private theorem checkedNode2352 :
    Dead 4 [10,13,13,12,11,6,11,4,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,4,2] [[5,6,16,15,15,2,15,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2350 rfl)

private theorem checkedNode2353 :
    Dead 1 [1,6,13,18,8,0,8,17,12] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,8,17,12] []
    (by decide +kernel) rfl

private theorem checkedNode2354 :
    Dead 2 [2,13,7,17,17,0,17,15,6] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,15,6] [[1,6,13,18,8,0,8,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode2353 rfl)

private theorem checkedNode2355 :
    Dead 3 [5,6,16,15,15,2,15,11,14] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,11,14] [[2,13,7,17,17,0,17,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode2354 rfl)

private theorem checkedNode2356 :
    Dead 4 [10,13,13,12,11,6,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,4,10] [[5,6,16,15,15,2,15,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode2355 rfl)

private theorem checkedNode2357 :
    Dead 1 [1,6,13,18,8,0,8,17,13] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,8,17,13] []
    (by decide +kernel) rfl

private theorem checkedNode2358 :
    Dead 2 [2,13,7,17,17,0,17,15,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,15,7] [[1,6,13,18,8,0,8,17,13]]
    (by decide +kernel) (dead_all_cons checkedNode2357 rfl)

private theorem checkedNode2359 :
    Dead 3 [5,6,16,15,15,2,15,11,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,11,15] [[2,13,7,17,17,0,17,15,7]]
    (by decide +kernel) (dead_all_cons checkedNode2358 rfl)

private theorem checkedNode2360 :
    Dead 4 [10,13,13,12,11,6,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,4,11] [[5,6,16,15,15,2,15,11,15]]
    (by decide +kernel) (dead_all_cons checkedNode2359 rfl)

private theorem checkedNode2361 :
    Dead 1 [1,6,13,18,8,0,8,18,1] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,8,18,1] []
    (by decide +kernel) rfl

private theorem checkedNode2362 :
    Dead 2 [2,13,7,17,17,0,17,16,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,16,4] [[1,6,13,18,8,0,8,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode2361 rfl)

private theorem checkedNode2363 :
    Dead 3 [5,6,16,15,15,2,15,13,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,13,10] [[2,13,7,17,17,0,17,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode2362 rfl)

private theorem checkedNode2364 :
    Dead 4 [10,13,13,12,11,6,11,8,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,8,1] [[5,6,16,15,15,2,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2363 rfl)

private theorem checkedNode2365 :
    Dead 4 [10,13,13,12,11,6,11,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,8,2] [[5,6,16,15,15,2,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2363 rfl)

private theorem checkedNode2366 :
    Dead 1 [1,6,13,18,8,0,8,18,2] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,8,18,2] []
    (by decide +kernel) rfl

private theorem checkedNode2367 :
    Dead 2 [2,13,7,17,17,0,17,16,5] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,16,5] [[1,6,13,18,8,0,8,18,2]]
    (by decide +kernel) (dead_all_cons checkedNode2366 rfl)

private theorem checkedNode2368 :
    Dead 3 [5,6,16,15,15,2,15,13,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,13,11] [[2,13,7,17,17,0,17,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode2367 rfl)

private theorem checkedNode2369 :
    Dead 4 [10,13,13,12,11,6,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,8,3] [[5,6,16,15,15,2,15,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode2368 rfl)

private theorem checkedNode2370 :
    Dead 2 [2,13,7,17,17,0,17,16,6] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,16,6] [[1,6,13,18,8,0,8,18,2]]
    (by decide +kernel) (dead_all_cons checkedNode2366 rfl)

private theorem checkedNode2371 :
    Dead 3 [5,6,16,15,15,2,15,13,14] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,13,14] [[2,13,7,17,17,0,17,16,6]]
    (by decide +kernel) (dead_all_cons checkedNode2370 rfl)

private theorem checkedNode2372 :
    Dead 4 [10,13,13,12,11,6,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,8,10] [[5,6,16,15,15,2,15,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode2371 rfl)

private theorem checkedNode2373 :
    Dead 1 [1,6,13,18,8,0,8,18,3] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,8,18,3] []
    (by decide +kernel) rfl

private theorem checkedNode2374 :
    Dead 2 [2,13,7,17,17,0,17,16,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,16,7] [[1,6,13,18,8,0,8,18,3]]
    (by decide +kernel) (dead_all_cons checkedNode2373 rfl)

private theorem checkedNode2375 :
    Dead 3 [5,6,16,15,15,2,15,13,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,13,15] [[2,13,7,17,17,0,17,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode2374 rfl)

private theorem checkedNode2376 :
    Dead 4 [10,13,13,12,11,6,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,8,11] [[5,6,16,15,15,2,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2375 rfl)

private theorem checkedNode2377 :
    Dead 4 [10,13,13,12,11,6,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,8,12] [[5,6,16,15,15,2,15,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2375 rfl)

private theorem checkedNode2378 :
    Dead 1 [1,6,13,18,8,0,8,18,14] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,8,18,14] []
    (by decide +kernel) rfl

private theorem checkedNode2379 :
    Dead 2 [2,13,7,17,17,0,17,17,9] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,17,9] [[1,6,13,18,8,0,8,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode2378 rfl)

private theorem checkedNode2380 :
    Dead 3 [5,6,16,15,15,2,15,16,0] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,16,0] [[2,13,7,17,17,0,17,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode2379 rfl)

private theorem checkedNode2381 :
    Dead 4 [10,13,13,12,11,6,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,13,1] [[5,6,16,15,15,2,15,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode2380 rfl)

private theorem checkedNode2382 :
    Dead 4 [10,13,13,12,11,6,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,13,2] [[5,6,16,15,15,2,15,16,0]]
    (by decide +kernel) (dead_all_cons checkedNode2380 rfl)

private theorem checkedNode2383 :
    Dead 1 [1,6,13,18,8,0,8,18,15] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,0,8,18,15] []
    (by decide +kernel) rfl

private theorem checkedNode2384 :
    Dead 2 [2,13,7,17,17,0,17,17,11] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,17,11] [[1,6,13,18,8,0,8,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2383 rfl)

private theorem checkedNode2385 :
    Dead 3 [5,6,16,15,15,2,15,16,4] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,16,4] [[2,13,7,17,17,0,17,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode2384 rfl)

private theorem checkedNode2386 :
    Dead 4 [10,13,13,12,11,6,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,13,10] [[5,6,16,15,15,2,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode2385 rfl)

private theorem checkedNode2387 :
    Dead 2 [2,13,7,17,17,0,17,17,12] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,0,17,17,12] [[1,6,13,18,8,0,8,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2383 rfl)

private theorem checkedNode2388 :
    Dead 3 [5,6,16,15,15,2,15,16,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,2,15,16,5] [[2,13,7,17,17,0,17,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode2387 rfl)

private theorem checkedNode2389 :
    Dead 4 [10,13,13,12,11,6,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,6,11,13,11] [[5,6,16,15,15,2,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode2388 rfl)

private theorem checkedNode2390 :
    Dead 1 [1,6,13,18,8,1,10,5,0] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,5,0] []
    (by decide +kernel) rfl

private theorem checkedNode2391 :
    Dead 2 [2,13,7,17,17,3,0,11,0] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,11,0] [[1,6,13,18,8,1,10,5,0]]
    (by decide +kernel) (dead_all_cons checkedNode2390 rfl)

private theorem checkedNode2392 :
    Dead 3 [5,6,16,15,15,7,1,2,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,2,1] [[2,13,7,17,17,3,0,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode2391 rfl)

private theorem checkedNode2393 :
    Dead 4 [10,13,13,12,11,15,2,4,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,4,2] [[5,6,16,15,15,7,1,2,1]]
    (by decide +kernel) (dead_all_cons checkedNode2392 rfl)

private theorem checkedNode2394 :
    Dead 1 [1,6,13,18,8,1,10,5,1] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,5,1] []
    (by decide +kernel) rfl

private theorem checkedNode2395 :
    Dead 2 [2,13,7,17,17,3,0,11,2] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,11,2] [[1,6,13,18,8,1,10,5,1]]
    (by decide +kernel) (dead_all_cons checkedNode2394 rfl)

private theorem checkedNode2396 :
    Dead 3 [5,6,16,15,15,7,1,2,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,2,5] [[2,13,7,17,17,3,0,11,2]]
    (by decide +kernel) (dead_all_cons checkedNode2395 rfl)

private theorem checkedNode2397 :
    Dead 4 [10,13,13,12,11,15,2,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,4,10] [[5,6,16,15,15,7,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode2396 rfl)

private theorem checkedNode2398 :
    Dead 4 [10,13,13,12,11,15,2,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,4,11] [[5,6,16,15,15,7,1,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode2396 rfl)

private theorem checkedNode2399 :
    Dead 1 [1,6,13,18,8,1,10,5,10] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,5,10] []
    (by decide +kernel) rfl

private theorem checkedNode2400 :
    Dead 2 [2,13,7,17,17,3,0,12,0] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,12,0] [[1,6,13,18,8,1,10,5,10]]
    (by decide +kernel) (dead_all_cons checkedNode2399 rfl)

private theorem checkedNode2401 :
    Dead 3 [5,6,16,15,15,7,1,4,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,4,1] [[2,13,7,17,17,3,0,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode2400 rfl)

private theorem checkedNode2402 :
    Dead 4 [10,13,13,12,11,15,2,8,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,8,2] [[5,6,16,15,15,7,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode2401 rfl)

private theorem checkedNode2403 :
    Dead 4 [10,13,13,12,11,15,2,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,8,3] [[5,6,16,15,15,7,1,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode2401 rfl)

private theorem checkedNode2404 :
    Dead 1 [1,6,13,18,8,1,10,5,11] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,5,11] []
    (by decide +kernel) rfl

private theorem checkedNode2405 :
    Dead 2 [2,13,7,17,17,3,0,12,2] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,12,2] [[1,6,13,18,8,1,10,5,11]]
    (by decide +kernel) (dead_all_cons checkedNode2404 rfl)

private theorem checkedNode2406 :
    Dead 3 [5,6,16,15,15,7,1,4,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,4,5] [[2,13,7,17,17,3,0,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode2405 rfl)

private theorem checkedNode2407 :
    Dead 4 [10,13,13,12,11,15,2,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,8,10] [[5,6,16,15,15,7,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode2406 rfl)

private theorem checkedNode2408 :
    Dead 4 [10,13,13,12,11,15,2,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,8,11] [[5,6,16,15,15,7,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode2406 rfl)

private theorem checkedNode2409 :
    Dead 3 [5,6,16,15,15,7,1,4,6] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,4,6] [[2,13,7,17,17,3,0,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode2405 rfl)

private theorem checkedNode2410 :
    Dead 4 [10,13,13,12,11,15,2,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,8,12] [[5,6,16,15,15,7,1,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode2409 rfl)

private theorem checkedNode2411 :
    Dead 1 [1,6,13,18,8,1,10,5,12] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,5,12] []
    (by decide +kernel) rfl

private theorem checkedNode2412 :
    Dead 2 [2,13,7,17,17,3,0,12,5] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,12,5] [[1,6,13,18,8,1,10,5,12]]
    (by decide +kernel) (dead_all_cons checkedNode2411 rfl)

private theorem checkedNode2413 :
    Dead 3 [5,6,16,15,15,7,1,4,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,4,11] [[2,13,7,17,17,3,0,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode2412 rfl)

private theorem checkedNode2414 :
    Dead 4 [10,13,13,12,11,15,2,9,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,9,3] [[5,6,16,15,15,7,1,4,11]]
    (by decide +kernel) (dead_all_cons checkedNode2413 rfl)

private theorem checkedNode2415 :
    Dead 3 [5,6,16,15,15,7,1,4,12] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,4,12] [[2,13,7,17,17,3,0,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode2412 rfl)

private theorem checkedNode2416 :
    Dead 4 [10,13,13,12,11,15,2,9,4] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,9,4] [[5,6,16,15,15,7,1,4,12]]
    (by decide +kernel) (dead_all_cons checkedNode2415 rfl)

private theorem checkedNode2417 :
    Dead 1 [1,6,13,18,8,1,10,6,2] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,6,2] []
    (by decide +kernel) rfl

private theorem checkedNode2418 :
    Dead 2 [2,13,7,17,17,3,0,13,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,13,4] [[1,6,13,18,8,1,10,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode2417 rfl)

private theorem checkedNode2419 :
    Dead 3 [5,6,16,15,15,7,1,6,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,6,10] [[2,13,7,17,17,3,0,13,4]]
    (by decide +kernel) (dead_all_cons checkedNode2418 rfl)

private theorem checkedNode2420 :
    Dead 4 [10,13,13,12,11,15,2,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,13,1] [[5,6,16,15,15,7,1,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode2419 rfl)

private theorem checkedNode2421 :
    Dead 2 [2,13,7,17,17,3,0,13,5] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,13,5] [[1,6,13,18,8,1,10,6,2]]
    (by decide +kernel) (dead_all_cons checkedNode2417 rfl)

private theorem checkedNode2422 :
    Dead 3 [5,6,16,15,15,7,1,6,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,6,11] [[2,13,7,17,17,3,0,13,5]]
    (by decide +kernel) (dead_all_cons checkedNode2421 rfl)

private theorem checkedNode2423 :
    Dead 4 [10,13,13,12,11,15,2,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,13,2] [[5,6,16,15,15,7,1,6,11]]
    (by decide +kernel) (dead_all_cons checkedNode2422 rfl)

private theorem checkedNode2424 :
    Dead 1 [1,6,13,18,8,1,10,6,3] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,6,3] []
    (by decide +kernel) rfl

private theorem checkedNode2425 :
    Dead 2 [2,13,7,17,17,3,0,13,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,13,7] [[1,6,13,18,8,1,10,6,3]]
    (by decide +kernel) (dead_all_cons checkedNode2424 rfl)

private theorem checkedNode2426 :
    Dead 3 [5,6,16,15,15,7,1,6,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,6,15] [[2,13,7,17,17,3,0,13,7]]
    (by decide +kernel) (dead_all_cons checkedNode2425 rfl)

private theorem checkedNode2427 :
    Dead 4 [10,13,13,12,11,15,2,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,13,10] [[5,6,16,15,15,7,1,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode2426 rfl)

private theorem checkedNode2428 :
    Dead 4 [10,13,13,12,11,15,2,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,13,11] [[5,6,16,15,15,7,1,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode2426 rfl)

private theorem checkedNode2429 :
    Dead 1 [1,6,13,18,8,1,10,6,12] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,6,12] []
    (by decide +kernel) rfl

private theorem checkedNode2430 :
    Dead 2 [2,13,7,17,17,3,0,14,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,14,4] [[1,6,13,18,8,1,10,6,12]]
    (by decide +kernel) (dead_all_cons checkedNode2429 rfl)

private theorem checkedNode2431 :
    Dead 3 [5,6,16,15,15,7,1,8,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,8,10] [[2,13,7,17,17,3,0,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode2430 rfl)

private theorem checkedNode2432 :
    Dead 4 [10,13,13,12,11,15,2,17,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,17,1] [[5,6,16,15,15,7,1,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode2431 rfl)

private theorem checkedNode2433 :
    Dead 2 [2,13,7,17,17,3,0,14,5] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,14,5] [[1,6,13,18,8,1,10,6,12]]
    (by decide +kernel) (dead_all_cons checkedNode2429 rfl)

private theorem checkedNode2434 :
    Dead 3 [5,6,16,15,15,7,1,8,11] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,8,11] [[2,13,7,17,17,3,0,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2433 rfl)

private theorem checkedNode2435 :
    Dead 4 [10,13,13,12,11,15,2,17,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,17,2] [[5,6,16,15,15,7,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2434 rfl)

private theorem checkedNode2436 :
    Dead 4 [10,13,13,12,11,15,2,17,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,17,3] [[5,6,16,15,15,7,1,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2434 rfl)

private theorem checkedNode2437 :
    Dead 1 [1,6,13,18,8,1,10,6,13] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,6,13] []
    (by decide +kernel) rfl

private theorem checkedNode2438 :
    Dead 2 [2,13,7,17,17,3,0,14,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,14,7] [[1,6,13,18,8,1,10,6,13]]
    (by decide +kernel) (dead_all_cons checkedNode2437 rfl)

private theorem checkedNode2439 :
    Dead 3 [5,6,16,15,15,7,1,8,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,8,15] [[2,13,7,17,17,3,0,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode2438 rfl)

private theorem checkedNode2440 :
    Dead 4 [10,13,13,12,11,15,2,17,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,17,10] [[5,6,16,15,15,7,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode2439 rfl)

private theorem checkedNode2441 :
    Dead 4 [10,13,13,12,11,15,2,17,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,17,11] [[5,6,16,15,15,7,1,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode2439 rfl)

private theorem checkedNode2442 :
    Dead 3 [5,6,16,15,15,7,1,8,16] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,8,16] [[2,13,7,17,17,3,0,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode2438 rfl)

private theorem checkedNode2443 :
    Dead 4 [10,13,13,12,11,15,2,17,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,17,12] [[5,6,16,15,15,7,1,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode2442 rfl)

private theorem checkedNode2444 :
    Dead 1 [1,6,13,18,8,1,10,4,5] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,4,5] []
    (by decide +kernel) rfl

private theorem checkedNode2445 :
    Dead 1 [1,6,13,18,8,1,10,9,4] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,9,4] []
    (by decide +kernel) rfl

private theorem checkedNode2446 :
    Dead 2 [2,13,7,17,17,3,0,9,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,9,10] [[1,6,13,18,8,1,10,4,5],[1,6,13,18,8,1,10,9,4]]
    (by decide +kernel) (dead_all_cons checkedNode2444 (dead_all_cons checkedNode2445 rfl))

private theorem checkedNode2447 :
    Dead 1 [1,6,13,18,8,1,10,6,15] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,6,15] []
    (by decide +kernel) rfl

private theorem checkedNode2448 :
    Dead 2 [2,13,7,17,17,3,0,14,10] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,14,10] [[1,6,13,18,8,1,10,6,15]]
    (by decide +kernel) (dead_all_cons checkedNode2447 rfl)

private theorem checkedNode2449 :
    Dead 3 [5,6,16,15,15,7,1,9,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,9,1] [[2,13,7,17,17,3,0,9,10],[2,13,7,17,17,3,0,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode2446 (dead_all_cons checkedNode2448 rfl))

private theorem checkedNode2450 :
    Dead 4 [10,13,13,12,11,15,2,18,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,18,3] [[5,6,16,15,15,7,1,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode2449 rfl)

private theorem checkedNode2451 :
    Dead 1 [1,6,13,18,8,1,10,9,5] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,9,5] []
    (by decide +kernel) rfl

private theorem checkedNode2452 :
    Dead 2 [2,13,7,17,17,3,0,9,11] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,9,11] [[1,6,13,18,8,1,10,4,5],[1,6,13,18,8,1,10,9,5]]
    (by decide +kernel) (dead_all_cons checkedNode2444 (dead_all_cons checkedNode2451 rfl))

private theorem checkedNode2453 :
    Dead 3 [5,6,16,15,15,7,1,9,2] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,9,2] [[2,13,7,17,17,3,0,9,11],[2,13,7,17,17,3,0,14,10]]
    (by decide +kernel) (dead_all_cons checkedNode2452 (dead_all_cons checkedNode2448 rfl))

private theorem checkedNode2454 :
    Dead 4 [10,13,13,12,11,15,2,18,4] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,18,4] [[5,6,16,15,15,7,1,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode2453 rfl)

private theorem checkedNode2455 :
    Dead 1 [1,6,13,18,8,1,10,4,6] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,4,6] []
    (by decide +kernel) rfl

private theorem checkedNode2456 :
    Dead 1 [1,6,13,18,8,1,10,9,6] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,9,6] []
    (by decide +kernel) rfl

private theorem checkedNode2457 :
    Dead 2 [2,13,7,17,17,3,0,9,13] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,9,13] [[1,6,13,18,8,1,10,4,6],[1,6,13,18,8,1,10,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode2455 (dead_all_cons checkedNode2456 rfl))

private theorem checkedNode2458 :
    Dead 1 [1,6,13,18,8,1,10,6,16] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,10,6,16] []
    (by decide +kernel) rfl

private theorem checkedNode2459 :
    Dead 2 [2,13,7,17,17,3,0,14,12] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,0,14,12] [[1,6,13,18,8,1,10,6,16]]
    (by decide +kernel) (dead_all_cons checkedNode2458 rfl)

private theorem checkedNode2460 :
    Dead 3 [5,6,16,15,15,7,1,9,6] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,1,9,6] [[2,13,7,17,17,3,0,9,13],[2,13,7,17,17,3,0,14,12]]
    (by decide +kernel) (dead_all_cons checkedNode2457 (dead_all_cons checkedNode2459 rfl))

private theorem checkedNode2461 :
    Dead 4 [10,13,13,12,11,15,2,18,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,18,12] [[5,6,16,15,15,7,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode2460 rfl)

private theorem checkedNode2462 :
    Dead 4 [10,13,13,12,11,15,2,18,13] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,2,18,13] [[5,6,16,15,15,7,1,9,6]]
    (by decide +kernel) (dead_all_cons checkedNode2460 rfl)

private theorem checkedNode2463 :
    Dead 1 [1,6,13,18,8,1,11,7,10] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,11,7,10] []
    (by decide +kernel) rfl

private theorem checkedNode2464 :
    Dead 2 [2,13,7,17,17,3,2,16,1] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,2,16,1] [[1,6,13,18,8,1,11,7,10]]
    (by decide +kernel) (dead_all_cons checkedNode2463 rfl)

private theorem checkedNode2465 :
    Dead 3 [5,6,16,15,15,7,5,12,4] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,5,12,4] [[2,13,7,17,17,3,2,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode2464 rfl)

private theorem checkedNode2466 :
    Dead 4 [10,13,13,12,11,15,11,4,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,4,10] [[5,6,16,15,15,7,5,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode2465 rfl)

private theorem checkedNode2467 :
    Dead 1 [1,6,13,18,8,1,11,7,11] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,11,7,11] []
    (by decide +kernel) rfl

private theorem checkedNode2468 :
    Dead 2 [2,13,7,17,17,3,2,16,2] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,2,16,2] [[1,6,13,18,8,1,11,7,11]]
    (by decide +kernel) (dead_all_cons checkedNode2467 rfl)

private theorem checkedNode2469 :
    Dead 3 [5,6,16,15,15,7,5,12,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,5,12,5] [[2,13,7,17,17,3,2,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode2468 rfl)

private theorem checkedNode2470 :
    Dead 4 [10,13,13,12,11,15,11,4,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,4,11] [[5,6,16,15,15,7,5,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode2469 rfl)

private theorem checkedNode2471 :
    Dead 1 [1,6,13,18,8,1,11,8,0] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,11,8,0] []
    (by decide +kernel) rfl

private theorem checkedNode2472 :
    Dead 2 [2,13,7,17,17,3,2,17,0] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,2,17,0] [[1,6,13,18,8,1,11,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode2471 rfl)

private theorem checkedNode2473 :
    Dead 3 [5,6,16,15,15,7,5,14,1] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,5,14,1] [[2,13,7,17,17,3,2,17,0]]
    (by decide +kernel) (dead_all_cons checkedNode2472 rfl)

private theorem checkedNode2474 :
    Dead 4 [10,13,13,12,11,15,11,8,3] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,8,3] [[5,6,16,15,15,7,5,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode2473 rfl)

private theorem checkedNode2475 :
    Dead 2 [2,13,7,17,17,3,2,17,1] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,2,17,1] [[1,6,13,18,8,1,11,8,0]]
    (by decide +kernel) (dead_all_cons checkedNode2471 rfl)

private theorem checkedNode2476 :
    Dead 3 [5,6,16,15,15,7,5,14,4] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,5,14,4] [[2,13,7,17,17,3,2,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode2475 rfl)

private theorem checkedNode2477 :
    Dead 4 [10,13,13,12,11,15,11,8,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,8,10] [[5,6,16,15,15,7,5,14,4]]
    (by decide +kernel) (dead_all_cons checkedNode2476 rfl)

private theorem checkedNode2478 :
    Dead 1 [1,6,13,18,8,1,11,8,1] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,11,8,1] []
    (by decide +kernel) rfl

private theorem checkedNode2479 :
    Dead 2 [2,13,7,17,17,3,2,17,2] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,2,17,2] [[1,6,13,18,8,1,11,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2478 rfl)

private theorem checkedNode2480 :
    Dead 3 [5,6,16,15,15,7,5,14,5] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,5,14,5] [[2,13,7,17,17,3,2,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode2479 rfl)

private theorem checkedNode2481 :
    Dead 4 [10,13,13,12,11,15,11,8,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,8,11] [[5,6,16,15,15,7,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2480 rfl)

private theorem checkedNode2482 :
    Dead 4 [10,13,13,12,11,15,11,8,12] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,8,12] [[5,6,16,15,15,7,5,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2480 rfl)

private theorem checkedNode2483 :
    Dead 1 [1,6,13,18,8,1,11,8,12] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,11,8,12] []
    (by decide +kernel) rfl

private theorem checkedNode2484 :
    Dead 2 [2,13,7,17,17,3,2,18,4] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,2,18,4] [[1,6,13,18,8,1,11,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode2483 rfl)

private theorem checkedNode2485 :
    Dead 3 [5,6,16,15,15,7,5,16,10] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,5,16,10] [[2,13,7,17,17,3,2,18,4]]
    (by decide +kernel) (dead_all_cons checkedNode2484 rfl)

private theorem checkedNode2486 :
    Dead 4 [10,13,13,12,11,15,11,13,1] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,13,1] [[5,6,16,15,15,7,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode2485 rfl)

private theorem checkedNode2487 :
    Dead 4 [10,13,13,12,11,15,11,13,2] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,13,2] [[5,6,16,15,15,7,5,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode2485 rfl)

private theorem checkedNode2488 :
    Dead 1 [1,6,13,18,8,1,11,8,13] = true :=
  dead_succ_of_cover 0 [1,6,13,18,8,1,11,8,13] []
    (by decide +kernel) rfl

private theorem checkedNode2489 :
    Dead 2 [2,13,7,17,17,3,2,18,6] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,2,18,6] [[1,6,13,18,8,1,11,8,13]]
    (by decide +kernel) (dead_all_cons checkedNode2488 rfl)

private theorem checkedNode2490 :
    Dead 3 [5,6,16,15,15,7,5,16,14] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,5,16,14] [[2,13,7,17,17,3,2,18,6]]
    (by decide +kernel) (dead_all_cons checkedNode2489 rfl)

private theorem checkedNode2491 :
    Dead 4 [10,13,13,12,11,15,11,13,10] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,13,10] [[5,6,16,15,15,7,5,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode2490 rfl)

private theorem checkedNode2492 :
    Dead 2 [2,13,7,17,17,3,2,18,7] = true :=
  dead_succ_of_cover 1 [2,13,7,17,17,3,2,18,7] [[1,6,13,18,8,1,11,8,13]]
    (by decide +kernel) (dead_all_cons checkedNode2488 rfl)

private theorem checkedNode2493 :
    Dead 3 [5,6,16,15,15,7,5,16,15] = true :=
  dead_succ_of_cover 2 [5,6,16,15,15,7,5,16,15] [[2,13,7,17,17,3,2,18,7]]
    (by decide +kernel) (dead_all_cons checkedNode2492 rfl)

private theorem checkedNode2494 :
    Dead 4 [10,13,13,12,11,15,11,13,11] = true :=
  dead_succ_of_cover 3 [10,13,13,12,11,15,11,13,11] [[5,6,16,15,15,7,5,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode2493 rfl)

private theorem checkedNode2495 :
    Dead 2 [1,5,10,6,0,0,16,7,5] = true :=
  dead_succ_of_cover 1 [1,5,10,6,0,0,16,7,5] []
    (by decide +kernel) rfl

private theorem checkedNode2496 :
    Dead 3 [2,11,0,13,0,1,12,15,11] = true :=
  dead_succ_of_cover 2 [2,11,0,13,0,1,12,15,11] [[1,5,10,6,0,0,16,7,5]]
    (by decide +kernel) (dead_all_cons checkedNode2495 rfl)

private theorem checkedNode2497 :
    Dead 4 [5,2,2,6,1,3,5,12,4] = true :=
  dead_succ_of_cover 3 [5,2,2,6,1,3,5,12,4] [[2,11,0,13,0,1,12,15,11]]
    (by decide +kernel) (dead_all_cons checkedNode2496 rfl)

private theorem checkedNode2498 :
    Dead 1 [1,4,6,0,0,0,16,15,6] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,15,6] []
    (by decide +kernel) rfl

private theorem checkedNode2499 :
    Dead 2 [2,8,12,0,0,1,13,11,14] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,11,14] [[1,4,6,0,0,0,16,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode2498 rfl)

private theorem checkedNode2500 :
    Dead 3 [4,17,4,1,0,3,7,4,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,4,10] [[2,8,12,0,0,1,13,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode2499 rfl)

private theorem checkedNode2501 :
    Dead 1 [1,4,4,15,1,15,13,10,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,10,9] []
    (by decide +kernel) rfl

private theorem checkedNode2502 :
    Dead 2 [2,8,9,10,4,11,8,2,0] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,2,0] [[1,4,4,15,1,15,13,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode2501 rfl)

private theorem checkedNode2503 :
    Dead 2 [2,8,14,9,14,10,18,1,10] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,1,10] []
    (by decide +kernel) rfl

private theorem checkedNode2504 :
    Dead 3 [4,17,9,0,10,2,17,4,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,4,0] [[2,8,9,10,4,11,8,2,0],[2,8,14,9,14,10,18,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode2502 (dead_all_cons checkedNode2503 rfl))

private theorem checkedNode2505 :
    Dead 4 [9,14,9,2,0,6,14,9,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,9,0] [[4,17,4,1,0,3,7,4,10],[4,17,9,0,10,2,17,4,0]]
    (by decide +kernel) (dead_all_cons checkedNode2500 (dead_all_cons checkedNode2504 rfl))

private theorem checkedNode2506 :
    Dead 2 [2,8,12,0,0,3,18,11,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,11,9] []
    (by decide +kernel) rfl

private theorem checkedNode2507 :
    Dead 3 [4,17,4,1,0,7,17,4,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,4,0] [[2,8,12,0,0,3,18,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode2506 rfl)

private theorem checkedNode2508 :
    Dead 1 [1,4,4,15,1,16,16,0,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,0,7] []
    (by decide +kernel) rfl

private theorem checkedNode2509 :
    Dead 2 [2,8,9,10,4,13,13,1,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,1,15] [[1,4,4,15,1,16,16,0,7]]
    (by decide +kernel) (dead_all_cons checkedNode2508 rfl)

private theorem checkedNode2510 :
    Dead 1 [1,4,7,4,17,6,1,11,2] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,11,2] []
    (by decide +kernel) rfl

private theorem checkedNode2511 :
    Dead 2 [2,8,14,9,14,13,3,2,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,2,5] [[1,4,7,4,17,6,1,11,2]]
    (by decide +kernel) (dead_all_cons checkedNode2510 rfl)

private theorem checkedNode2512 :
    Dead 3 [4,17,9,0,10,7,7,4,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,4,10] [[2,8,9,10,4,13,13,1,15],[2,8,14,9,14,13,3,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode2509 (dead_all_cons checkedNode2511 rfl))

private theorem checkedNode2513 :
    Dead 4 [9,14,9,2,0,15,14,9,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,9,0] [[4,17,4,1,0,7,17,4,0],[4,17,9,0,10,7,7,4,10]]
    (by decide +kernel) (dead_all_cons checkedNode2507 (dead_all_cons checkedNode2512 rfl))

private theorem checkedNode2514 :
    Dead 5 [10,4,4,12,2,6,11,4,10] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,4,10] [[5,2,2,6,1,3,5,12,4],[9,14,9,2,0,6,14,9,0],[9,14,9,2,0,15,14,9,0]]
    (by decide +kernel) (dead_all_cons checkedNode2497 (dead_all_cons checkedNode2505 (dead_all_cons checkedNode2513 rfl)))

private theorem checkedNode2515 :
    Dead 2 [1,5,10,6,0,0,16,7,6] = true :=
  dead_succ_of_cover 1 [1,5,10,6,0,0,16,7,6] []
    (by decide +kernel) rfl

private theorem checkedNode2516 :
    Dead 3 [2,11,0,13,0,1,12,15,12] = true :=
  dead_succ_of_cover 2 [2,11,0,13,0,1,12,15,12] [[1,5,10,6,0,0,16,7,6]]
    (by decide +kernel) (dead_all_cons checkedNode2515 rfl)

private theorem checkedNode2517 :
    Dead 4 [5,2,2,6,1,3,5,12,5] = true :=
  dead_succ_of_cover 3 [5,2,2,6,1,3,5,12,5] [[2,11,0,13,0,1,12,15,12]]
    (by decide +kernel) (dead_all_cons checkedNode2516 rfl)

private theorem checkedNode2518 :
    Dead 1 [1,4,4,15,1,15,13,11,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,11,14] []
    (by decide +kernel) rfl

private theorem checkedNode2519 :
    Dead 2 [2,8,9,10,4,11,8,4,10] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,4,10] [[1,4,4,15,1,15,13,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode2518 rfl)

private theorem checkedNode2520 :
    Dead 2 [2,8,14,9,14,10,18,4,0] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,4,0] []
    (by decide +kernel) rfl

private theorem checkedNode2521 :
    Dead 3 [4,17,9,0,10,2,17,9,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,9,0] [[2,8,9,10,4,11,8,4,10],[2,8,14,9,14,10,18,4,0]]
    (by decide +kernel) (dead_all_cons checkedNode2519 (dead_all_cons checkedNode2520 rfl))

private theorem checkedNode2522 :
    Dead 4 [9,14,9,2,0,6,14,9,1] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,9,1] [[4,17,4,1,0,3,7,4,10],[4,17,9,0,10,2,17,4,0],[4,17,9,0,10,2,17,9,0]]
    (by decide +kernel) (dead_all_cons checkedNode2500 (dead_all_cons checkedNode2504 (dead_all_cons checkedNode2521 rfl)))

private theorem checkedNode2523 :
    Dead 3 [4,17,4,1,0,7,17,9,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,9,0] []
    (by decide +kernel) rfl

private theorem checkedNode2524 :
    Dead 4 [9,14,9,2,0,15,14,9,1] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,9,1] [[4,17,4,1,0,7,17,4,0],[4,17,4,1,0,7,17,9,0],[4,17,9,0,10,7,7,4,10]]
    (by decide +kernel) (dead_all_cons checkedNode2507 (dead_all_cons checkedNode2523 (dead_all_cons checkedNode2512 rfl)))

private theorem checkedNode2525 :
    Dead 5 [10,4,4,12,2,6,11,4,11] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,4,11] [[5,2,2,6,1,3,5,12,5],[9,14,9,2,0,6,14,9,1],[9,14,9,2,0,15,14,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode2517 (dead_all_cons checkedNode2522 (dead_all_cons checkedNode2524 rfl)))

private theorem checkedNode2526 :
    Dead 2 [1,5,10,6,0,0,16,7,9] = true :=
  dead_succ_of_cover 1 [1,5,10,6,0,0,16,7,9] []
    (by decide +kernel) rfl

private theorem checkedNode2527 :
    Dead 2 [1,5,10,6,0,0,16,7,14] = true :=
  dead_succ_of_cover 1 [1,5,10,6,0,0,16,7,14] []
    (by decide +kernel) rfl

private theorem checkedNode2528 :
    Dead 3 [2,11,0,13,0,1,12,16,9] = true :=
  dead_succ_of_cover 2 [2,11,0,13,0,1,12,16,9] [[1,5,10,6,0,0,16,7,9],[1,5,10,6,0,0,16,7,14]]
    (by decide +kernel) (dead_all_cons checkedNode2526 (dead_all_cons checkedNode2527 rfl))

private theorem checkedNode2529 :
    Dead 4 [5,2,2,6,1,3,5,14,0] = true :=
  dead_succ_of_cover 3 [5,2,2,6,1,3,5,14,0] [[2,11,0,13,0,1,12,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode2528 rfl)

private theorem checkedNode2530 :
    Dead 1 [1,4,6,0,0,0,15,13,5] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,13,5] []
    (by decide +kernel) rfl

private theorem checkedNode2531 :
    Dead 2 [2,8,12,0,0,1,11,7,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,7,12] [[1,4,6,0,0,0,15,13,5]]
    (by decide +kernel) (dead_all_cons checkedNode2530 rfl)

private theorem checkedNode2532 :
    Dead 3 [4,17,4,1,0,3,2,16,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,16,4] [[2,8,12,0,0,1,11,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode2531 rfl)

private theorem checkedNode2533 :
    Dead 1 [1,4,6,0,0,0,15,13,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,13,4] []
    (by decide +kernel) rfl

private theorem checkedNode2534 :
    Dead 1 [1,4,6,0,0,0,15,13,9] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,13,9] []
    (by decide +kernel) rfl

private theorem checkedNode2535 :
    Dead 2 [2,8,12,0,0,1,11,7,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,7,9] [[1,4,6,0,0,0,15,13,4],[1,4,6,0,0,0,15,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode2533 (dead_all_cons checkedNode2534 rfl))

private theorem checkedNode2536 :
    Dead 1 [1,4,6,0,0,0,15,13,6] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,13,6] []
    (by decide +kernel) rfl

private theorem checkedNode2537 :
    Dead 2 [2,8,12,0,0,1,11,7,14] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,7,14] [[1,4,6,0,0,0,15,13,6]]
    (by decide +kernel) (dead_all_cons checkedNode2536 rfl)

private theorem checkedNode2538 :
    Dead 3 [4,17,4,1,0,3,2,16,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,16,9] [[2,8,12,0,0,1,11,7,9],[2,8,12,0,0,1,11,7,14]]
    (by decide +kernel) (dead_all_cons checkedNode2535 (dead_all_cons checkedNode2537 rfl))

private theorem checkedNode2539 :
    Dead 1 [1,4,4,15,1,15,12,8,8] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,12,8,8] []
    (by decide +kernel) rfl

private theorem checkedNode2540 :
    Dead 2 [2,8,9,10,4,11,5,17,16] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,17,16] [[1,4,4,15,1,15,12,8,8]]
    (by decide +kernel) (dead_all_cons checkedNode2539 rfl)

private theorem checkedNode2541 :
    Dead 1 [1,4,7,4,17,4,17,18,2] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,18,2] []
    (by decide +kernel) rfl

private theorem checkedNode2542 :
    Dead 2 [2,8,14,9,14,10,15,17,6] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,17,6] [[1,4,7,4,17,4,17,18,2]]
    (by decide +kernel) (dead_all_cons checkedNode2541 rfl)

private theorem checkedNode2543 :
    Dead 3 [4,17,9,0,10,2,12,15,14] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,15,14] [[2,8,9,10,4,11,5,17,16],[2,8,14,9,14,10,15,17,6]]
    (by decide +kernel) (dead_all_cons checkedNode2540 (dead_all_cons checkedNode2542 rfl))

private theorem checkedNode2544 :
    Dead 4 [9,14,9,2,0,6,5,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,12,9] [[4,17,4,1,0,3,2,16,4],[4,17,4,1,0,3,2,16,9],[4,17,9,0,10,2,12,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode2532 (dead_all_cons checkedNode2538 (dead_all_cons checkedNode2543 rfl)))

private theorem checkedNode2545 :
    Dead 1 [1,4,6,0,0,0,16,15,15] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,15,15] []
    (by decide +kernel) rfl

private theorem checkedNode2546 :
    Dead 2 [2,8,12,0,0,1,13,12,11] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,12,11] [[1,4,6,0,0,0,16,15,15]]
    (by decide +kernel) (dead_all_cons checkedNode2545 rfl)

private theorem checkedNode2547 :
    Dead 3 [4,17,4,1,0,3,7,6,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,6,4] [[2,8,12,0,0,1,13,12,11]]
    (by decide +kernel) (dead_all_cons checkedNode2546 rfl)

private theorem checkedNode2548 :
    Dead 1 [1,4,4,15,1,15,13,10,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,10,14] []
    (by decide +kernel) rfl

private theorem checkedNode2549 :
    Dead 2 [2,8,9,10,4,11,8,2,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,2,9] [[1,4,4,15,1,15,13,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode2548 rfl)

private theorem checkedNode2550 :
    Dead 1 [1,4,4,15,1,15,13,10,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,10,16] []
    (by decide +kernel) rfl

private theorem checkedNode2551 :
    Dead 2 [2,8,9,10,4,11,8,2,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,2,14] [[1,4,4,15,1,15,13,10,16]]
    (by decide +kernel) (dead_all_cons checkedNode2550 rfl)

private theorem checkedNode2552 :
    Dead 2 [2,8,14,9,14,10,18,2,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,2,4] []
    (by decide +kernel) rfl

private theorem checkedNode2553 :
    Dead 3 [4,17,9,0,10,2,17,5,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,5,9] [[2,8,9,10,4,11,8,2,9],[2,8,9,10,4,11,8,2,14],[2,8,14,9,14,10,18,2,4]]
    (by decide +kernel) (dead_all_cons checkedNode2549 (dead_all_cons checkedNode2551 (dead_all_cons checkedNode2552 rfl)))

private theorem checkedNode2554 :
    Dead 1 [1,4,4,15,1,15,13,10,18] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,10,18] []
    (by decide +kernel) rfl

private theorem checkedNode2555 :
    Dead 2 [2,8,9,10,4,11,8,2,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,2,17] [[1,4,4,15,1,15,13,10,18]]
    (by decide +kernel) (dead_all_cons checkedNode2554 rfl)

private theorem checkedNode2556 :
    Dead 2 [2,8,14,9,14,10,18,2,7] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,2,7] []
    (by decide +kernel) rfl

private theorem checkedNode2557 :
    Dead 3 [4,17,9,0,10,2,17,5,14] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,5,14] [[2,8,9,10,4,11,8,2,17],[2,8,14,9,14,10,18,2,7]]
    (by decide +kernel) (dead_all_cons checkedNode2555 (dead_all_cons checkedNode2556 rfl))

private theorem checkedNode2558 :
    Dead 4 [9,14,9,2,0,6,14,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,12,9] [[4,17,4,1,0,3,7,6,4],[4,17,9,0,10,2,17,5,9],[4,17,9,0,10,2,17,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode2547 (dead_all_cons checkedNode2553 (dead_all_cons checkedNode2557 rfl)))

private theorem checkedNode2559 :
    Dead 1 [1,4,6,0,0,1,18,3,3] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,3,3] []
    (by decide +kernel) rfl

private theorem checkedNode2560 :
    Dead 2 [2,8,12,0,0,3,16,7,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,7,7] [[1,4,6,0,0,1,18,3,3]]
    (by decide +kernel) (dead_all_cons checkedNode2559 rfl)

private theorem checkedNode2561 :
    Dead 3 [4,17,4,1,0,7,12,15,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,15,14] [[2,8,12,0,0,3,16,7,7]]
    (by decide +kernel) (dead_all_cons checkedNode2560 rfl)

private theorem checkedNode2562 :
    Dead 1 [1,4,4,15,1,16,14,18,5] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,18,5] []
    (by decide +kernel) rfl

private theorem checkedNode2563 :
    Dead 2 [2,8,9,10,4,13,10,17,11] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,17,11] [[1,4,4,15,1,16,14,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode2562 rfl)

private theorem checkedNode2564 :
    Dead 1 [1,4,7,4,17,6,0,9,0] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,0,9,0] []
    (by decide +kernel) rfl

private theorem checkedNode2565 :
    Dead 2 [2,8,14,9,14,13,0,18,1] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,18,1] [[1,4,7,4,17,6,0,9,0]]
    (by decide +kernel) (dead_all_cons checkedNode2564 rfl)

private theorem checkedNode2566 :
    Dead 3 [4,17,9,0,10,7,2,16,4] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,16,4] [[2,8,9,10,4,13,10,17,11],[2,8,14,9,14,13,0,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode2563 (dead_all_cons checkedNode2565 rfl))

private theorem checkedNode2567 :
    Dead 1 [1,4,4,15,1,16,14,18,6] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,18,6] []
    (by decide +kernel) rfl

private theorem checkedNode2568 :
    Dead 2 [2,8,9,10,4,13,10,17,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,17,14] [[1,4,4,15,1,16,14,18,6]]
    (by decide +kernel) (dead_all_cons checkedNode2567 rfl)

private theorem checkedNode2569 :
    Dead 1 [1,4,7,4,17,6,0,9,2] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,0,9,2] []
    (by decide +kernel) rfl

private theorem checkedNode2570 :
    Dead 2 [2,8,14,9,14,13,0,18,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,18,4] [[1,4,7,4,17,6,0,9,2]]
    (by decide +kernel) (dead_all_cons checkedNode2569 rfl)

private theorem checkedNode2571 :
    Dead 1 [1,4,7,4,17,6,0,9,4] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,0,9,4] []
    (by decide +kernel) rfl

private theorem checkedNode2572 :
    Dead 2 [2,8,14,9,14,13,0,18,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,18,9] [[1,4,7,4,17,6,0,9,4]]
    (by decide +kernel) (dead_all_cons checkedNode2571 rfl)

private theorem checkedNode2573 :
    Dead 3 [4,17,9,0,10,7,2,16,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,16,9] [[2,8,9,10,4,13,10,17,14],[2,8,14,9,14,13,0,18,4],[2,8,14,9,14,13,0,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode2568 (dead_all_cons checkedNode2570 (dead_all_cons checkedNode2572 rfl)))

private theorem checkedNode2574 :
    Dead 4 [9,14,9,2,0,15,5,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,12,9] [[4,17,4,1,0,7,12,15,14],[4,17,9,0,10,7,2,16,4],[4,17,9,0,10,7,2,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode2561 (dead_all_cons checkedNode2566 (dead_all_cons checkedNode2573 rfl)))

private theorem checkedNode2575 :
    Dead 2 [2,8,12,0,0,3,18,12,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,12,4] []
    (by decide +kernel) rfl

private theorem checkedNode2576 :
    Dead 2 [2,8,12,0,0,3,18,12,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,12,9] []
    (by decide +kernel) rfl

private theorem checkedNode2577 :
    Dead 3 [4,17,4,1,0,7,17,5,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,5,9] [[2,8,12,0,0,3,18,12,4],[2,8,12,0,0,3,18,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode2575 (dead_all_cons checkedNode2576 rfl))

private theorem checkedNode2578 :
    Dead 2 [2,8,12,0,0,3,18,12,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,12,6] []
    (by decide +kernel) rfl

private theorem checkedNode2579 :
    Dead 3 [4,17,4,1,0,7,17,5,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,5,14] [[2,8,12,0,0,3,18,12,6]]
    (by decide +kernel) (dead_all_cons checkedNode2578 rfl)

private theorem checkedNode2580 :
    Dead 1 [1,4,4,15,1,16,16,0,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,0,16] []
    (by decide +kernel) rfl

private theorem checkedNode2581 :
    Dead 2 [2,8,9,10,4,13,13,2,12] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,2,12] [[1,4,4,15,1,16,16,0,16]]
    (by decide +kernel) (dead_all_cons checkedNode2580 rfl)

private theorem checkedNode2582 :
    Dead 1 [1,4,7,4,17,6,1,11,10] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,11,10] []
    (by decide +kernel) rfl

private theorem checkedNode2583 :
    Dead 2 [2,8,14,9,14,13,3,3,2] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,3,2] [[1,4,7,4,17,6,1,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2582 rfl)

private theorem checkedNode2584 :
    Dead 3 [4,17,9,0,10,7,7,6,4] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,6,4] [[2,8,9,10,4,13,13,2,12],[2,8,14,9,14,13,3,3,2]]
    (by decide +kernel) (dead_all_cons checkedNode2581 (dead_all_cons checkedNode2583 rfl))

private theorem checkedNode2585 :
    Dead 4 [9,14,9,2,0,15,14,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,12,9] [[4,17,4,1,0,7,17,5,9],[4,17,4,1,0,7,17,5,14],[4,17,9,0,10,7,7,6,4]]
    (by decide +kernel) (dead_all_cons checkedNode2577 (dead_all_cons checkedNode2579 (dead_all_cons checkedNode2584 rfl)))

private theorem checkedNode2586 :
    Dead 5 [10,4,4,12,2,6,11,8,2] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,8,2] [[5,2,2,6,1,3,5,14,0],[9,14,9,2,0,6,5,12,9],[9,14,9,2,0,6,14,12,9],[9,14,9,2,0,15,5,12,9],[9,14,9,2,0,15,14,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode2529 (dead_all_cons checkedNode2544 (dead_all_cons checkedNode2558 (dead_all_cons checkedNode2574 (dead_all_cons checkedNode2585 rfl)))))

private theorem checkedNode2587 :
    Dead 2 [1,5,10,6,0,0,16,7,15] = true :=
  dead_succ_of_cover 1 [1,5,10,6,0,0,16,7,15] []
    (by decide +kernel) rfl

private theorem checkedNode2588 :
    Dead 3 [2,11,0,13,0,1,12,16,10] = true :=
  dead_succ_of_cover 2 [2,11,0,13,0,1,12,16,10] [[1,5,10,6,0,0,16,7,15]]
    (by decide +kernel) (dead_all_cons checkedNode2587 rfl)

private theorem checkedNode2589 :
    Dead 4 [5,2,2,6,1,3,5,14,1] = true :=
  dead_succ_of_cover 3 [5,2,2,6,1,3,5,14,1] [[2,11,0,13,0,1,12,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode2588 rfl)

private theorem checkedNode2590 :
    Dead 1 [1,4,6,0,0,0,15,12,1] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,12,1] []
    (by decide +kernel) rfl

private theorem checkedNode2591 :
    Dead 2 [2,8,12,0,0,1,11,5,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,5,4] [[1,4,6,0,0,0,15,12,1]]
    (by decide +kernel) (dead_all_cons checkedNode2590 rfl)

private theorem checkedNode2592 :
    Dead 3 [4,17,4,1,0,3,2,11,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,11,9] [[2,8,12,0,0,1,11,5,4]]
    (by decide +kernel) (dead_all_cons checkedNode2591 rfl)

private theorem checkedNode2593 :
    Dead 4 [9,14,9,2,0,6,5,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,3,0] [[4,17,4,1,0,3,2,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode2592 rfl)

private theorem checkedNode2594 :
    Dead 1 [1,4,4,15,1,15,12,8,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,12,8,7] []
    (by decide +kernel) rfl

private theorem checkedNode2595 :
    Dead 2 [2,8,9,10,4,11,5,17,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,17,14] [[1,4,4,15,1,15,12,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode2594 rfl)

private theorem checkedNode2596 :
    Dead 1 [1,4,7,4,17,4,17,18,1] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,18,1] []
    (by decide +kernel) rfl

private theorem checkedNode2597 :
    Dead 2 [2,8,14,9,14,10,15,17,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,17,4] [[1,4,7,4,17,4,17,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode2596 rfl)

private theorem checkedNode2598 :
    Dead 1 [1,4,7,4,17,4,17,18,4] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,18,4] []
    (by decide +kernel) rfl

private theorem checkedNode2599 :
    Dead 1 [1,4,7,4,17,4,17,18,9] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,18,9] []
    (by decide +kernel) rfl

private theorem checkedNode2600 :
    Dead 2 [2,8,14,9,14,10,15,17,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,17,9] [[1,4,7,4,17,4,17,18,4],[1,4,7,4,17,4,17,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode2598 (dead_all_cons checkedNode2599 rfl))

private theorem checkedNode2601 :
    Dead 3 [4,17,9,0,10,2,12,15,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,15,9] [[2,8,9,10,4,11,5,17,14],[2,8,14,9,14,10,15,17,4],[2,8,14,9,14,10,15,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode2595 (dead_all_cons checkedNode2597 (dead_all_cons checkedNode2600 rfl)))

private theorem checkedNode2602 :
    Dead 4 [9,14,9,2,0,6,5,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,12,0] [[4,17,9,0,10,2,12,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode2601 rfl)

private theorem checkedNode2603 :
    Dead 1 [1,4,6,0,0,0,16,14,11] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,14,11] []
    (by decide +kernel) rfl

private theorem checkedNode2604 :
    Dead 2 [2,8,12,0,0,1,13,10,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,10,4] [[1,4,6,0,0,0,16,14,11]]
    (by decide +kernel) (dead_all_cons checkedNode2603 rfl)

private theorem checkedNode2605 :
    Dead 3 [4,17,4,1,0,3,7,1,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,1,10] [[2,8,12,0,0,1,13,10,4]]
    (by decide +kernel) (dead_all_cons checkedNode2604 rfl)

private theorem checkedNode2606 :
    Dead 1 [1,4,4,15,1,15,13,9,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,9,14] []
    (by decide +kernel) rfl

private theorem checkedNode2607 :
    Dead 2 [2,8,9,10,4,11,8,0,10] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,0,10] [[1,4,4,15,1,15,13,9,14]]
    (by decide +kernel) (dead_all_cons checkedNode2606 rfl)

private theorem checkedNode2608 :
    Dead 2 [2,8,14,9,14,10,18,0,0] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,0,0] []
    (by decide +kernel) rfl

private theorem checkedNode2609 :
    Dead 3 [4,17,9,0,10,2,17,1,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,1,0] [[2,8,9,10,4,11,8,0,10],[2,8,14,9,14,10,18,0,0]]
    (by decide +kernel) (dead_all_cons checkedNode2607 (dead_all_cons checkedNode2608 rfl))

private theorem checkedNode2610 :
    Dead 4 [9,14,9,2,0,6,14,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,3,0] [[4,17,4,1,0,3,7,1,10],[4,17,9,0,10,2,17,1,0]]
    (by decide +kernel) (dead_all_cons checkedNode2605 (dead_all_cons checkedNode2609 rfl))

private theorem checkedNode2611 :
    Dead 1 [1,4,6,0,0,0,16,15,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,15,14] []
    (by decide +kernel) rfl

private theorem checkedNode2612 :
    Dead 2 [2,8,12,0,0,1,13,12,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,12,9] [[1,4,6,0,0,0,16,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode2611 rfl)

private theorem checkedNode2613 :
    Dead 3 [4,17,4,1,0,3,7,6,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,6,0] [[2,8,12,0,0,1,13,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode2612 rfl)

private theorem checkedNode2614 :
    Dead 1 [1,4,4,15,1,15,13,10,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,10,17] []
    (by decide +kernel) rfl

private theorem checkedNode2615 :
    Dead 2 [2,8,9,10,4,11,8,2,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,2,15] [[1,4,4,15,1,15,13,10,17]]
    (by decide +kernel) (dead_all_cons checkedNode2614 rfl)

private theorem checkedNode2616 :
    Dead 2 [2,8,14,9,14,10,18,2,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,2,5] []
    (by decide +kernel) rfl

private theorem checkedNode2617 :
    Dead 3 [4,17,9,0,10,2,17,5,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,5,10] [[2,8,9,10,4,11,8,2,15],[2,8,14,9,14,10,18,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode2615 (dead_all_cons checkedNode2616 rfl))

private theorem checkedNode2618 :
    Dead 4 [9,14,9,2,0,6,14,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,12,0] [[4,17,4,1,0,3,7,6,0],[4,17,9,0,10,2,17,5,10]]
    (by decide +kernel) (dead_all_cons checkedNode2613 (dead_all_cons checkedNode2617 rfl))

private theorem checkedNode2619 :
    Dead 1 [1,4,4,15,1,16,14,17,1] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,17,1] []
    (by decide +kernel) rfl

private theorem checkedNode2620 :
    Dead 2 [2,8,9,10,4,13,10,15,4] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,15,4] [[1,4,4,15,1,16,14,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode2619 rfl)

private theorem checkedNode2621 :
    Dead 1 [1,4,4,15,1,16,14,17,4] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,17,4] []
    (by decide +kernel) rfl

private theorem checkedNode2622 :
    Dead 1 [1,4,4,15,1,16,14,17,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,17,9] []
    (by decide +kernel) rfl

private theorem checkedNode2623 :
    Dead 2 [2,8,9,10,4,13,10,15,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,15,9] [[1,4,4,15,1,16,14,17,4],[1,4,4,15,1,16,14,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode2621 (dead_all_cons checkedNode2622 rfl))

private theorem checkedNode2624 :
    Dead 1 [1,4,7,4,17,6,0,7,17] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,0,7,17] []
    (by decide +kernel) rfl

private theorem checkedNode2625 :
    Dead 2 [2,8,14,9,14,13,0,15,14] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,15,14] [[1,4,7,4,17,6,0,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode2624 rfl)

private theorem checkedNode2626 :
    Dead 3 [4,17,9,0,10,7,2,11,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,11,9] [[2,8,9,10,4,13,10,15,4],[2,8,9,10,4,13,10,15,9],[2,8,14,9,14,13,0,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode2620 (dead_all_cons checkedNode2623 (dead_all_cons checkedNode2625 rfl)))

private theorem checkedNode2627 :
    Dead 4 [9,14,9,2,0,15,5,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,3,0] [[4,17,9,0,10,7,2,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode2626 rfl)

private theorem checkedNode2628 :
    Dead 1 [1,4,6,0,0,1,18,3,2] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,3,2] []
    (by decide +kernel) rfl

private theorem checkedNode2629 :
    Dead 2 [2,8,12,0,0,3,16,7,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,7,4] [[1,4,6,0,0,1,18,3,2]]
    (by decide +kernel) (dead_all_cons checkedNode2628 rfl)

private theorem checkedNode2630 :
    Dead 3 [4,17,4,1,0,7,12,15,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,15,9] [[2,8,12,0,0,3,16,7,4]]
    (by decide +kernel) (dead_all_cons checkedNode2629 rfl)

private theorem checkedNode2631 :
    Dead 4 [9,14,9,2,0,15,5,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,12,0] [[4,17,4,1,0,7,12,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode2630 rfl)

private theorem checkedNode2632 :
    Dead 3 [4,17,4,1,0,7,17,1,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,1,0] []
    (by decide +kernel) rfl

private theorem checkedNode2633 :
    Dead 2 [2,8,9,10,4,13,13,0,5] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,0,5] []
    (by decide +kernel) rfl

private theorem checkedNode2634 :
    Dead 1 [1,4,7,4,17,6,1,10,7] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,10,7] []
    (by decide +kernel) rfl

private theorem checkedNode2635 :
    Dead 2 [2,8,14,9,14,13,3,0,15] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,0,15] [[1,4,7,4,17,6,1,10,7]]
    (by decide +kernel) (dead_all_cons checkedNode2634 rfl)

private theorem checkedNode2636 :
    Dead 3 [4,17,9,0,10,7,7,1,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,1,10] [[2,8,9,10,4,13,13,0,5],[2,8,14,9,14,13,3,0,15]]
    (by decide +kernel) (dead_all_cons checkedNode2633 (dead_all_cons checkedNode2635 rfl))

private theorem checkedNode2637 :
    Dead 4 [9,14,9,2,0,15,14,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,3,0] [[4,17,4,1,0,7,17,1,0],[4,17,9,0,10,7,7,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode2632 (dead_all_cons checkedNode2636 rfl))

private theorem checkedNode2638 :
    Dead 3 [4,17,4,1,0,7,17,5,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,5,10] [[2,8,12,0,0,3,18,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode2575 rfl)

private theorem checkedNode2639 :
    Dead 1 [1,4,4,15,1,16,16,0,15] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,0,15] []
    (by decide +kernel) rfl

private theorem checkedNode2640 :
    Dead 2 [2,8,9,10,4,13,13,2,10] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,2,10] [[1,4,4,15,1,16,16,0,15]]
    (by decide +kernel) (dead_all_cons checkedNode2639 rfl)

private theorem checkedNode2641 :
    Dead 1 [1,4,7,4,17,6,1,11,9] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,11,9] []
    (by decide +kernel) rfl

private theorem checkedNode2642 :
    Dead 2 [2,8,14,9,14,13,3,3,0] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,3,0] [[1,4,7,4,17,6,1,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode2641 rfl)

private theorem checkedNode2643 :
    Dead 3 [4,17,9,0,10,7,7,6,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,6,0] [[2,8,9,10,4,13,13,2,10],[2,8,14,9,14,13,3,3,0]]
    (by decide +kernel) (dead_all_cons checkedNode2640 (dead_all_cons checkedNode2642 rfl))

private theorem checkedNode2644 :
    Dead 4 [9,14,9,2,0,15,14,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,12,0] [[4,17,4,1,0,7,17,5,10],[4,17,9,0,10,7,7,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode2638 (dead_all_cons checkedNode2643 rfl))

private theorem checkedNode2645 :
    Dead 5 [10,4,4,12,2,6,11,8,3] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,8,3] [[5,2,2,6,1,3,5,14,1],[9,14,9,2,0,6,5,3,0],[9,14,9,2,0,6,5,12,0],[9,14,9,2,0,6,5,12,9],[9,14,9,2,0,6,14,3,0],[9,14,9,2,0,6,14,12,0],[9,14,9,2,0,6,14,12,9],[9,14,9,2,0,15,5,3,0],[9,14,9,2,0,15,5,12,0],[9,14,9,2,0,15,5,12,9],[9,14,9,2,0,15,14,3,0],[9,14,9,2,0,15,14,12,0],[9,14,9,2,0,15,14,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode2589 (dead_all_cons checkedNode2593 (dead_all_cons checkedNode2602 (dead_all_cons checkedNode2544 (dead_all_cons checkedNode2610 (dead_all_cons checkedNode2618 (dead_all_cons checkedNode2558 (dead_all_cons checkedNode2627 (dead_all_cons checkedNode2631 (dead_all_cons checkedNode2574 (dead_all_cons checkedNode2637 (dead_all_cons checkedNode2644 (dead_all_cons checkedNode2585 rfl)))))))))))))

private theorem checkedNode2646 :
    Dead 3 [2,11,0,13,0,1,12,16,11] = true :=
  dead_succ_of_cover 2 [2,11,0,13,0,1,12,16,11] [[1,5,10,6,0,0,16,7,15]]
    (by decide +kernel) (dead_all_cons checkedNode2587 rfl)

private theorem checkedNode2647 :
    Dead 4 [5,2,2,6,1,3,5,14,4] = true :=
  dead_succ_of_cover 3 [5,2,2,6,1,3,5,14,4] [[2,11,0,13,0,1,12,16,11]]
    (by decide +kernel) (dead_all_cons checkedNode2646 rfl)

private theorem checkedNode2648 :
    Dead 1 [1,4,6,0,0,0,15,12,2] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,12,2] []
    (by decide +kernel) rfl

private theorem checkedNode2649 :
    Dead 2 [2,8,12,0,0,1,11,5,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,5,6] [[1,4,6,0,0,0,15,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode2648 rfl)

private theorem checkedNode2650 :
    Dead 3 [4,17,4,1,0,3,2,11,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,11,13] [[2,8,12,0,0,1,11,5,6]]
    (by decide +kernel) (dead_all_cons checkedNode2649 rfl)

private theorem checkedNode2651 :
    Dead 1 [1,4,4,15,1,15,12,7,5] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,12,7,5] []
    (by decide +kernel) rfl

private theorem checkedNode2652 :
    Dead 2 [2,8,9,10,4,11,5,15,11] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,15,11] [[1,4,4,15,1,15,12,7,5]]
    (by decide +kernel) (dead_all_cons checkedNode2651 rfl)

private theorem checkedNode2653 :
    Dead 1 [1,4,7,4,17,4,17,17,0] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,17,0] []
    (by decide +kernel) rfl

private theorem checkedNode2654 :
    Dead 2 [2,8,14,9,14,10,15,15,1] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,15,1] [[1,4,7,4,17,4,17,17,0]]
    (by decide +kernel) (dead_all_cons checkedNode2653 rfl)

private theorem checkedNode2655 :
    Dead 3 [4,17,9,0,10,2,12,11,3] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,11,3] [[2,8,9,10,4,11,5,15,11],[2,8,14,9,14,10,15,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode2652 (dead_all_cons checkedNode2654 rfl))

private theorem checkedNode2656 :
    Dead 4 [9,14,9,2,0,6,5,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,3,7] [[4,17,4,1,0,3,2,11,13],[4,17,9,0,10,2,12,11,3]]
    (by decide +kernel) (dead_all_cons checkedNode2650 (dead_all_cons checkedNode2655 rfl))

private theorem checkedNode2657 :
    Dead 1 [1,4,6,0,0,0,15,12,3] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,12,3] []
    (by decide +kernel) rfl

private theorem checkedNode2658 :
    Dead 2 [2,8,12,0,0,1,11,5,8] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,5,8] [[1,4,6,0,0,0,15,12,3]]
    (by decide +kernel) (dead_all_cons checkedNode2657 rfl)

private theorem checkedNode2659 :
    Dead 3 [4,17,4,1,0,3,2,11,17] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,11,17] [[2,8,12,0,0,1,11,5,8]]
    (by decide +kernel) (dead_all_cons checkedNode2658 rfl)

private theorem checkedNode2660 :
    Dead 1 [1,4,4,15,1,15,12,7,6] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,12,7,6] []
    (by decide +kernel) rfl

private theorem checkedNode2661 :
    Dead 2 [2,8,9,10,4,11,5,15,13] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,15,13] [[1,4,4,15,1,15,12,7,6]]
    (by decide +kernel) (dead_all_cons checkedNode2660 rfl)

private theorem checkedNode2662 :
    Dead 1 [1,4,7,4,17,4,17,17,1] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,17,1] []
    (by decide +kernel) rfl

private theorem checkedNode2663 :
    Dead 2 [2,8,14,9,14,10,15,15,3] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,15,3] [[1,4,7,4,17,4,17,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode2662 rfl)

private theorem checkedNode2664 :
    Dead 3 [4,17,9,0,10,2,12,11,7] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,11,7] [[2,8,9,10,4,11,5,15,13],[2,8,14,9,14,10,15,15,3]]
    (by decide +kernel) (dead_all_cons checkedNode2661 (dead_all_cons checkedNode2663 rfl))

private theorem checkedNode2665 :
    Dead 4 [9,14,9,2,0,6,5,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,3,16] [[4,17,4,1,0,3,2,11,17],[4,17,9,0,10,2,12,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode2659 (dead_all_cons checkedNode2664 rfl))

private theorem checkedNode2666 :
    Dead 2 [2,8,12,0,0,1,11,7,11] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,7,11] [[1,4,6,0,0,0,15,13,5]]
    (by decide +kernel) (dead_all_cons checkedNode2530 rfl)

private theorem checkedNode2667 :
    Dead 3 [4,17,4,1,0,3,2,16,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,16,3] [[2,8,12,0,0,1,11,7,11]]
    (by decide +kernel) (dead_all_cons checkedNode2666 rfl)

private theorem checkedNode2668 :
    Dead 3 [4,17,9,0,10,2,12,15,13] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,15,13] [[2,8,9,10,4,11,5,17,16],[2,8,14,9,14,10,15,17,6]]
    (by decide +kernel) (dead_all_cons checkedNode2540 (dead_all_cons checkedNode2542 rfl))

private theorem checkedNode2669 :
    Dead 4 [9,14,9,2,0,6,5,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,12,7] [[4,17,4,1,0,3,2,16,3],[4,17,9,0,10,2,12,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode2667 (dead_all_cons checkedNode2668 rfl))

private theorem checkedNode2670 :
    Dead 2 [2,8,12,0,0,1,11,7,13] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,7,13] [[1,4,6,0,0,0,15,13,6]]
    (by decide +kernel) (dead_all_cons checkedNode2536 rfl)

private theorem checkedNode2671 :
    Dead 3 [4,17,4,1,0,3,2,16,7] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,16,7] [[2,8,12,0,0,1,11,7,13]]
    (by decide +kernel) (dead_all_cons checkedNode2670 rfl)

private theorem checkedNode2672 :
    Dead 1 [1,4,4,15,1,15,12,8,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,12,8,9] []
    (by decide +kernel) rfl

private theorem checkedNode2673 :
    Dead 2 [2,8,9,10,4,11,5,17,18] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,17,18] [[1,4,4,15,1,15,12,8,9]]
    (by decide +kernel) (dead_all_cons checkedNode2672 rfl)

private theorem checkedNode2674 :
    Dead 1 [1,4,7,4,17,4,17,18,3] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,18,3] []
    (by decide +kernel) rfl

private theorem checkedNode2675 :
    Dead 2 [2,8,14,9,14,10,15,17,8] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,17,8] [[1,4,7,4,17,4,17,18,3]]
    (by decide +kernel) (dead_all_cons checkedNode2674 rfl)

private theorem checkedNode2676 :
    Dead 3 [4,17,9,0,10,2,12,15,17] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,15,17] [[2,8,9,10,4,11,5,17,18],[2,8,14,9,14,10,15,17,8]]
    (by decide +kernel) (dead_all_cons checkedNode2673 (dead_all_cons checkedNode2675 rfl))

private theorem checkedNode2677 :
    Dead 4 [9,14,9,2,0,6,5,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,12,16] [[4,17,4,1,0,3,2,16,7],[4,17,9,0,10,2,12,15,17]]
    (by decide +kernel) (dead_all_cons checkedNode2671 (dead_all_cons checkedNode2676 rfl))

private theorem checkedNode2678 :
    Dead 1 [1,4,6,0,0,0,16,14,12] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,14,12] []
    (by decide +kernel) rfl

private theorem checkedNode2679 :
    Dead 2 [2,8,12,0,0,1,13,10,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,10,6] [[1,4,6,0,0,0,16,14,12]]
    (by decide +kernel) (dead_all_cons checkedNode2678 rfl)

private theorem checkedNode2680 :
    Dead 3 [4,17,4,1,0,3,7,1,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,1,13] [[2,8,12,0,0,1,13,10,6]]
    (by decide +kernel) (dead_all_cons checkedNode2679 rfl)

private theorem checkedNode2681 :
    Dead 1 [1,4,4,15,1,15,13,9,15] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,9,15] []
    (by decide +kernel) rfl

private theorem checkedNode2682 :
    Dead 2 [2,8,9,10,4,11,8,0,11] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,0,11] [[1,4,4,15,1,15,13,9,15]]
    (by decide +kernel) (dead_all_cons checkedNode2681 rfl)

private theorem checkedNode2683 :
    Dead 2 [2,8,14,9,14,10,18,0,1] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,0,1] []
    (by decide +kernel) rfl

private theorem checkedNode2684 :
    Dead 3 [4,17,9,0,10,2,17,1,3] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,1,3] [[2,8,9,10,4,11,8,0,11],[2,8,14,9,14,10,18,0,1]]
    (by decide +kernel) (dead_all_cons checkedNode2682 (dead_all_cons checkedNode2683 rfl))

private theorem checkedNode2685 :
    Dead 4 [9,14,9,2,0,6,14,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,3,7] [[4,17,4,1,0,3,7,1,13],[4,17,9,0,10,2,17,1,3]]
    (by decide +kernel) (dead_all_cons checkedNode2680 (dead_all_cons checkedNode2684 rfl))

private theorem checkedNode2686 :
    Dead 1 [1,4,6,0,0,0,16,14,13] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,14,13] []
    (by decide +kernel) rfl

private theorem checkedNode2687 :
    Dead 2 [2,8,12,0,0,1,13,10,8] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,10,8] [[1,4,6,0,0,0,16,14,13]]
    (by decide +kernel) (dead_all_cons checkedNode2686 rfl)

private theorem checkedNode2688 :
    Dead 3 [4,17,4,1,0,3,7,1,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,1,18] [[2,8,12,0,0,1,13,10,8]]
    (by decide +kernel) (dead_all_cons checkedNode2687 rfl)

private theorem checkedNode2689 :
    Dead 1 [1,4,4,15,1,15,13,9,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,9,16] []
    (by decide +kernel) rfl

private theorem checkedNode2690 :
    Dead 2 [2,8,9,10,4,11,8,0,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,0,14] [[1,4,4,15,1,15,13,9,16]]
    (by decide +kernel) (dead_all_cons checkedNode2689 rfl)

private theorem checkedNode2691 :
    Dead 2 [2,8,14,9,14,10,18,0,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,0,4] []
    (by decide +kernel) rfl

private theorem checkedNode2692 :
    Dead 3 [4,17,9,0,10,2,17,1,8] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,1,8] [[2,8,9,10,4,11,8,0,14],[2,8,14,9,14,10,18,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode2690 (dead_all_cons checkedNode2691 rfl))

private theorem checkedNode2693 :
    Dead 4 [9,14,9,2,0,6,14,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,3,16] [[4,17,4,1,0,3,7,1,18],[4,17,9,0,10,2,17,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode2688 (dead_all_cons checkedNode2692 rfl))

private theorem checkedNode2694 :
    Dead 3 [4,17,4,1,0,3,7,6,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,6,3] [[2,8,12,0,0,1,13,12,11]]
    (by decide +kernel) (dead_all_cons checkedNode2546 rfl)

private theorem checkedNode2695 :
    Dead 2 [2,8,9,10,4,11,8,2,16] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,2,16] [[1,4,4,15,1,15,13,10,17]]
    (by decide +kernel) (dead_all_cons checkedNode2614 rfl)

private theorem checkedNode2696 :
    Dead 2 [2,8,14,9,14,10,18,2,6] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,2,6] []
    (by decide +kernel) rfl

private theorem checkedNode2697 :
    Dead 3 [4,17,9,0,10,2,17,5,13] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,5,13] [[2,8,9,10,4,11,8,2,16],[2,8,14,9,14,10,18,2,6]]
    (by decide +kernel) (dead_all_cons checkedNode2695 (dead_all_cons checkedNode2696 rfl))

private theorem checkedNode2698 :
    Dead 4 [9,14,9,2,0,6,14,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,12,7] [[4,17,4,1,0,3,7,6,3],[4,17,9,0,10,2,17,5,13]]
    (by decide +kernel) (dead_all_cons checkedNode2694 (dead_all_cons checkedNode2697 rfl))

private theorem checkedNode2699 :
    Dead 1 [1,4,6,0,0,0,16,15,16] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,15,16] []
    (by decide +kernel) rfl

private theorem checkedNode2700 :
    Dead 2 [2,8,12,0,0,1,13,12,13] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,12,13] [[1,4,6,0,0,0,16,15,16]]
    (by decide +kernel) (dead_all_cons checkedNode2699 rfl)

private theorem checkedNode2701 :
    Dead 3 [4,17,4,1,0,3,7,6,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,6,8] [[2,8,12,0,0,1,13,12,13]]
    (by decide +kernel) (dead_all_cons checkedNode2700 rfl)

private theorem checkedNode2702 :
    Dead 2 [2,8,14,9,14,10,18,2,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,2,9] []
    (by decide +kernel) rfl

private theorem checkedNode2703 :
    Dead 3 [4,17,9,0,10,2,17,5,18] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,5,18] [[2,8,14,9,14,10,18,2,9]]
    (by decide +kernel) (dead_all_cons checkedNode2702 rfl)

private theorem checkedNode2704 :
    Dead 4 [9,14,9,2,0,6,14,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,12,16] [[4,17,4,1,0,3,7,6,8],[4,17,9,0,10,2,17,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode2701 (dead_all_cons checkedNode2703 rfl))

private theorem checkedNode2705 :
    Dead 1 [1,4,6,0,0,1,18,2,0] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,2,0] []
    (by decide +kernel) rfl

private theorem checkedNode2706 :
    Dead 2 [2,8,12,0,0,3,16,5,1] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,5,1] [[1,4,6,0,0,1,18,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode2705 rfl)

private theorem checkedNode2707 :
    Dead 3 [4,17,4,1,0,7,12,11,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,11,3] [[2,8,12,0,0,3,16,5,1]]
    (by decide +kernel) (dead_all_cons checkedNode2706 rfl)

private theorem checkedNode2708 :
    Dead 1 [1,4,4,15,1,16,14,17,2] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,17,2] []
    (by decide +kernel) rfl

private theorem checkedNode2709 :
    Dead 2 [2,8,9,10,4,13,10,15,6] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,15,6] [[1,4,4,15,1,16,14,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode2708 rfl)

private theorem checkedNode2710 :
    Dead 1 [1,4,7,4,17,6,0,7,18] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,0,7,18] []
    (by decide +kernel) rfl

private theorem checkedNode2711 :
    Dead 2 [2,8,14,9,14,13,0,15,16] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,15,16] [[1,4,7,4,17,6,0,7,18]]
    (by decide +kernel) (dead_all_cons checkedNode2710 rfl)

private theorem checkedNode2712 :
    Dead 3 [4,17,9,0,10,7,2,11,13] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,11,13] [[2,8,9,10,4,13,10,15,6],[2,8,14,9,14,13,0,15,16]]
    (by decide +kernel) (dead_all_cons checkedNode2709 (dead_all_cons checkedNode2711 rfl))

private theorem checkedNode2713 :
    Dead 4 [9,14,9,2,0,15,5,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,3,7] [[4,17,4,1,0,7,12,11,3],[4,17,9,0,10,7,2,11,13]]
    (by decide +kernel) (dead_all_cons checkedNode2707 (dead_all_cons checkedNode2712 rfl))

private theorem checkedNode2714 :
    Dead 1 [1,4,6,0,0,1,18,2,1] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,2,1] []
    (by decide +kernel) rfl

private theorem checkedNode2715 :
    Dead 2 [2,8,12,0,0,3,16,5,3] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,5,3] [[1,4,6,0,0,1,18,2,1]]
    (by decide +kernel) (dead_all_cons checkedNode2714 rfl)

private theorem checkedNode2716 :
    Dead 3 [4,17,4,1,0,7,12,11,7] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,11,7] [[2,8,12,0,0,3,16,5,3]]
    (by decide +kernel) (dead_all_cons checkedNode2715 rfl)

private theorem checkedNode2717 :
    Dead 1 [1,4,4,15,1,16,14,17,3] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,17,3] []
    (by decide +kernel) rfl

private theorem checkedNode2718 :
    Dead 2 [2,8,9,10,4,13,10,15,8] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,15,8] [[1,4,4,15,1,16,14,17,3]]
    (by decide +kernel) (dead_all_cons checkedNode2717 rfl)

private theorem checkedNode2719 :
    Dead 2 [2,8,14,9,14,13,0,15,18] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,15,18] []
    (by decide +kernel) rfl

private theorem checkedNode2720 :
    Dead 3 [4,17,9,0,10,7,2,11,17] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,11,17] [[2,8,9,10,4,13,10,15,8],[2,8,14,9,14,13,0,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode2718 (dead_all_cons checkedNode2719 rfl))

private theorem checkedNode2721 :
    Dead 4 [9,14,9,2,0,15,5,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,3,16] [[4,17,4,1,0,7,12,11,7],[4,17,9,0,10,7,2,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode2716 (dead_all_cons checkedNode2720 rfl))

private theorem checkedNode2722 :
    Dead 2 [2,8,12,0,0,3,16,7,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,7,6] [[1,4,6,0,0,1,18,3,3]]
    (by decide +kernel) (dead_all_cons checkedNode2559 rfl)

private theorem checkedNode2723 :
    Dead 3 [4,17,4,1,0,7,12,15,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,15,13] [[2,8,12,0,0,3,16,7,6]]
    (by decide +kernel) (dead_all_cons checkedNode2722 rfl)

private theorem checkedNode2724 :
    Dead 3 [4,17,9,0,10,7,2,16,3] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,16,3] [[2,8,9,10,4,13,10,17,11],[2,8,14,9,14,13,0,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode2563 (dead_all_cons checkedNode2565 rfl))

private theorem checkedNode2725 :
    Dead 4 [9,14,9,2,0,15,5,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,12,7] [[4,17,4,1,0,7,12,15,13],[4,17,9,0,10,7,2,16,3]]
    (by decide +kernel) (dead_all_cons checkedNode2723 (dead_all_cons checkedNode2724 rfl))

private theorem checkedNode2726 :
    Dead 1 [1,4,6,0,0,1,18,3,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,3,4] []
    (by decide +kernel) rfl

private theorem checkedNode2727 :
    Dead 2 [2,8,12,0,0,3,16,7,8] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,7,8] [[1,4,6,0,0,1,18,3,4]]
    (by decide +kernel) (dead_all_cons checkedNode2726 rfl)

private theorem checkedNode2728 :
    Dead 3 [4,17,4,1,0,7,12,15,17] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,15,17] [[2,8,12,0,0,3,16,7,8]]
    (by decide +kernel) (dead_all_cons checkedNode2727 rfl)

private theorem checkedNode2729 :
    Dead 2 [2,8,9,10,4,13,10,17,13] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,17,13] [[1,4,4,15,1,16,14,18,6]]
    (by decide +kernel) (dead_all_cons checkedNode2567 rfl)

private theorem checkedNode2730 :
    Dead 1 [1,4,7,4,17,6,0,9,1] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,0,9,1] []
    (by decide +kernel) rfl

private theorem checkedNode2731 :
    Dead 2 [2,8,14,9,14,13,0,18,3] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,18,3] [[1,4,7,4,17,6,0,9,1]]
    (by decide +kernel) (dead_all_cons checkedNode2730 rfl)

private theorem checkedNode2732 :
    Dead 3 [4,17,9,0,10,7,2,16,7] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,16,7] [[2,8,9,10,4,13,10,17,13],[2,8,14,9,14,13,0,18,3]]
    (by decide +kernel) (dead_all_cons checkedNode2729 (dead_all_cons checkedNode2731 rfl))

private theorem checkedNode2733 :
    Dead 4 [9,14,9,2,0,15,5,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,12,16] [[4,17,4,1,0,7,12,15,17],[4,17,9,0,10,7,2,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode2728 (dead_all_cons checkedNode2732 rfl))

private theorem checkedNode2734 :
    Dead 2 [2,8,12,0,0,3,18,10,1] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,10,1] []
    (by decide +kernel) rfl

private theorem checkedNode2735 :
    Dead 3 [4,17,4,1,0,7,17,1,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,1,3] [[2,8,12,0,0,3,18,10,1]]
    (by decide +kernel) (dead_all_cons checkedNode2734 rfl)

private theorem checkedNode2736 :
    Dead 2 [2,8,9,10,4,13,13,0,6] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,0,6] []
    (by decide +kernel) rfl

private theorem checkedNode2737 :
    Dead 2 [2,8,14,9,14,13,3,0,16] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,0,16] [[1,4,7,4,17,6,1,10,7]]
    (by decide +kernel) (dead_all_cons checkedNode2634 rfl)

private theorem checkedNode2738 :
    Dead 3 [4,17,9,0,10,7,7,1,13] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,1,13] [[2,8,9,10,4,13,13,0,6],[2,8,14,9,14,13,3,0,16]]
    (by decide +kernel) (dead_all_cons checkedNode2736 (dead_all_cons checkedNode2737 rfl))

private theorem checkedNode2739 :
    Dead 4 [9,14,9,2,0,15,14,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,3,7] [[4,17,4,1,0,7,17,1,3],[4,17,9,0,10,7,7,1,13]]
    (by decide +kernel) (dead_all_cons checkedNode2735 (dead_all_cons checkedNode2738 rfl))

private theorem checkedNode2740 :
    Dead 2 [2,8,12,0,0,3,18,10,3] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,10,3] []
    (by decide +kernel) rfl

private theorem checkedNode2741 :
    Dead 3 [4,17,4,1,0,7,17,1,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,1,8] [[2,8,12,0,0,3,18,10,3]]
    (by decide +kernel) (dead_all_cons checkedNode2740 rfl)

private theorem checkedNode2742 :
    Dead 2 [2,8,9,10,4,13,13,0,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,0,9] []
    (by decide +kernel) rfl

private theorem checkedNode2743 :
    Dead 3 [4,17,9,0,10,7,7,1,18] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,1,18] [[2,8,9,10,4,13,13,0,9]]
    (by decide +kernel) (dead_all_cons checkedNode2742 rfl)

private theorem checkedNode2744 :
    Dead 4 [9,14,9,2,0,15,14,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,3,16] [[4,17,4,1,0,7,17,1,8],[4,17,9,0,10,7,7,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode2741 (dead_all_cons checkedNode2743 rfl))

private theorem checkedNode2745 :
    Dead 3 [4,17,4,1,0,7,17,5,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,5,13] [[2,8,12,0,0,3,18,12,6]]
    (by decide +kernel) (dead_all_cons checkedNode2578 rfl)

private theorem checkedNode2746 :
    Dead 2 [2,8,9,10,4,13,13,2,11] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,2,11] [[1,4,4,15,1,16,16,0,15]]
    (by decide +kernel) (dead_all_cons checkedNode2639 rfl)

private theorem checkedNode2747 :
    Dead 2 [2,8,14,9,14,13,3,3,1] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,3,1] [[1,4,7,4,17,6,1,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2582 rfl)

private theorem checkedNode2748 :
    Dead 3 [4,17,9,0,10,7,7,6,3] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,6,3] [[2,8,9,10,4,13,13,2,11],[2,8,14,9,14,13,3,3,1]]
    (by decide +kernel) (dead_all_cons checkedNode2746 (dead_all_cons checkedNode2747 rfl))

private theorem checkedNode2749 :
    Dead 4 [9,14,9,2,0,15,14,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,12,7] [[4,17,4,1,0,7,17,5,13],[4,17,9,0,10,7,7,6,3]]
    (by decide +kernel) (dead_all_cons checkedNode2745 (dead_all_cons checkedNode2748 rfl))

private theorem checkedNode2750 :
    Dead 2 [2,8,12,0,0,3,18,12,8] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,12,8] []
    (by decide +kernel) rfl

private theorem checkedNode2751 :
    Dead 3 [4,17,4,1,0,7,17,5,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,5,18] [[2,8,12,0,0,3,18,12,8]]
    (by decide +kernel) (dead_all_cons checkedNode2750 rfl)

private theorem checkedNode2752 :
    Dead 1 [1,4,4,15,1,16,16,0,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,0,17] []
    (by decide +kernel) rfl

private theorem checkedNode2753 :
    Dead 2 [2,8,9,10,4,13,13,2,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,2,14] [[1,4,4,15,1,16,16,0,17]]
    (by decide +kernel) (dead_all_cons checkedNode2752 rfl)

private theorem checkedNode2754 :
    Dead 1 [1,4,7,4,17,6,1,11,11] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,11,11] []
    (by decide +kernel) rfl

private theorem checkedNode2755 :
    Dead 2 [2,8,14,9,14,13,3,3,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,3,4] [[1,4,7,4,17,6,1,11,11]]
    (by decide +kernel) (dead_all_cons checkedNode2754 rfl)

private theorem checkedNode2756 :
    Dead 3 [4,17,9,0,10,7,7,6,8] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,6,8] [[2,8,9,10,4,13,13,2,14],[2,8,14,9,14,13,3,3,4]]
    (by decide +kernel) (dead_all_cons checkedNode2753 (dead_all_cons checkedNode2755 rfl))

private theorem checkedNode2757 :
    Dead 4 [9,14,9,2,0,15,14,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,12,16] [[4,17,4,1,0,7,17,5,18],[4,17,9,0,10,7,7,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode2751 (dead_all_cons checkedNode2756 rfl))

private theorem checkedNode2758 :
    Dead 5 [10,4,4,12,2,6,11,8,10] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,8,10] [[5,2,2,6,1,3,5,14,4],[9,14,9,2,0,6,5,3,7],[9,14,9,2,0,6,5,3,16],[9,14,9,2,0,6,5,12,7],[9,14,9,2,0,6,5,12,16],[9,14,9,2,0,6,14,3,7],[9,14,9,2,0,6,14,3,16],[9,14,9,2,0,6,14,12,7],[9,14,9,2,0,6,14,12,16],[9,14,9,2,0,15,5,3,7],[9,14,9,2,0,15,5,3,16],[9,14,9,2,0,15,5,12,7],[9,14,9,2,0,15,5,12,16],[9,14,9,2,0,15,14,3,7],[9,14,9,2,0,15,14,3,16],[9,14,9,2,0,15,14,12,7],[9,14,9,2,0,15,14,12,16]]
    (by decide +kernel) (dead_all_cons checkedNode2647 (dead_all_cons checkedNode2656 (dead_all_cons checkedNode2665 (dead_all_cons checkedNode2669 (dead_all_cons checkedNode2677 (dead_all_cons checkedNode2685 (dead_all_cons checkedNode2693 (dead_all_cons checkedNode2698 (dead_all_cons checkedNode2704 (dead_all_cons checkedNode2713 (dead_all_cons checkedNode2721 (dead_all_cons checkedNode2725 (dead_all_cons checkedNode2733 (dead_all_cons checkedNode2739 (dead_all_cons checkedNode2744 (dead_all_cons checkedNode2749 (dead_all_cons checkedNode2757 rfl)))))))))))))))))

private theorem checkedNode2759 :
    Dead 2 [1,5,10,6,0,0,16,7,16] = true :=
  dead_succ_of_cover 1 [1,5,10,6,0,0,16,7,16] []
    (by decide +kernel) rfl

private theorem checkedNode2760 :
    Dead 3 [2,11,0,13,0,1,12,16,12] = true :=
  dead_succ_of_cover 2 [2,11,0,13,0,1,12,16,12] [[1,5,10,6,0,0,16,7,16]]
    (by decide +kernel) (dead_all_cons checkedNode2759 rfl)

private theorem checkedNode2761 :
    Dead 4 [5,2,2,6,1,3,5,14,5] = true :=
  dead_succ_of_cover 3 [5,2,2,6,1,3,5,14,5] [[2,11,0,13,0,1,12,16,12]]
    (by decide +kernel) (dead_all_cons checkedNode2760 rfl)

private theorem checkedNode2762 :
    Dead 4 [9,14,9,2,0,6,5,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,3,8] [[4,17,4,1,0,3,2,11,13],[4,17,9,0,10,2,12,11,3]]
    (by decide +kernel) (dead_all_cons checkedNode2650 (dead_all_cons checkedNode2655 rfl))

private theorem checkedNode2763 :
    Dead 1 [1,4,6,0,0,0,15,12,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,12,4] []
    (by decide +kernel) rfl

private theorem checkedNode2764 :
    Dead 1 [1,4,6,0,0,0,15,12,9] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,12,9] []
    (by decide +kernel) rfl

private theorem checkedNode2765 :
    Dead 2 [2,8,12,0,0,1,11,5,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,5,9] [[1,4,6,0,0,0,15,12,4],[1,4,6,0,0,0,15,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode2763 (dead_all_cons checkedNode2764 rfl))

private theorem checkedNode2766 :
    Dead 3 [4,17,4,1,0,3,2,11,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,11,18] [[2,8,12,0,0,1,11,5,9]]
    (by decide +kernel) (dead_all_cons checkedNode2765 rfl)

private theorem checkedNode2767 :
    Dead 3 [4,17,9,0,10,2,12,11,8] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,11,8] [[2,8,9,10,4,11,5,15,13],[2,8,14,9,14,10,15,15,3]]
    (by decide +kernel) (dead_all_cons checkedNode2661 (dead_all_cons checkedNode2663 rfl))

private theorem checkedNode2768 :
    Dead 4 [9,14,9,2,0,6,5,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,3,17] [[4,17,4,1,0,3,2,11,18],[4,17,9,0,10,2,12,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode2766 (dead_all_cons checkedNode2767 rfl))

private theorem checkedNode2769 :
    Dead 4 [9,14,9,2,0,6,5,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,12,8] [[4,17,4,1,0,3,2,16,3],[4,17,9,0,10,2,12,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode2667 (dead_all_cons checkedNode2668 rfl))

private theorem checkedNode2770 :
    Dead 3 [4,17,4,1,0,3,2,16,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,16,8] [[2,8,12,0,0,1,11,7,14]]
    (by decide +kernel) (dead_all_cons checkedNode2537 rfl)

private theorem checkedNode2771 :
    Dead 3 [4,17,9,0,10,2,12,15,18] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,15,18] [[2,8,9,10,4,11,5,17,18],[2,8,14,9,14,10,15,17,8]]
    (by decide +kernel) (dead_all_cons checkedNode2673 (dead_all_cons checkedNode2675 rfl))

private theorem checkedNode2772 :
    Dead 4 [9,14,9,2,0,6,5,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,12,17] [[4,17,4,1,0,3,2,16,8],[4,17,9,0,10,2,12,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode2770 (dead_all_cons checkedNode2771 rfl))

private theorem checkedNode2773 :
    Dead 3 [4,17,4,1,0,3,7,1,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,1,14] [[2,8,12,0,0,1,13,10,6]]
    (by decide +kernel) (dead_all_cons checkedNode2679 rfl)

private theorem checkedNode2774 :
    Dead 2 [2,8,9,10,4,11,8,0,12] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,0,12] [[1,4,4,15,1,15,13,9,15]]
    (by decide +kernel) (dead_all_cons checkedNode2681 rfl)

private theorem checkedNode2775 :
    Dead 2 [2,8,14,9,14,10,18,0,2] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,0,2] []
    (by decide +kernel) rfl

private theorem checkedNode2776 :
    Dead 3 [4,17,9,0,10,2,17,1,4] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,1,4] [[2,8,9,10,4,11,8,0,12],[2,8,14,9,14,10,18,0,2]]
    (by decide +kernel) (dead_all_cons checkedNode2774 (dead_all_cons checkedNode2775 rfl))

private theorem checkedNode2777 :
    Dead 4 [9,14,9,2,0,6,14,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,3,8] [[4,17,4,1,0,3,7,1,14],[4,17,9,0,10,2,17,1,4]]
    (by decide +kernel) (dead_all_cons checkedNode2773 (dead_all_cons checkedNode2776 rfl))

private theorem checkedNode2778 :
    Dead 4 [9,14,9,2,0,6,14,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,3,17] [[4,17,4,1,0,3,7,1,18],[4,17,9,0,10,2,17,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode2688 (dead_all_cons checkedNode2692 rfl))

private theorem checkedNode2779 :
    Dead 4 [9,14,9,2,0,6,14,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,12,8] [[4,17,4,1,0,3,7,6,4],[4,17,9,0,10,2,17,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode2547 (dead_all_cons checkedNode2557 rfl))

private theorem checkedNode2780 :
    Dead 4 [9,14,9,2,0,6,14,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,12,17] [[4,17,4,1,0,3,7,6,8],[4,17,9,0,10,2,17,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode2701 (dead_all_cons checkedNode2703 rfl))

private theorem checkedNode2781 :
    Dead 4 [9,14,9,2,0,15,5,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,3,8] [[4,17,4,1,0,7,12,11,3],[4,17,9,0,10,7,2,11,13]]
    (by decide +kernel) (dead_all_cons checkedNode2707 (dead_all_cons checkedNode2712 rfl))

private theorem checkedNode2782 :
    Dead 1 [1,4,6,0,0,1,18,2,2] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,2,2] []
    (by decide +kernel) rfl

private theorem checkedNode2783 :
    Dead 2 [2,8,12,0,0,3,16,5,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,5,4] [[1,4,6,0,0,1,18,2,2]]
    (by decide +kernel) (dead_all_cons checkedNode2782 rfl)

private theorem checkedNode2784 :
    Dead 3 [4,17,4,1,0,7,12,11,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,11,8] [[2,8,12,0,0,3,16,5,4]]
    (by decide +kernel) (dead_all_cons checkedNode2783 rfl)

private theorem checkedNode2785 :
    Dead 3 [4,17,9,0,10,7,2,11,18] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,11,18] [[2,8,9,10,4,13,10,15,8],[2,8,14,9,14,13,0,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode2718 (dead_all_cons checkedNode2719 rfl))

private theorem checkedNode2786 :
    Dead 4 [9,14,9,2,0,15,5,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,3,17] [[4,17,4,1,0,7,12,11,8],[4,17,9,0,10,7,2,11,18]]
    (by decide +kernel) (dead_all_cons checkedNode2784 (dead_all_cons checkedNode2785 rfl))

private theorem checkedNode2787 :
    Dead 4 [9,14,9,2,0,15,5,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,12,8] [[4,17,4,1,0,7,12,15,13],[4,17,9,0,10,7,2,16,3]]
    (by decide +kernel) (dead_all_cons checkedNode2723 (dead_all_cons checkedNode2724 rfl))

private theorem checkedNode2788 :
    Dead 2 [2,8,12,0,0,3,16,7,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,7,9] [[1,4,6,0,0,1,18,3,4]]
    (by decide +kernel) (dead_all_cons checkedNode2726 rfl)

private theorem checkedNode2789 :
    Dead 3 [4,17,4,1,0,7,12,15,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,15,18] [[2,8,12,0,0,3,16,7,9]]
    (by decide +kernel) (dead_all_cons checkedNode2788 rfl)

private theorem checkedNode2790 :
    Dead 3 [4,17,9,0,10,7,2,16,8] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,16,8] [[2,8,9,10,4,13,10,17,13],[2,8,14,9,14,13,0,18,3]]
    (by decide +kernel) (dead_all_cons checkedNode2729 (dead_all_cons checkedNode2731 rfl))

private theorem checkedNode2791 :
    Dead 4 [9,14,9,2,0,15,5,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,12,17] [[4,17,4,1,0,7,12,15,18],[4,17,9,0,10,7,2,16,8]]
    (by decide +kernel) (dead_all_cons checkedNode2789 (dead_all_cons checkedNode2790 rfl))

private theorem checkedNode2792 :
    Dead 3 [4,17,4,1,0,7,17,1,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,1,4] [[2,8,12,0,0,3,18,10,1]]
    (by decide +kernel) (dead_all_cons checkedNode2734 rfl)

private theorem checkedNode2793 :
    Dead 2 [2,8,9,10,4,13,13,0,7] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,0,7] []
    (by decide +kernel) rfl

private theorem checkedNode2794 :
    Dead 1 [1,4,7,4,17,6,1,10,8] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,10,8] []
    (by decide +kernel) rfl

private theorem checkedNode2795 :
    Dead 2 [2,8,14,9,14,13,3,0,17] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,0,17] [[1,4,7,4,17,6,1,10,8]]
    (by decide +kernel) (dead_all_cons checkedNode2794 rfl)

private theorem checkedNode2796 :
    Dead 3 [4,17,9,0,10,7,7,1,14] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,1,14] [[2,8,9,10,4,13,13,0,7],[2,8,14,9,14,13,3,0,17]]
    (by decide +kernel) (dead_all_cons checkedNode2793 (dead_all_cons checkedNode2795 rfl))

private theorem checkedNode2797 :
    Dead 4 [9,14,9,2,0,15,14,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,3,8] [[4,17,4,1,0,7,17,1,4],[4,17,9,0,10,7,7,1,14]]
    (by decide +kernel) (dead_all_cons checkedNode2792 (dead_all_cons checkedNode2796 rfl))

private theorem checkedNode2798 :
    Dead 4 [9,14,9,2,0,15,14,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,3,17] [[4,17,4,1,0,7,17,1,8],[4,17,9,0,10,7,7,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode2741 (dead_all_cons checkedNode2743 rfl))

private theorem checkedNode2799 :
    Dead 4 [9,14,9,2,0,15,14,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,12,8] [[4,17,4,1,0,7,17,5,14],[4,17,9,0,10,7,7,6,4]]
    (by decide +kernel) (dead_all_cons checkedNode2579 (dead_all_cons checkedNode2584 rfl))

private theorem checkedNode2800 :
    Dead 4 [9,14,9,2,0,15,14,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,12,17] [[4,17,4,1,0,7,17,5,18],[4,17,9,0,10,7,7,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode2751 (dead_all_cons checkedNode2756 rfl))

private theorem checkedNode2801 :
    Dead 5 [10,4,4,12,2,6,11,8,11] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,8,11] [[5,2,2,6,1,3,5,14,5],[9,14,9,2,0,6,5,3,8],[9,14,9,2,0,6,5,3,17],[9,14,9,2,0,6,5,12,8],[9,14,9,2,0,6,5,12,17],[9,14,9,2,0,6,14,3,8],[9,14,9,2,0,6,14,3,17],[9,14,9,2,0,6,14,12,8],[9,14,9,2,0,6,14,12,17],[9,14,9,2,0,15,5,3,8],[9,14,9,2,0,15,5,3,17],[9,14,9,2,0,15,5,12,8],[9,14,9,2,0,15,5,12,17],[9,14,9,2,0,15,14,3,8],[9,14,9,2,0,15,14,3,17],[9,14,9,2,0,15,14,12,8],[9,14,9,2,0,15,14,12,17]]
    (by decide +kernel) (dead_all_cons checkedNode2761 (dead_all_cons checkedNode2762 (dead_all_cons checkedNode2768 (dead_all_cons checkedNode2769 (dead_all_cons checkedNode2772 (dead_all_cons checkedNode2777 (dead_all_cons checkedNode2778 (dead_all_cons checkedNode2779 (dead_all_cons checkedNode2780 (dead_all_cons checkedNode2781 (dead_all_cons checkedNode2786 (dead_all_cons checkedNode2787 (dead_all_cons checkedNode2791 (dead_all_cons checkedNode2797 (dead_all_cons checkedNode2798 (dead_all_cons checkedNode2799 (dead_all_cons checkedNode2800 rfl)))))))))))))))))

private theorem checkedNode2802 :
    Dead 2 [2,8,12,0,0,1,11,5,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,5,7] [[1,4,6,0,0,0,15,12,3]]
    (by decide +kernel) (dead_all_cons checkedNode2657 rfl)

private theorem checkedNode2803 :
    Dead 3 [4,17,4,1,0,3,2,11,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,11,14] [[2,8,12,0,0,1,11,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode2802 rfl)

private theorem checkedNode2804 :
    Dead 3 [4,17,9,0,10,2,12,11,4] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,11,4] [[2,8,9,10,4,11,5,15,11],[2,8,14,9,14,10,15,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode2652 (dead_all_cons checkedNode2654 rfl))

private theorem checkedNode2805 :
    Dead 1 [1,4,4,15,1,15,12,7,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,12,7,7] []
    (by decide +kernel) rfl

private theorem checkedNode2806 :
    Dead 2 [2,8,9,10,4,11,5,15,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,15,14] [[1,4,4,15,1,15,12,7,7]]
    (by decide +kernel) (dead_all_cons checkedNode2805 rfl)

private theorem checkedNode2807 :
    Dead 2 [2,8,14,9,14,10,15,15,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,15,4] [[1,4,7,4,17,4,17,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode2662 rfl)

private theorem checkedNode2808 :
    Dead 1 [1,4,7,4,17,4,17,17,4] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,17,4] []
    (by decide +kernel) rfl

private theorem checkedNode2809 :
    Dead 1 [1,4,7,4,17,4,17,17,9] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,17,9] []
    (by decide +kernel) rfl

private theorem checkedNode2810 :
    Dead 2 [2,8,14,9,14,10,15,15,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,15,9] [[1,4,7,4,17,4,17,17,4],[1,4,7,4,17,4,17,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode2808 (dead_all_cons checkedNode2809 rfl))

private theorem checkedNode2811 :
    Dead 3 [4,17,9,0,10,2,12,11,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,11,9] [[2,8,9,10,4,11,5,15,14],[2,8,14,9,14,10,15,15,4],[2,8,14,9,14,10,15,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode2806 (dead_all_cons checkedNode2807 (dead_all_cons checkedNode2810 rfl)))

private theorem checkedNode2812 :
    Dead 4 [9,14,9,2,0,6,5,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,3,9] [[4,17,4,1,0,3,2,11,14],[4,17,9,0,10,2,12,11,4],[4,17,9,0,10,2,12,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode2803 (dead_all_cons checkedNode2804 (dead_all_cons checkedNode2811 rfl)))

private theorem checkedNode2813 :
    Dead 4 [9,14,9,2,0,6,5,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,3,18] [[4,17,4,1,0,3,2,11,18],[4,17,9,0,10,2,12,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode2766 (dead_all_cons checkedNode2767 rfl))

private theorem checkedNode2814 :
    Dead 4 [9,14,9,2,0,6,5,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,12,18] [[4,17,4,1,0,3,2,16,8],[4,17,9,0,10,2,12,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode2770 (dead_all_cons checkedNode2771 rfl))

private theorem checkedNode2815 :
    Dead 1 [1,4,6,0,0,0,16,14,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,14,14] []
    (by decide +kernel) rfl

private theorem checkedNode2816 :
    Dead 2 [2,8,12,0,0,1,13,10,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,10,9] [[1,4,6,0,0,0,16,14,14]]
    (by decide +kernel) (dead_all_cons checkedNode2815 rfl)

private theorem checkedNode2817 :
    Dead 3 [4,17,4,1,0,3,7,1,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,1,9] [[2,8,12,0,0,1,13,10,4],[2,8,12,0,0,1,13,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode2604 (dead_all_cons checkedNode2816 rfl))

private theorem checkedNode2818 :
    Dead 4 [9,14,9,2,0,6,14,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,3,9] [[4,17,4,1,0,3,7,1,9],[4,17,4,1,0,3,7,1,14],[4,17,9,0,10,2,17,1,4]]
    (by decide +kernel) (dead_all_cons checkedNode2817 (dead_all_cons checkedNode2773 (dead_all_cons checkedNode2776 rfl)))

private theorem checkedNode2819 :
    Dead 2 [2,8,9,10,4,11,8,0,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,0,9] [[1,4,4,15,1,15,13,9,14]]
    (by decide +kernel) (dead_all_cons checkedNode2606 rfl)

private theorem checkedNode2820 :
    Dead 3 [4,17,9,0,10,2,17,1,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,1,9] [[2,8,9,10,4,11,8,0,9],[2,8,9,10,4,11,8,0,14],[2,8,14,9,14,10,18,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode2819 (dead_all_cons checkedNode2690 (dead_all_cons checkedNode2691 rfl)))

private theorem checkedNode2821 :
    Dead 4 [9,14,9,2,0,6,14,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,3,18] [[4,17,9,0,10,2,17,1,9]]
    (by decide +kernel) (dead_all_cons checkedNode2820 rfl)

private theorem checkedNode2822 :
    Dead 2 [2,8,12,0,0,1,13,12,14] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,12,14] [[1,4,6,0,0,0,16,15,16]]
    (by decide +kernel) (dead_all_cons checkedNode2699 rfl)

private theorem checkedNode2823 :
    Dead 3 [4,17,4,1,0,3,7,6,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,6,9] [[2,8,12,0,0,1,13,12,14]]
    (by decide +kernel) (dead_all_cons checkedNode2822 rfl)

private theorem checkedNode2824 :
    Dead 4 [9,14,9,2,0,6,14,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,12,18] [[4,17,4,1,0,3,7,6,9]]
    (by decide +kernel) (dead_all_cons checkedNode2823 rfl)

private theorem checkedNode2825 :
    Dead 2 [2,8,12,0,0,3,16,5,2] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,5,2] [[1,4,6,0,0,1,18,2,1]]
    (by decide +kernel) (dead_all_cons checkedNode2714 rfl)

private theorem checkedNode2826 :
    Dead 3 [4,17,4,1,0,7,12,11,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,11,4] [[2,8,12,0,0,3,16,5,2]]
    (by decide +kernel) (dead_all_cons checkedNode2825 rfl)

private theorem checkedNode2827 :
    Dead 3 [4,17,4,1,0,7,12,11,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,11,9] [[2,8,12,0,0,3,16,5,4]]
    (by decide +kernel) (dead_all_cons checkedNode2783 rfl)

private theorem checkedNode2828 :
    Dead 3 [4,17,9,0,10,7,2,11,14] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,11,14] [[2,8,9,10,4,13,10,15,6],[2,8,14,9,14,13,0,15,16]]
    (by decide +kernel) (dead_all_cons checkedNode2709 (dead_all_cons checkedNode2711 rfl))

private theorem checkedNode2829 :
    Dead 4 [9,14,9,2,0,15,5,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,3,9] [[4,17,4,1,0,7,12,11,4],[4,17,4,1,0,7,12,11,9],[4,17,9,0,10,7,2,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode2826 (dead_all_cons checkedNode2827 (dead_all_cons checkedNode2828 rfl)))

private theorem checkedNode2830 :
    Dead 4 [9,14,9,2,0,15,5,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,3,18] [[4,17,4,1,0,7,12,11,8],[4,17,9,0,10,7,2,11,18]]
    (by decide +kernel) (dead_all_cons checkedNode2784 (dead_all_cons checkedNode2785 rfl))

private theorem checkedNode2831 :
    Dead 4 [9,14,9,2,0,15,5,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,12,18] [[4,17,4,1,0,7,12,15,18],[4,17,9,0,10,7,2,16,8]]
    (by decide +kernel) (dead_all_cons checkedNode2789 (dead_all_cons checkedNode2790 rfl))

private theorem checkedNode2832 :
    Dead 2 [2,8,9,10,4,13,13,0,4] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,0,4] []
    (by decide +kernel) rfl

private theorem checkedNode2833 :
    Dead 1 [1,4,7,4,17,6,1,10,4] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,10,4] []
    (by decide +kernel) rfl

private theorem checkedNode2834 :
    Dead 1 [1,4,7,4,17,6,1,10,9] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,10,9] []
    (by decide +kernel) rfl

private theorem checkedNode2835 :
    Dead 2 [2,8,14,9,14,13,3,0,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,0,9] [[1,4,7,4,17,6,1,10,4],[1,4,7,4,17,6,1,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode2833 (dead_all_cons checkedNode2834 rfl))

private theorem checkedNode2836 :
    Dead 1 [1,4,7,4,17,6,1,10,6] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,10,6] []
    (by decide +kernel) rfl

private theorem checkedNode2837 :
    Dead 2 [2,8,14,9,14,13,3,0,14] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,0,14] [[1,4,7,4,17,6,1,10,6]]
    (by decide +kernel) (dead_all_cons checkedNode2836 rfl)

private theorem checkedNode2838 :
    Dead 3 [4,17,9,0,10,7,7,1,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,1,9] [[2,8,9,10,4,13,13,0,4],[2,8,14,9,14,13,3,0,9],[2,8,14,9,14,13,3,0,14]]
    (by decide +kernel) (dead_all_cons checkedNode2832 (dead_all_cons checkedNode2835 (dead_all_cons checkedNode2837 rfl)))

private theorem checkedNode2839 :
    Dead 4 [9,14,9,2,0,15,14,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,3,9] [[4,17,4,1,0,7,17,1,4],[4,17,9,0,10,7,7,1,9],[4,17,9,0,10,7,7,1,14]]
    (by decide +kernel) (dead_all_cons checkedNode2792 (dead_all_cons checkedNode2838 (dead_all_cons checkedNode2796 rfl)))

private theorem checkedNode2840 :
    Dead 2 [2,8,12,0,0,3,18,10,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,10,4] []
    (by decide +kernel) rfl

private theorem checkedNode2841 :
    Dead 2 [2,8,12,0,0,3,18,10,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,10,9] []
    (by decide +kernel) rfl

private theorem checkedNode2842 :
    Dead 3 [4,17,4,1,0,7,17,1,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,1,9] [[2,8,12,0,0,3,18,10,4],[2,8,12,0,0,3,18,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode2840 (dead_all_cons checkedNode2841 rfl))

private theorem checkedNode2843 :
    Dead 4 [9,14,9,2,0,15,14,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,3,18] [[4,17,4,1,0,7,17,1,9]]
    (by decide +kernel) (dead_all_cons checkedNode2842 rfl)

private theorem checkedNode2844 :
    Dead 1 [1,4,4,15,1,16,16,0,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,0,9] []
    (by decide +kernel) rfl

private theorem checkedNode2845 :
    Dead 1 [1,4,4,15,1,16,16,0,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,0,14] []
    (by decide +kernel) rfl

private theorem checkedNode2846 :
    Dead 2 [2,8,9,10,4,13,13,2,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,2,9] [[1,4,4,15,1,16,16,0,9],[1,4,4,15,1,16,16,0,14]]
    (by decide +kernel) (dead_all_cons checkedNode2844 (dead_all_cons checkedNode2845 rfl))

private theorem checkedNode2847 :
    Dead 3 [4,17,9,0,10,7,7,6,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,6,9] [[2,8,9,10,4,13,13,2,9],[2,8,9,10,4,13,13,2,14],[2,8,14,9,14,13,3,3,4]]
    (by decide +kernel) (dead_all_cons checkedNode2846 (dead_all_cons checkedNode2753 (dead_all_cons checkedNode2755 rfl)))

private theorem checkedNode2848 :
    Dead 4 [9,14,9,2,0,15,14,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,12,18] [[4,17,9,0,10,7,7,6,9]]
    (by decide +kernel) (dead_all_cons checkedNode2847 rfl)

private theorem checkedNode2849 :
    Dead 5 [10,4,4,12,2,6,11,8,12] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,8,12] [[5,2,2,6,1,3,5,14,5],[9,14,9,2,0,6,5,3,9],[9,14,9,2,0,6,5,3,18],[9,14,9,2,0,6,5,12,18],[9,14,9,2,0,6,14,3,9],[9,14,9,2,0,6,14,3,18],[9,14,9,2,0,6,14,12,18],[9,14,9,2,0,15,5,3,9],[9,14,9,2,0,15,5,3,18],[9,14,9,2,0,15,5,12,18],[9,14,9,2,0,15,14,3,9],[9,14,9,2,0,15,14,3,18],[9,14,9,2,0,15,14,12,18]]
    (by decide +kernel) (dead_all_cons checkedNode2761 (dead_all_cons checkedNode2812 (dead_all_cons checkedNode2813 (dead_all_cons checkedNode2814 (dead_all_cons checkedNode2818 (dead_all_cons checkedNode2821 (dead_all_cons checkedNode2824 (dead_all_cons checkedNode2829 (dead_all_cons checkedNode2830 (dead_all_cons checkedNode2831 (dead_all_cons checkedNode2839 (dead_all_cons checkedNode2843 (dead_all_cons checkedNode2848 rfl)))))))))))))

private theorem checkedNode2850 :
    Dead 2 [1,5,10,6,0,0,16,8,8] = true :=
  dead_succ_of_cover 1 [1,5,10,6,0,0,16,8,8] []
    (by decide +kernel) rfl

private theorem checkedNode2851 :
    Dead 3 [2,11,0,13,0,1,12,17,16] = true :=
  dead_succ_of_cover 2 [2,11,0,13,0,1,12,17,16] [[1,5,10,6,0,0,16,8,8]]
    (by decide +kernel) (dead_all_cons checkedNode2850 rfl)

private theorem checkedNode2852 :
    Dead 4 [5,2,2,6,1,3,5,16,14] = true :=
  dead_succ_of_cover 3 [5,2,2,6,1,3,5,16,14] [[2,11,0,13,0,1,12,17,16]]
    (by decide +kernel) (dead_all_cons checkedNode2851 rfl)

private theorem checkedNode2853 :
    Dead 1 [1,4,6,0,0,0,15,12,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,12,14] []
    (by decide +kernel) rfl

private theorem checkedNode2854 :
    Dead 2 [2,8,12,0,0,1,11,6,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,6,10] [[1,4,6,0,0,0,15,12,14]]
    (by decide +kernel) (dead_all_cons checkedNode2853 rfl)

private theorem checkedNode2855 :
    Dead 3 [4,17,4,1,0,3,2,14,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,14,0] [[2,8,12,0,0,1,11,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode2854 rfl)

private theorem checkedNode2856 :
    Dead 1 [1,4,4,15,1,15,12,7,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,12,7,17] []
    (by decide +kernel) rfl

private theorem checkedNode2857 :
    Dead 2 [2,8,9,10,4,11,5,16,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,16,14] [[1,4,4,15,1,15,12,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode2856 rfl)

private theorem checkedNode2858 :
    Dead 1 [1,4,7,4,17,4,17,17,11] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,17,11] []
    (by decide +kernel) rfl

private theorem checkedNode2859 :
    Dead 2 [2,8,14,9,14,10,15,16,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,16,4] [[1,4,7,4,17,4,17,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode2858 rfl)

private theorem checkedNode2860 :
    Dead 3 [4,17,9,0,10,2,12,13,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,13,10] [[2,8,9,10,4,11,5,16,14],[2,8,14,9,14,10,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode2857 (dead_all_cons checkedNode2859 rfl))

private theorem checkedNode2861 :
    Dead 4 [9,14,9,2,0,6,5,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,8,2] [[4,17,4,1,0,3,2,14,0],[4,17,9,0,10,2,12,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2855 (dead_all_cons checkedNode2860 rfl))

private theorem checkedNode2862 :
    Dead 1 [1,4,6,0,0,0,15,12,15] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,12,15] []
    (by decide +kernel) rfl

private theorem checkedNode2863 :
    Dead 2 [2,8,12,0,0,1,11,6,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,6,12] [[1,4,6,0,0,0,15,12,15]]
    (by decide +kernel) (dead_all_cons checkedNode2862 rfl)

private theorem checkedNode2864 :
    Dead 3 [4,17,4,1,0,3,2,14,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,14,5] [[2,8,12,0,0,1,11,6,12]]
    (by decide +kernel) (dead_all_cons checkedNode2863 rfl)

private theorem checkedNode2865 :
    Dead 1 [1,4,4,15,1,15,12,7,18] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,12,7,18] []
    (by decide +kernel) rfl

private theorem checkedNode2866 :
    Dead 2 [2,8,9,10,4,11,5,16,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,16,17] [[1,4,4,15,1,15,12,7,18]]
    (by decide +kernel) (dead_all_cons checkedNode2865 rfl)

private theorem checkedNode2867 :
    Dead 1 [1,4,7,4,17,4,17,17,13] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,17,13] []
    (by decide +kernel) rfl

private theorem checkedNode2868 :
    Dead 2 [2,8,14,9,14,10,15,16,7] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,16,7] [[1,4,7,4,17,4,17,17,13]]
    (by decide +kernel) (dead_all_cons checkedNode2867 rfl)

private theorem checkedNode2869 :
    Dead 3 [4,17,9,0,10,2,12,13,15] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,13,15] [[2,8,9,10,4,11,5,16,17],[2,8,14,9,14,10,15,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode2866 (dead_all_cons checkedNode2868 rfl))

private theorem checkedNode2870 :
    Dead 4 [9,14,9,2,0,6,5,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,8,11] [[4,17,4,1,0,3,2,14,5],[4,17,9,0,10,2,12,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2864 (dead_all_cons checkedNode2869 rfl))

private theorem checkedNode2871 :
    Dead 1 [1,4,6,0,0,0,15,13,17] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,13,17] []
    (by decide +kernel) rfl

private theorem checkedNode2872 :
    Dead 2 [2,8,12,0,0,1,11,8,15] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,8,15] [[1,4,6,0,0,0,15,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode2871 rfl)

private theorem checkedNode2873 :
    Dead 3 [4,17,4,1,0,3,2,18,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,18,10] [[2,8,12,0,0,1,11,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode2872 rfl)

private theorem checkedNode2874 :
    Dead 1 [1,4,7,4,17,4,17,18,14] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,18,14] []
    (by decide +kernel) rfl

private theorem checkedNode2875 :
    Dead 2 [2,8,14,9,14,10,15,18,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,18,9] [[1,4,7,4,17,4,17,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode2874 rfl)

private theorem checkedNode2876 :
    Dead 3 [4,17,9,0,10,2,12,18,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,18,0] [[2,8,14,9,14,10,15,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode2875 rfl)

private theorem checkedNode2877 :
    Dead 4 [9,14,9,2,0,6,5,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,17,2] [[4,17,4,1,0,3,2,18,10],[4,17,9,0,10,2,12,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode2873 (dead_all_cons checkedNode2876 rfl))

private theorem checkedNode2878 :
    Dead 1 [1,4,6,0,0,0,15,13,18] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,15,13,18] []
    (by decide +kernel) rfl

private theorem checkedNode2879 :
    Dead 2 [2,8,12,0,0,1,11,8,17] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,11,8,17] [[1,4,6,0,0,0,15,13,18]]
    (by decide +kernel) (dead_all_cons checkedNode2878 rfl)

private theorem checkedNode2880 :
    Dead 3 [4,17,4,1,0,3,2,18,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,18,15] [[2,8,12,0,0,1,11,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode2879 rfl)

private theorem checkedNode2881 :
    Dead 1 [1,4,7,4,17,4,17,18,15] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,18,15] []
    (by decide +kernel) rfl

private theorem checkedNode2882 :
    Dead 2 [2,8,14,9,14,10,15,18,12] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,18,12] [[1,4,7,4,17,4,17,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2881 rfl)

private theorem checkedNode2883 :
    Dead 3 [4,17,9,0,10,2,12,18,5] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,18,5] [[2,8,14,9,14,10,15,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode2882 rfl)

private theorem checkedNode2884 :
    Dead 4 [9,14,9,2,0,6,5,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,17,11] [[4,17,4,1,0,3,2,18,15],[4,17,9,0,10,2,12,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode2880 (dead_all_cons checkedNode2883 rfl))

private theorem checkedNode2885 :
    Dead 1 [1,4,6,0,0,0,16,15,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,15,4] []
    (by decide +kernel) rfl

private theorem checkedNode2886 :
    Dead 2 [2,8,12,0,0,1,13,11,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,11,10] [[1,4,6,0,0,0,16,15,4]]
    (by decide +kernel) (dead_all_cons checkedNode2885 rfl)

private theorem checkedNode2887 :
    Dead 3 [4,17,4,1,0,3,7,4,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,4,1] [[2,8,12,0,0,1,13,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2886 rfl)

private theorem checkedNode2888 :
    Dead 1 [1,4,4,15,1,15,13,10,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,10,7] []
    (by decide +kernel) rfl

private theorem checkedNode2889 :
    Dead 2 [2,8,9,10,4,11,8,1,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,1,15] [[1,4,4,15,1,15,13,10,7]]
    (by decide +kernel) (dead_all_cons checkedNode2888 rfl)

private theorem checkedNode2890 :
    Dead 2 [2,8,14,9,14,10,18,1,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,1,5] []
    (by decide +kernel) rfl

private theorem checkedNode2891 :
    Dead 3 [4,17,9,0,10,2,17,3,11] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,3,11] [[2,8,9,10,4,11,8,1,15],[2,8,14,9,14,10,18,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode2889 (dead_all_cons checkedNode2890 rfl))

private theorem checkedNode2892 :
    Dead 4 [9,14,9,2,0,6,14,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,8,2] [[4,17,4,1,0,3,7,4,1],[4,17,9,0,10,2,17,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode2887 (dead_all_cons checkedNode2891 rfl))

private theorem checkedNode2893 :
    Dead 1 [1,4,6,0,0,0,16,15,5] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,15,5] []
    (by decide +kernel) rfl

private theorem checkedNode2894 :
    Dead 2 [2,8,12,0,0,1,13,11,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,11,12] [[1,4,6,0,0,0,16,15,5]]
    (by decide +kernel) (dead_all_cons checkedNode2893 rfl)

private theorem checkedNode2895 :
    Dead 3 [4,17,4,1,0,3,7,4,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,4,5] [[2,8,12,0,0,1,13,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode2894 rfl)

private theorem checkedNode2896 :
    Dead 1 [1,4,4,15,1,15,13,10,8] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,10,8] []
    (by decide +kernel) rfl

private theorem checkedNode2897 :
    Dead 2 [2,8,9,10,4,11,8,1,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,1,17] [[1,4,4,15,1,15,13,10,8]]
    (by decide +kernel) (dead_all_cons checkedNode2896 rfl)

private theorem checkedNode2898 :
    Dead 2 [2,8,14,9,14,10,18,1,7] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,1,7] []
    (by decide +kernel) rfl

private theorem checkedNode2899 :
    Dead 3 [4,17,9,0,10,2,17,3,15] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,3,15] [[2,8,9,10,4,11,8,1,17],[2,8,14,9,14,10,18,1,7]]
    (by decide +kernel) (dead_all_cons checkedNode2897 (dead_all_cons checkedNode2898 rfl))

private theorem checkedNode2900 :
    Dead 4 [9,14,9,2,0,6,14,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,8,11] [[4,17,4,1,0,3,7,4,5],[4,17,9,0,10,2,17,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2895 (dead_all_cons checkedNode2899 rfl))

private theorem checkedNode2901 :
    Dead 1 [1,4,6,0,0,0,16,16,7] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,16,7] []
    (by decide +kernel) rfl

private theorem checkedNode2902 :
    Dead 2 [2,8,12,0,0,1,13,13,15] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,13,15] [[1,4,6,0,0,0,16,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode2901 rfl)

private theorem checkedNode2903 :
    Dead 3 [4,17,4,1,0,3,7,8,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,8,11] [[2,8,12,0,0,1,13,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2902 rfl)

private theorem checkedNode2904 :
    Dead 1 [1,4,4,15,1,15,13,11,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,11,9] []
    (by decide +kernel) rfl

private theorem checkedNode2905 :
    Dead 2 [2,8,9,10,4,11,8,4,0] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,4,0] [[1,4,4,15,1,15,13,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode2904 rfl)

private theorem checkedNode2906 :
    Dead 2 [2,8,14,9,14,10,18,3,10] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,3,10] []
    (by decide +kernel) rfl

private theorem checkedNode2907 :
    Dead 3 [4,17,9,0,10,2,17,8,1] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,8,1] [[2,8,9,10,4,11,8,4,0],[2,8,14,9,14,10,18,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode2905 (dead_all_cons checkedNode2906 rfl))

private theorem checkedNode2908 :
    Dead 4 [9,14,9,2,0,6,14,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,17,2] [[4,17,4,1,0,3,7,8,11],[4,17,9,0,10,2,17,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2903 (dead_all_cons checkedNode2907 rfl))

private theorem checkedNode2909 :
    Dead 1 [1,4,6,0,0,0,16,16,8] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,0,16,16,8] []
    (by decide +kernel) rfl

private theorem checkedNode2910 :
    Dead 2 [2,8,12,0,0,1,13,13,17] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,1,13,13,17] [[1,4,6,0,0,0,16,16,8]]
    (by decide +kernel) (dead_all_cons checkedNode2909 rfl)

private theorem checkedNode2911 :
    Dead 3 [4,17,4,1,0,3,7,8,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,8,15] [[2,8,12,0,0,1,13,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode2910 rfl)

private theorem checkedNode2912 :
    Dead 1 [1,4,4,15,1,15,13,11,10] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,11,10] []
    (by decide +kernel) rfl

private theorem checkedNode2913 :
    Dead 2 [2,8,9,10,4,11,8,4,2] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,4,2] [[1,4,4,15,1,15,13,11,10]]
    (by decide +kernel) (dead_all_cons checkedNode2912 rfl)

private theorem checkedNode2914 :
    Dead 2 [2,8,14,9,14,10,18,3,12] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,3,12] []
    (by decide +kernel) rfl

private theorem checkedNode2915 :
    Dead 3 [4,17,9,0,10,2,17,8,5] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,8,5] [[2,8,9,10,4,11,8,4,2],[2,8,14,9,14,10,18,3,12]]
    (by decide +kernel) (dead_all_cons checkedNode2913 (dead_all_cons checkedNode2914 rfl))

private theorem checkedNode2916 :
    Dead 4 [9,14,9,2,0,6,14,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,17,11] [[4,17,4,1,0,3,7,8,15],[4,17,9,0,10,2,17,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode2911 (dead_all_cons checkedNode2915 rfl))

private theorem checkedNode2917 :
    Dead 1 [1,4,6,0,0,1,18,2,12] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,2,12] []
    (by decide +kernel) rfl

private theorem checkedNode2918 :
    Dead 2 [2,8,12,0,0,3,16,6,5] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,6,5] [[1,4,6,0,0,1,18,2,12]]
    (by decide +kernel) (dead_all_cons checkedNode2917 rfl)

private theorem checkedNode2919 :
    Dead 3 [4,17,4,1,0,7,12,13,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,13,10] [[2,8,12,0,0,3,16,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode2918 rfl)

private theorem checkedNode2920 :
    Dead 1 [1,4,4,15,1,16,14,17,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,17,14] []
    (by decide +kernel) rfl

private theorem checkedNode2921 :
    Dead 2 [2,8,9,10,4,13,10,16,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,16,9] [[1,4,4,15,1,16,14,17,14]]
    (by decide +kernel) (dead_all_cons checkedNode2920 rfl)

private theorem checkedNode2922 :
    Dead 3 [4,17,9,0,10,7,2,14,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,14,0] [[2,8,9,10,4,13,10,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode2921 rfl)

private theorem checkedNode2923 :
    Dead 4 [9,14,9,2,0,15,5,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,8,2] [[4,17,4,1,0,7,12,13,10],[4,17,9,0,10,7,2,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode2919 (dead_all_cons checkedNode2922 rfl))

private theorem checkedNode2924 :
    Dead 1 [1,4,6,0,0,1,18,2,13] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,2,13] []
    (by decide +kernel) rfl

private theorem checkedNode2925 :
    Dead 2 [2,8,12,0,0,3,16,6,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,6,7] [[1,4,6,0,0,1,18,2,13]]
    (by decide +kernel) (dead_all_cons checkedNode2924 rfl)

private theorem checkedNode2926 :
    Dead 3 [4,17,4,1,0,7,12,13,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,13,15] [[2,8,12,0,0,3,16,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode2925 rfl)

private theorem checkedNode2927 :
    Dead 1 [1,4,4,15,1,16,14,17,15] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,17,15] []
    (by decide +kernel) rfl

private theorem checkedNode2928 :
    Dead 2 [2,8,9,10,4,13,10,16,12] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,16,12] [[1,4,4,15,1,16,14,17,15]]
    (by decide +kernel) (dead_all_cons checkedNode2927 rfl)

private theorem checkedNode2929 :
    Dead 1 [1,4,7,4,17,6,0,8,11] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,0,8,11] []
    (by decide +kernel) rfl

private theorem checkedNode2930 :
    Dead 2 [2,8,14,9,14,13,0,17,2] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,17,2] [[1,4,7,4,17,6,0,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2929 rfl)

private theorem checkedNode2931 :
    Dead 3 [4,17,9,0,10,7,2,14,5] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,14,5] [[2,8,9,10,4,13,10,16,12],[2,8,14,9,14,13,0,17,2]]
    (by decide +kernel) (dead_all_cons checkedNode2928 (dead_all_cons checkedNode2930 rfl))

private theorem checkedNode2932 :
    Dead 4 [9,14,9,2,0,15,5,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,8,11] [[4,17,4,1,0,7,12,13,15],[4,17,9,0,10,7,2,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2926 (dead_all_cons checkedNode2931 rfl))

private theorem checkedNode2933 :
    Dead 1 [1,4,6,0,0,1,18,3,15] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,3,15] []
    (by decide +kernel) rfl

private theorem checkedNode2934 :
    Dead 2 [2,8,12,0,0,3,16,8,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,8,10] [[1,4,6,0,0,1,18,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode2933 rfl)

private theorem checkedNode2935 :
    Dead 3 [4,17,4,1,0,7,12,18,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,18,0] [[2,8,12,0,0,3,16,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode2934 rfl)

private theorem checkedNode2936 :
    Dead 1 [1,4,4,15,1,16,14,18,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,18,16] []
    (by decide +kernel) rfl

private theorem checkedNode2937 :
    Dead 2 [2,8,9,10,4,13,10,18,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,18,14] [[1,4,4,15,1,16,14,18,16]]
    (by decide +kernel) (dead_all_cons checkedNode2936 rfl)

private theorem checkedNode2938 :
    Dead 3 [4,17,9,0,10,7,2,18,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,18,10] [[2,8,9,10,4,13,10,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode2937 rfl)

private theorem checkedNode2939 :
    Dead 4 [9,14,9,2,0,15,5,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,17,2] [[4,17,4,1,0,7,12,18,0],[4,17,9,0,10,7,2,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode2935 (dead_all_cons checkedNode2938 rfl))

private theorem checkedNode2940 :
    Dead 1 [1,4,6,0,0,1,18,3,16] = true :=
  dead_succ_of_cover 0 [1,4,6,0,0,1,18,3,16] []
    (by decide +kernel) rfl

private theorem checkedNode2941 :
    Dead 2 [2,8,12,0,0,3,16,8,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,16,8,12] [[1,4,6,0,0,1,18,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode2940 rfl)

private theorem checkedNode2942 :
    Dead 3 [4,17,4,1,0,7,12,18,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,18,5] [[2,8,12,0,0,3,16,8,12]]
    (by decide +kernel) (dead_all_cons checkedNode2941 rfl)

private theorem checkedNode2943 :
    Dead 1 [1,4,4,15,1,16,14,18,18] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,18,18] []
    (by decide +kernel) rfl

private theorem checkedNode2944 :
    Dead 2 [2,8,9,10,4,13,10,18,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,18,17] [[1,4,4,15,1,16,14,18,18]]
    (by decide +kernel) (dead_all_cons checkedNode2943 rfl)

private theorem checkedNode2945 :
    Dead 3 [4,17,9,0,10,7,2,18,15] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,18,15] [[2,8,9,10,4,13,10,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode2944 rfl)

private theorem checkedNode2946 :
    Dead 4 [9,14,9,2,0,15,5,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,17,11] [[4,17,4,1,0,7,12,18,5],[4,17,9,0,10,7,2,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2942 (dead_all_cons checkedNode2945 rfl))

private theorem checkedNode2947 :
    Dead 2 [2,8,12,0,0,3,18,11,5] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,11,5] []
    (by decide +kernel) rfl

private theorem checkedNode2948 :
    Dead 3 [4,17,4,1,0,7,17,3,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,3,11] [[2,8,12,0,0,3,18,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode2947 rfl)

private theorem checkedNode2949 :
    Dead 1 [1,4,4,15,1,16,16,0,5] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,0,5] []
    (by decide +kernel) rfl

private theorem checkedNode2950 :
    Dead 2 [2,8,9,10,4,13,13,1,10] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,1,10] [[1,4,4,15,1,16,16,0,5]]
    (by decide +kernel) (dead_all_cons checkedNode2949 rfl)

private theorem checkedNode2951 :
    Dead 2 [2,8,14,9,14,13,3,2,0] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,2,0] []
    (by decide +kernel) rfl

private theorem checkedNode2952 :
    Dead 3 [4,17,9,0,10,7,7,4,1] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,4,1] [[2,8,9,10,4,13,13,1,10],[2,8,14,9,14,13,3,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode2950 (dead_all_cons checkedNode2951 rfl))

private theorem checkedNode2953 :
    Dead 4 [9,14,9,2,0,15,14,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,8,2] [[4,17,4,1,0,7,17,3,11],[4,17,9,0,10,7,7,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode2948 (dead_all_cons checkedNode2952 rfl))

private theorem checkedNode2954 :
    Dead 2 [2,8,12,0,0,3,18,11,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,11,7] []
    (by decide +kernel) rfl

private theorem checkedNode2955 :
    Dead 3 [4,17,4,1,0,7,17,3,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,3,15] [[2,8,12,0,0,3,18,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode2954 rfl)

private theorem checkedNode2956 :
    Dead 1 [1,4,4,15,1,16,16,0,6] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,0,6] []
    (by decide +kernel) rfl

private theorem checkedNode2957 :
    Dead 2 [2,8,9,10,4,13,13,1,12] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,1,12] [[1,4,4,15,1,16,16,0,6]]
    (by decide +kernel) (dead_all_cons checkedNode2956 rfl)

private theorem checkedNode2958 :
    Dead 1 [1,4,7,4,17,6,1,11,0] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,11,0] []
    (by decide +kernel) rfl

private theorem checkedNode2959 :
    Dead 2 [2,8,14,9,14,13,3,2,2] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,2,2] [[1,4,7,4,17,6,1,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode2958 rfl)

private theorem checkedNode2960 :
    Dead 3 [4,17,9,0,10,7,7,4,5] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,4,5] [[2,8,9,10,4,13,13,1,12],[2,8,14,9,14,13,3,2,2]]
    (by decide +kernel) (dead_all_cons checkedNode2957 (dead_all_cons checkedNode2959 rfl))

private theorem checkedNode2961 :
    Dead 4 [9,14,9,2,0,15,14,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,8,11] [[4,17,4,1,0,7,17,3,15],[4,17,9,0,10,7,7,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode2955 (dead_all_cons checkedNode2960 rfl))

private theorem checkedNode2962 :
    Dead 2 [2,8,12,0,0,3,18,13,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,13,10] []
    (by decide +kernel) rfl

private theorem checkedNode2963 :
    Dead 3 [4,17,4,1,0,7,17,8,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,8,1] [[2,8,12,0,0,3,18,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode2962 rfl)

private theorem checkedNode2964 :
    Dead 1 [1,4,4,15,1,16,16,1,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,1,7] []
    (by decide +kernel) rfl

private theorem checkedNode2965 :
    Dead 2 [2,8,9,10,4,13,13,3,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,3,15] [[1,4,4,15,1,16,16,1,7]]
    (by decide +kernel) (dead_all_cons checkedNode2964 rfl)

private theorem checkedNode2966 :
    Dead 1 [1,4,7,4,17,6,1,12,2] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,12,2] []
    (by decide +kernel) rfl

private theorem checkedNode2967 :
    Dead 2 [2,8,14,9,14,13,3,4,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,4,5] [[1,4,7,4,17,6,1,12,2]]
    (by decide +kernel) (dead_all_cons checkedNode2966 rfl)

private theorem checkedNode2968 :
    Dead 3 [4,17,9,0,10,7,7,8,11] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,8,11] [[2,8,9,10,4,13,13,3,15],[2,8,14,9,14,13,3,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode2965 (dead_all_cons checkedNode2967 rfl))

private theorem checkedNode2969 :
    Dead 4 [9,14,9,2,0,15,14,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,17,2] [[4,17,4,1,0,7,17,8,1],[4,17,9,0,10,7,7,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2963 (dead_all_cons checkedNode2968 rfl))

private theorem checkedNode2970 :
    Dead 2 [2,8,12,0,0,3,18,13,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,0,3,18,13,12] []
    (by decide +kernel) rfl

private theorem checkedNode2971 :
    Dead 3 [4,17,4,1,0,7,17,8,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,8,5] [[2,8,12,0,0,3,18,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode2970 rfl)

private theorem checkedNode2972 :
    Dead 1 [1,4,4,15,1,16,16,1,8] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,1,8] []
    (by decide +kernel) rfl

private theorem checkedNode2973 :
    Dead 2 [2,8,9,10,4,13,13,3,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,3,17] [[1,4,4,15,1,16,16,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode2972 rfl)

private theorem checkedNode2974 :
    Dead 1 [1,4,7,4,17,6,1,12,3] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,12,3] []
    (by decide +kernel) rfl

private theorem checkedNode2975 :
    Dead 2 [2,8,14,9,14,13,3,4,7] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,4,7] [[1,4,7,4,17,6,1,12,3]]
    (by decide +kernel) (dead_all_cons checkedNode2974 rfl)

private theorem checkedNode2976 :
    Dead 3 [4,17,9,0,10,7,7,8,15] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,8,15] [[2,8,9,10,4,13,13,3,17],[2,8,14,9,14,13,3,4,7]]
    (by decide +kernel) (dead_all_cons checkedNode2973 (dead_all_cons checkedNode2975 rfl))

private theorem checkedNode2977 :
    Dead 4 [9,14,9,2,0,15,14,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,17,11] [[4,17,4,1,0,7,17,8,5],[4,17,9,0,10,7,7,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode2971 (dead_all_cons checkedNode2976 rfl))

private theorem checkedNode2978 :
    Dead 5 [10,4,4,12,2,6,11,13,10] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,13,10] [[5,2,2,6,1,3,5,16,14],[9,14,9,2,0,6,5,8,2],[9,14,9,2,0,6,5,8,11],[9,14,9,2,0,6,5,17,2],[9,14,9,2,0,6,5,17,11],[9,14,9,2,0,6,14,8,2],[9,14,9,2,0,6,14,8,11],[9,14,9,2,0,6,14,17,2],[9,14,9,2,0,6,14,17,11],[9,14,9,2,0,15,5,8,2],[9,14,9,2,0,15,5,8,11],[9,14,9,2,0,15,5,17,2],[9,14,9,2,0,15,5,17,11],[9,14,9,2,0,15,14,8,2],[9,14,9,2,0,15,14,8,11],[9,14,9,2,0,15,14,17,2],[9,14,9,2,0,15,14,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode2852 (dead_all_cons checkedNode2861 (dead_all_cons checkedNode2870 (dead_all_cons checkedNode2877 (dead_all_cons checkedNode2884 (dead_all_cons checkedNode2892 (dead_all_cons checkedNode2900 (dead_all_cons checkedNode2908 (dead_all_cons checkedNode2916 (dead_all_cons checkedNode2923 (dead_all_cons checkedNode2932 (dead_all_cons checkedNode2939 (dead_all_cons checkedNode2946 (dead_all_cons checkedNode2953 (dead_all_cons checkedNode2961 (dead_all_cons checkedNode2969 (dead_all_cons checkedNode2977 rfl)))))))))))))))))

private theorem checkedNode2979 :
    Dead 3 [2,11,0,13,0,1,12,17,17] = true :=
  dead_succ_of_cover 2 [2,11,0,13,0,1,12,17,17] [[1,5,10,6,0,0,16,8,8]]
    (by decide +kernel) (dead_all_cons checkedNode2850 rfl)

private theorem checkedNode2980 :
    Dead 4 [5,2,2,6,1,3,5,16,15] = true :=
  dead_succ_of_cover 3 [5,2,2,6,1,3,5,16,15] [[2,11,0,13,0,1,12,17,17]]
    (by decide +kernel) (dead_all_cons checkedNode2979 rfl)

private theorem checkedNode2981 :
    Dead 3 [4,17,4,1,0,3,2,14,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,14,1] [[2,8,12,0,0,1,11,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode2854 rfl)

private theorem checkedNode2982 :
    Dead 2 [2,8,9,10,4,11,5,16,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,5,16,15] [[1,4,4,15,1,15,12,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode2856 rfl)

private theorem checkedNode2983 :
    Dead 1 [1,4,7,4,17,4,17,17,12] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,4,17,17,12] []
    (by decide +kernel) rfl

private theorem checkedNode2984 :
    Dead 2 [2,8,14,9,14,10,15,16,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,16,5] [[1,4,7,4,17,4,17,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode2983 rfl)

private theorem checkedNode2985 :
    Dead 3 [4,17,9,0,10,2,12,13,11] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,13,11] [[2,8,9,10,4,11,5,16,15],[2,8,14,9,14,10,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode2982 (dead_all_cons checkedNode2984 rfl))

private theorem checkedNode2986 :
    Dead 4 [9,14,9,2,0,6,5,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,8,3] [[4,17,4,1,0,3,2,14,1],[4,17,9,0,10,2,12,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode2981 (dead_all_cons checkedNode2985 rfl))

private theorem checkedNode2987 :
    Dead 4 [9,14,9,2,0,6,5,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,8,12] [[4,17,4,1,0,3,2,14,5],[4,17,9,0,10,2,12,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode2864 (dead_all_cons checkedNode2869 rfl))

private theorem checkedNode2988 :
    Dead 3 [4,17,4,1,0,3,2,18,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,2,18,11] [[2,8,12,0,0,1,11,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode2872 rfl)

private theorem checkedNode2989 :
    Dead 2 [2,8,14,9,14,10,15,18,10] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,15,18,10] [[1,4,7,4,17,4,17,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode2874 rfl)

private theorem checkedNode2990 :
    Dead 3 [4,17,9,0,10,2,12,18,1] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,12,18,1] [[2,8,14,9,14,10,15,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode2989 rfl)

private theorem checkedNode2991 :
    Dead 4 [9,14,9,2,0,6,5,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,17,3] [[4,17,4,1,0,3,2,18,11],[4,17,9,0,10,2,12,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode2988 (dead_all_cons checkedNode2990 rfl))

private theorem checkedNode2992 :
    Dead 4 [9,14,9,2,0,6,5,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,5,17,12] [[4,17,4,1,0,3,2,18,15],[4,17,9,0,10,2,12,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode2880 (dead_all_cons checkedNode2883 rfl))

private theorem checkedNode2993 :
    Dead 4 [9,14,9,2,0,6,14,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,8,3] [[4,17,4,1,0,3,7,4,1],[4,17,9,0,10,2,17,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode2887 (dead_all_cons checkedNode2891 rfl))

private theorem checkedNode2994 :
    Dead 3 [4,17,4,1,0,3,7,4,6] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,4,6] [[2,8,12,0,0,1,13,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode2894 rfl)

private theorem checkedNode2995 :
    Dead 2 [2,8,9,10,4,11,8,1,18] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,1,18] [[1,4,4,15,1,15,13,10,8]]
    (by decide +kernel) (dead_all_cons checkedNode2896 rfl)

private theorem checkedNode2996 :
    Dead 2 [2,8,14,9,14,10,18,1,8] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,1,8] []
    (by decide +kernel) rfl

private theorem checkedNode2997 :
    Dead 3 [4,17,9,0,10,2,17,3,16] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,3,16] [[2,8,9,10,4,11,8,1,18],[2,8,14,9,14,10,18,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode2995 (dead_all_cons checkedNode2996 rfl))

private theorem checkedNode2998 :
    Dead 4 [9,14,9,2,0,6,14,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,8,12] [[4,17,4,1,0,3,7,4,6],[4,17,9,0,10,2,17,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode2994 (dead_all_cons checkedNode2997 rfl))

private theorem checkedNode2999 :
    Dead 4 [9,14,9,2,0,6,14,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,17,3] [[4,17,4,1,0,3,7,8,11],[4,17,9,0,10,2,17,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode2903 (dead_all_cons checkedNode2907 rfl))

private theorem checkedNode3000 :
    Dead 3 [4,17,4,1,0,3,7,8,16] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,3,7,8,16] [[2,8,12,0,0,1,13,13,17]]
    (by decide +kernel) (dead_all_cons checkedNode2910 rfl)

private theorem checkedNode3001 :
    Dead 1 [1,4,4,15,1,15,13,11,11] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,15,13,11,11] []
    (by decide +kernel) rfl

private theorem checkedNode3002 :
    Dead 2 [2,8,9,10,4,11,8,4,3] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,11,8,4,3] [[1,4,4,15,1,15,13,11,11]]
    (by decide +kernel) (dead_all_cons checkedNode3001 rfl)

private theorem checkedNode3003 :
    Dead 2 [2,8,14,9,14,10,18,3,13] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,10,18,3,13] []
    (by decide +kernel) rfl

private theorem checkedNode3004 :
    Dead 3 [4,17,9,0,10,2,17,8,6] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,2,17,8,6] [[2,8,9,10,4,11,8,4,3],[2,8,14,9,14,10,18,3,13]]
    (by decide +kernel) (dead_all_cons checkedNode3002 (dead_all_cons checkedNode3003 rfl))

private theorem checkedNode3005 :
    Dead 4 [9,14,9,2,0,6,14,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,6,14,17,12] [[4,17,4,1,0,3,7,8,16],[4,17,9,0,10,2,17,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode3000 (dead_all_cons checkedNode3004 rfl))

private theorem checkedNode3006 :
    Dead 3 [4,17,4,1,0,7,12,13,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,13,11] [[2,8,12,0,0,3,16,6,5]]
    (by decide +kernel) (dead_all_cons checkedNode2918 rfl)

private theorem checkedNode3007 :
    Dead 2 [2,8,9,10,4,13,10,16,10] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,16,10] [[1,4,4,15,1,16,14,17,14]]
    (by decide +kernel) (dead_all_cons checkedNode2920 rfl)

private theorem checkedNode3008 :
    Dead 1 [1,4,7,4,17,6,0,8,10] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,0,8,10] []
    (by decide +kernel) rfl

private theorem checkedNode3009 :
    Dead 2 [2,8,14,9,14,13,0,17,0] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,0,17,0] [[1,4,7,4,17,6,0,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode3008 rfl)

private theorem checkedNode3010 :
    Dead 3 [4,17,9,0,10,7,2,14,1] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,14,1] [[2,8,9,10,4,13,10,16,10],[2,8,14,9,14,13,0,17,0]]
    (by decide +kernel) (dead_all_cons checkedNode3007 (dead_all_cons checkedNode3009 rfl))

private theorem checkedNode3011 :
    Dead 4 [9,14,9,2,0,15,5,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,8,3] [[4,17,4,1,0,7,12,13,11],[4,17,9,0,10,7,2,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode3006 (dead_all_cons checkedNode3010 rfl))

private theorem checkedNode3012 :
    Dead 4 [9,14,9,2,0,15,5,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,8,12] [[4,17,4,1,0,7,12,13,15],[4,17,9,0,10,7,2,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode2926 (dead_all_cons checkedNode2931 rfl))

private theorem checkedNode3013 :
    Dead 3 [4,17,4,1,0,7,12,18,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,12,18,1] [[2,8,12,0,0,3,16,8,10]]
    (by decide +kernel) (dead_all_cons checkedNode2934 rfl)

private theorem checkedNode3014 :
    Dead 1 [1,4,4,15,1,16,14,18,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,14,18,17] []
    (by decide +kernel) rfl

private theorem checkedNode3015 :
    Dead 2 [2,8,9,10,4,13,10,18,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,10,18,15] [[1,4,4,15,1,16,14,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode3014 rfl)

private theorem checkedNode3016 :
    Dead 3 [4,17,9,0,10,7,2,18,11] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,2,18,11] [[2,8,9,10,4,13,10,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode3015 rfl)

private theorem checkedNode3017 :
    Dead 4 [9,14,9,2,0,15,5,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,17,3] [[4,17,4,1,0,7,12,18,1],[4,17,9,0,10,7,2,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode3013 (dead_all_cons checkedNode3016 rfl))

private theorem checkedNode3018 :
    Dead 4 [9,14,9,2,0,15,5,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,5,17,12] [[4,17,4,1,0,7,12,18,5],[4,17,9,0,10,7,2,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode2942 (dead_all_cons checkedNode2945 rfl))

private theorem checkedNode3019 :
    Dead 4 [9,14,9,2,0,15,14,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,8,3] [[4,17,4,1,0,7,17,3,11],[4,17,9,0,10,7,7,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode2948 (dead_all_cons checkedNode2952 rfl))

private theorem checkedNode3020 :
    Dead 3 [4,17,4,1,0,7,17,3,16] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,3,16] [[2,8,12,0,0,3,18,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode2954 rfl)

private theorem checkedNode3021 :
    Dead 2 [2,8,9,10,4,13,13,1,13] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,1,13] [[1,4,4,15,1,16,16,0,6]]
    (by decide +kernel) (dead_all_cons checkedNode2956 rfl)

private theorem checkedNode3022 :
    Dead 1 [1,4,7,4,17,6,1,11,1] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,6,1,11,1] []
    (by decide +kernel) rfl

private theorem checkedNode3023 :
    Dead 2 [2,8,14,9,14,13,3,2,3] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,2,3] [[1,4,7,4,17,6,1,11,1]]
    (by decide +kernel) (dead_all_cons checkedNode3022 rfl)

private theorem checkedNode3024 :
    Dead 3 [4,17,9,0,10,7,7,4,6] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,4,6] [[2,8,9,10,4,13,13,1,13],[2,8,14,9,14,13,3,2,3]]
    (by decide +kernel) (dead_all_cons checkedNode3021 (dead_all_cons checkedNode3023 rfl))

private theorem checkedNode3025 :
    Dead 4 [9,14,9,2,0,15,14,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,8,12] [[4,17,4,1,0,7,17,3,16],[4,17,9,0,10,7,7,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode3020 (dead_all_cons checkedNode3024 rfl))

private theorem checkedNode3026 :
    Dead 4 [9,14,9,2,0,15,14,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,17,3] [[4,17,4,1,0,7,17,8,1],[4,17,9,0,10,7,7,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode2963 (dead_all_cons checkedNode2968 rfl))

private theorem checkedNode3027 :
    Dead 3 [4,17,4,1,0,7,17,8,6] = true :=
  dead_succ_of_cover 2 [4,17,4,1,0,7,17,8,6] [[2,8,12,0,0,3,18,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode2970 rfl)

private theorem checkedNode3028 :
    Dead 1 [1,4,4,15,1,16,16,1,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,16,16,1,9] []
    (by decide +kernel) rfl

private theorem checkedNode3029 :
    Dead 2 [2,8,9,10,4,13,13,3,18] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,13,13,3,18] [[1,4,4,15,1,16,16,1,9]]
    (by decide +kernel) (dead_all_cons checkedNode3028 rfl)

private theorem checkedNode3030 :
    Dead 2 [2,8,14,9,14,13,3,4,8] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,13,3,4,8] [[1,4,7,4,17,6,1,12,3]]
    (by decide +kernel) (dead_all_cons checkedNode2974 rfl)

private theorem checkedNode3031 :
    Dead 3 [4,17,9,0,10,7,7,8,16] = true :=
  dead_succ_of_cover 2 [4,17,9,0,10,7,7,8,16] [[2,8,9,10,4,13,13,3,18],[2,8,14,9,14,13,3,4,8]]
    (by decide +kernel) (dead_all_cons checkedNode3029 (dead_all_cons checkedNode3030 rfl))

private theorem checkedNode3032 :
    Dead 4 [9,14,9,2,0,15,14,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,0,15,14,17,12] [[4,17,4,1,0,7,17,8,6],[4,17,9,0,10,7,7,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode3027 (dead_all_cons checkedNode3031 rfl))

private theorem checkedNode3033 :
    Dead 5 [10,4,4,12,2,6,11,13,11] = true :=
  dead_succ_of_cover 4 [10,4,4,12,2,6,11,13,11] [[5,2,2,6,1,3,5,16,15],[9,14,9,2,0,6,5,8,3],[9,14,9,2,0,6,5,8,12],[9,14,9,2,0,6,5,17,3],[9,14,9,2,0,6,5,17,12],[9,14,9,2,0,6,14,8,3],[9,14,9,2,0,6,14,8,12],[9,14,9,2,0,6,14,17,3],[9,14,9,2,0,6,14,17,12],[9,14,9,2,0,15,5,8,3],[9,14,9,2,0,15,5,8,12],[9,14,9,2,0,15,5,17,3],[9,14,9,2,0,15,5,17,12],[9,14,9,2,0,15,14,8,3],[9,14,9,2,0,15,14,8,12],[9,14,9,2,0,15,14,17,3],[9,14,9,2,0,15,14,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode2980 (dead_all_cons checkedNode2986 (dead_all_cons checkedNode2987 (dead_all_cons checkedNode2991 (dead_all_cons checkedNode2992 (dead_all_cons checkedNode2993 (dead_all_cons checkedNode2998 (dead_all_cons checkedNode2999 (dead_all_cons checkedNode3005 (dead_all_cons checkedNode3011 (dead_all_cons checkedNode3012 (dead_all_cons checkedNode3017 (dead_all_cons checkedNode3018 (dead_all_cons checkedNode3019 (dead_all_cons checkedNode3025 (dead_all_cons checkedNode3026 (dead_all_cons checkedNode3032 rfl)))))))))))))))))

private theorem checkedNode3034 :
    Dead 2 [1,5,10,6,1,4,8,15,12] = true :=
  dead_succ_of_cover 1 [1,5,10,6,1,4,8,15,12] []
    (by decide +kernel) rfl

private theorem checkedNode3035 :
    Dead 3 [2,11,0,13,2,8,17,11,5] = true :=
  dead_succ_of_cover 2 [2,11,0,13,2,8,17,11,5] [[1,5,10,6,1,4,8,15,12]]
    (by decide +kernel) (dead_all_cons checkedNode3034 rfl)

private theorem checkedNode3036 :
    Dead 4 [5,2,2,6,5,17,15,3,11] = true :=
  dead_succ_of_cover 3 [5,2,2,6,5,17,15,3,11] [[2,11,0,13,2,8,17,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode3035 rfl)

private theorem checkedNode3037 :
    Dead 1 [1,4,6,0,1,3,5,11,5] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,11,5] []
    (by decide +kernel) rfl

private theorem checkedNode3038 :
    Dead 2 [2,8,12,0,2,6,11,2,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,2,12] [[1,4,6,0,1,3,5,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode3037 rfl)

private theorem checkedNode3039 :
    Dead 3 [4,17,4,1,4,13,2,6,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,6,4] [[2,8,12,0,2,6,11,2,12]]
    (by decide +kernel) (dead_all_cons checkedNode3038 rfl)

private theorem checkedNode3040 :
    Dead 1 [1,4,4,15,1,13,5,1,6] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,1,6] []
    (by decide +kernel) rfl

private theorem checkedNode3041 :
    Dead 2 [2,8,9,10,4,6,11,2,12] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,2,12] [[1,4,4,15,1,13,5,1,6]]
    (by decide +kernel) (dead_all_cons checkedNode3040 rfl)

private theorem checkedNode3042 :
    Dead 1 [1,4,4,15,4,3,0,11,10] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,11,10] []
    (by decide +kernel) rfl

private theorem checkedNode3043 :
    Dead 1 [1,4,4,15,9,2,10,11,0] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,11,0] []
    (by decide +kernel) rfl

private theorem checkedNode3044 :
    Dead 2 [2,8,9,10,9,6,1,3,2] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,3,2] [[1,4,4,15,4,3,0,11,10],[1,4,4,15,9,2,10,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode3042 (dead_all_cons checkedNode3043 rfl))

private theorem checkedNode3045 :
    Dead 1 [1,4,7,4,17,2,10,11,0] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,11,0] []
    (by decide +kernel) rfl

private theorem checkedNode3046 :
    Dead 2 [2,8,14,9,14,6,1,3,2] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,3,2] [[1,4,7,4,17,2,10,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode3045 rfl)

private theorem checkedNode3047 :
    Dead 3 [4,17,9,0,9,13,2,6,4] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,6,4] [[2,8,9,10,4,6,11,2,12],[2,8,9,10,9,6,1,3,2],[2,8,14,9,14,6,1,3,2]]
    (by decide +kernel) (dead_all_cons checkedNode3041 (dead_all_cons checkedNode3044 (dead_all_cons checkedNode3046 rfl)))

private theorem checkedNode3048 :
    Dead 1 [1,4,4,15,2,18,2,6,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,6,7] []
    (by decide +kernel) rfl

private theorem checkedNode3049 :
    Dead 2 [2,8,9,10,6,16,5,12,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,12,14] [[1,4,4,15,2,18,2,6,7]]
    (by decide +kernel) (dead_all_cons checkedNode3048 rfl)

private theorem checkedNode3050 :
    Dead 1 [1,4,7,4,18,7,7,16,1] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,16,1] []
    (by decide +kernel) rfl

private theorem checkedNode3051 :
    Dead 2 [2,8,14,9,16,15,15,12,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,12,4] [[1,4,7,4,18,7,7,16,1]]
    (by decide +kernel) (dead_all_cons checkedNode3050 rfl)

private theorem checkedNode3052 :
    Dead 1 [1,4,7,4,18,7,7,16,4] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,16,4] []
    (by decide +kernel) rfl

private theorem checkedNode3053 :
    Dead 1 [1,4,7,4,18,7,7,16,9] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,16,9] []
    (by decide +kernel) rfl

private theorem checkedNode3054 :
    Dead 2 [2,8,14,9,16,15,15,12,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,12,9] [[1,4,7,4,18,7,7,16,4],[1,4,7,4,18,7,7,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode3052 (dead_all_cons checkedNode3053 rfl))

private theorem checkedNode3055 :
    Dead 3 [4,17,9,0,14,12,12,5,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,5,9] [[2,8,9,10,6,16,5,12,14],[2,8,14,9,16,15,15,12,4],[2,8,14,9,16,15,15,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode3049 (dead_all_cons checkedNode3051 (dead_all_cons checkedNode3054 rfl)))

private theorem checkedNode3056 :
    Dead 1 [1,4,4,15,2,18,2,6,8] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,6,8] []
    (by decide +kernel) rfl

private theorem checkedNode3057 :
    Dead 2 [2,8,9,10,6,16,5,12,16] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,12,16] [[1,4,4,15,2,18,2,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode3056 rfl)

private theorem checkedNode3058 :
    Dead 1 [1,4,7,4,18,7,7,16,2] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,16,2] []
    (by decide +kernel) rfl

private theorem checkedNode3059 :
    Dead 2 [2,8,14,9,16,15,15,12,6] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,12,6] [[1,4,7,4,18,7,7,16,2]]
    (by decide +kernel) (dead_all_cons checkedNode3058 rfl)

private theorem checkedNode3060 :
    Dead 3 [4,17,9,0,14,12,12,5,14] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,5,14] [[2,8,9,10,6,16,5,12,16],[2,8,14,9,16,15,15,12,6]]
    (by decide +kernel) (dead_all_cons checkedNode3057 (dead_all_cons checkedNode3059 rfl))

private theorem checkedNode3061 :
    Dead 4 [9,14,9,2,9,6,5,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,12,9] [[4,17,4,1,4,13,2,6,4],[4,17,9,0,9,13,2,6,4],[4,17,9,0,14,12,12,5,9],[4,17,9,0,14,12,12,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode3039 (dead_all_cons checkedNode3047 (dead_all_cons checkedNode3055 (dead_all_cons checkedNode3060 rfl))))

private theorem checkedNode3062 :
    Dead 1 [1,4,6,0,1,3,6,13,15] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,13,15] []
    (by decide +kernel) rfl

private theorem checkedNode3063 :
    Dead 2 [2,8,12,0,2,6,13,7,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,7,12] [[1,4,6,0,1,3,6,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode3062 rfl)

private theorem checkedNode3064 :
    Dead 3 [4,17,4,1,4,13,6,16,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,16,4] [[2,8,12,0,2,6,13,7,12]]
    (by decide +kernel) (dead_all_cons checkedNode3063 rfl)

private theorem checkedNode3065 :
    Dead 1 [1,4,6,0,1,3,6,13,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,13,14] []
    (by decide +kernel) rfl

private theorem checkedNode3066 :
    Dead 2 [2,8,12,0,2,6,13,7,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,7,9] [[1,4,6,0,1,3,6,13,14]]
    (by decide +kernel) (dead_all_cons checkedNode3065 rfl)

private theorem checkedNode3067 :
    Dead 1 [1,4,6,0,1,3,6,13,16] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,13,16] []
    (by decide +kernel) rfl

private theorem checkedNode3068 :
    Dead 2 [2,8,12,0,2,6,13,7,14] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,7,14] [[1,4,6,0,1,3,6,13,16]]
    (by decide +kernel) (dead_all_cons checkedNode3067 rfl)

private theorem checkedNode3069 :
    Dead 3 [4,17,4,1,4,13,6,16,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,16,9] [[2,8,12,0,2,6,13,7,9],[2,8,12,0,2,6,13,7,14]]
    (by decide +kernel) (dead_all_cons checkedNode3066 (dead_all_cons checkedNode3068 rfl))

private theorem checkedNode3070 :
    Dead 1 [1,4,4,15,1,13,6,3,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,3,16] []
    (by decide +kernel) rfl

private theorem checkedNode3071 :
    Dead 2 [2,8,9,10,4,6,13,7,12] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,7,12] [[1,4,4,15,1,13,6,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode3070 rfl)

private theorem checkedNode3072 :
    Dead 1 [1,4,4,15,4,3,1,14,0] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,14,0] []
    (by decide +kernel) rfl

private theorem checkedNode3073 :
    Dead 1 [1,4,4,15,9,2,11,13,10] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,13,10] []
    (by decide +kernel) rfl

private theorem checkedNode3074 :
    Dead 2 [2,8,9,10,9,6,3,8,2] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,8,2] [[1,4,4,15,4,3,1,14,0],[1,4,4,15,9,2,11,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode3072 (dead_all_cons checkedNode3073 rfl))

private theorem checkedNode3075 :
    Dead 1 [1,4,7,4,17,2,11,13,10] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,13,10] []
    (by decide +kernel) rfl

private theorem checkedNode3076 :
    Dead 2 [2,8,14,9,14,6,3,8,2] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,8,2] [[1,4,7,4,17,2,11,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode3075 rfl)

private theorem checkedNode3077 :
    Dead 3 [4,17,9,0,9,13,6,16,4] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,16,4] [[2,8,9,10,4,6,13,7,12],[2,8,9,10,9,6,3,8,2],[2,8,14,9,14,6,3,8,2]]
    (by decide +kernel) (dead_all_cons checkedNode3071 (dead_all_cons checkedNode3074 (dead_all_cons checkedNode3076 rfl)))

private theorem checkedNode3078 :
    Dead 1 [1,4,4,15,1,13,6,3,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,3,9] []
    (by decide +kernel) rfl

private theorem checkedNode3079 :
    Dead 1 [1,4,4,15,1,13,6,3,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,3,14] []
    (by decide +kernel) rfl

private theorem checkedNode3080 :
    Dead 2 [2,8,9,10,4,6,13,7,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,7,9] [[1,4,4,15,1,13,6,3,9],[1,4,4,15,1,13,6,3,14]]
    (by decide +kernel) (dead_all_cons checkedNode3078 (dead_all_cons checkedNode3079 rfl))

private theorem checkedNode3081 :
    Dead 1 [1,4,4,15,1,13,6,3,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,3,17] []
    (by decide +kernel) rfl

private theorem checkedNode3082 :
    Dead 2 [2,8,9,10,4,6,13,7,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,7,14] [[1,4,4,15,1,13,6,3,17]]
    (by decide +kernel) (dead_all_cons checkedNode3081 rfl)

private theorem checkedNode3083 :
    Dead 1 [1,4,4,15,4,3,1,14,1] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,14,1] []
    (by decide +kernel) rfl

private theorem checkedNode3084 :
    Dead 1 [1,4,4,15,9,2,11,13,11] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,13,11] []
    (by decide +kernel) rfl

private theorem checkedNode3085 :
    Dead 2 [2,8,9,10,9,6,3,8,4] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,8,4] [[1,4,4,15,4,3,1,14,1],[1,4,4,15,9,2,11,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode3083 (dead_all_cons checkedNode3084 rfl))

private theorem checkedNode3086 :
    Dead 1 [1,4,7,4,17,2,11,13,11] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,13,11] []
    (by decide +kernel) rfl

private theorem checkedNode3087 :
    Dead 2 [2,8,14,9,14,6,3,8,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,8,4] [[1,4,7,4,17,2,11,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode3086 rfl)

private theorem checkedNode3088 :
    Dead 3 [4,17,9,0,9,13,6,16,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,16,9] [[2,8,9,10,4,6,13,7,9],[2,8,9,10,4,6,13,7,14],[2,8,9,10,9,6,3,8,4],[2,8,14,9,14,6,3,8,4]]
    (by decide +kernel) (dead_all_cons checkedNode3080 (dead_all_cons checkedNode3082 (dead_all_cons checkedNode3085 (dead_all_cons checkedNode3087 rfl))))

private theorem checkedNode3089 :
    Dead 1 [1,4,4,15,2,18,3,8,18] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,3,8,18] []
    (by decide +kernel) rfl

private theorem checkedNode3090 :
    Dead 2 [2,8,9,10,6,16,7,17,16] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,17,16] [[1,4,4,15,2,18,3,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode3089 rfl)

private theorem checkedNode3091 :
    Dead 1 [1,4,7,4,18,7,8,18,12] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,18,12] []
    (by decide +kernel) rfl

private theorem checkedNode3092 :
    Dead 2 [2,8,14,9,16,15,17,17,6] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,17,6] [[1,4,7,4,18,7,8,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode3091 rfl)

private theorem checkedNode3093 :
    Dead 3 [4,17,9,0,14,12,16,15,14] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,15,14] [[2,8,9,10,6,16,7,17,16],[2,8,14,9,16,15,17,17,6]]
    (by decide +kernel) (dead_all_cons checkedNode3090 (dead_all_cons checkedNode3092 rfl))

private theorem checkedNode3094 :
    Dead 4 [9,14,9,2,9,6,14,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,12,9] [[4,17,4,1,4,13,6,16,4],[4,17,4,1,4,13,6,16,9],[4,17,9,0,9,13,6,16,4],[4,17,9,0,9,13,6,16,9],[4,17,9,0,14,12,16,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode3064 (dead_all_cons checkedNode3069 (dead_all_cons checkedNode3077 (dead_all_cons checkedNode3088 (dead_all_cons checkedNode3093 rfl)))))

private theorem checkedNode3095 :
    Dead 1 [1,4,6,0,2,5,15,8,5] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,8,5] []
    (by decide +kernel) rfl

private theorem checkedNode3096 :
    Dead 2 [2,8,12,0,4,11,10,17,11] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,17,11] [[1,4,6,0,2,5,15,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode3095 rfl)

private theorem checkedNode3097 :
    Dead 3 [4,17,4,1,9,3,2,16,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,16,4] [[2,8,12,0,4,11,10,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode3096 rfl)

private theorem checkedNode3098 :
    Dead 1 [1,4,6,0,2,5,15,8,7] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,8,7] []
    (by decide +kernel) rfl

private theorem checkedNode3099 :
    Dead 2 [2,8,12,0,4,11,10,17,14] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,17,14] [[1,4,6,0,2,5,15,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode3098 rfl)

private theorem checkedNode3100 :
    Dead 3 [4,17,4,1,9,3,2,16,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,16,9] [[2,8,12,0,4,11,10,17,14]]
    (by decide +kernel) (dead_all_cons checkedNode3099 rfl)

private theorem checkedNode3101 :
    Dead 4 [9,14,9,2,18,6,5,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,12,9] [[4,17,4,1,9,3,2,16,4],[4,17,4,1,9,3,2,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode3097 (dead_all_cons checkedNode3100 rfl))

private theorem checkedNode3102 :
    Dead 1 [1,4,6,0,2,5,16,10,15] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,10,15] []
    (by decide +kernel) rfl

private theorem checkedNode3103 :
    Dead 2 [2,8,12,0,4,11,13,2,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,2,12] [[1,4,6,0,2,5,16,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode3102 rfl)

private theorem checkedNode3104 :
    Dead 3 [4,17,4,1,9,3,7,6,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,6,4] [[2,8,12,0,4,11,13,2,12]]
    (by decide +kernel) (dead_all_cons checkedNode3103 rfl)

private theorem checkedNode3105 :
    Dead 4 [9,14,9,2,18,6,14,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,12,9] [[4,17,4,1,9,3,7,6,4]]
    (by decide +kernel) (dead_all_cons checkedNode3104 rfl)

private theorem checkedNode3106 :
    Dead 1 [1,4,6,0,2,6,17,18,2] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,18,2] []
    (by decide +kernel) rfl

private theorem checkedNode3107 :
    Dead 2 [2,8,12,0,4,13,15,17,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,17,6] [[1,4,6,0,2,6,17,18,2]]
    (by decide +kernel) (dead_all_cons checkedNode3106 rfl)

private theorem checkedNode3108 :
    Dead 3 [4,17,4,1,9,7,12,15,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,15,14] [[2,8,12,0,4,13,15,17,6]]
    (by decide +kernel) (dead_all_cons checkedNode3107 rfl)

private theorem checkedNode3109 :
    Dead 4 [9,14,9,2,18,15,5,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,12,9] [[4,17,4,1,9,7,12,15,14]]
    (by decide +kernel) (dead_all_cons checkedNode3108 rfl)

private theorem checkedNode3110 :
    Dead 2 [2,8,12,0,4,13,18,2,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,2,4] []
    (by decide +kernel) rfl

private theorem checkedNode3111 :
    Dead 3 [4,17,4,1,9,7,17,5,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,5,9] [[2,8,12,0,4,13,18,2,4]]
    (by decide +kernel) (dead_all_cons checkedNode3110 rfl)

private theorem checkedNode3112 :
    Dead 2 [2,8,12,0,4,13,18,2,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,2,7] []
    (by decide +kernel) rfl

private theorem checkedNode3113 :
    Dead 3 [4,17,4,1,9,7,17,5,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,5,14] [[2,8,12,0,4,13,18,2,7]]
    (by decide +kernel) (dead_all_cons checkedNode3112 rfl)

private theorem checkedNode3114 :
    Dead 4 [9,14,9,2,18,15,14,12,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,12,9] [[4,17,4,1,9,7,17,5,9],[4,17,4,1,9,7,17,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode3111 (dead_all_cons checkedNode3113 rfl))

private theorem checkedNode3115 :
    Dead 5 [10,4,4,12,11,15,11,8,2] = true :=
  dead_succ_of_cover 4 [10,4,4,12,11,15,11,8,2] [[5,2,2,6,5,17,15,3,11],[9,14,9,2,9,6,5,12,9],[9,14,9,2,9,6,14,12,9],[9,14,9,2,18,6,5,12,9],[9,14,9,2,18,6,14,12,9],[9,14,9,2,18,15,5,12,9],[9,14,9,2,18,15,14,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode3036 (dead_all_cons checkedNode3061 (dead_all_cons checkedNode3094 (dead_all_cons checkedNode3101 (dead_all_cons checkedNode3105 (dead_all_cons checkedNode3109 (dead_all_cons checkedNode3114 rfl)))))))

private theorem checkedNode3116 :
    Dead 1 [1,4,6,0,1,3,5,10,2] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,10,2] []
    (by decide +kernel) rfl

private theorem checkedNode3117 :
    Dead 2 [2,8,12,0,2,6,11,0,5] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,0,5] [[1,4,6,0,1,3,5,10,2]]
    (by decide +kernel) (dead_all_cons checkedNode3116 rfl)

private theorem checkedNode3118 :
    Dead 3 [4,17,4,1,4,13,2,1,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,1,10] [[2,8,12,0,2,6,11,0,5]]
    (by decide +kernel) (dead_all_cons checkedNode3117 rfl)

private theorem checkedNode3119 :
    Dead 1 [1,4,4,15,1,13,5,0,2] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,0,2] []
    (by decide +kernel) rfl

private theorem checkedNode3120 :
    Dead 2 [2,8,9,10,4,6,11,0,5] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,0,5] [[1,4,4,15,1,13,5,0,2]]
    (by decide +kernel) (dead_all_cons checkedNode3119 rfl)

private theorem checkedNode3121 :
    Dead 1 [1,4,4,15,4,3,0,10,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,10,7] []
    (by decide +kernel) rfl

private theorem checkedNode3122 :
    Dead 1 [1,4,4,15,9,2,10,9,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,9,17] []
    (by decide +kernel) rfl

private theorem checkedNode3123 :
    Dead 2 [2,8,9,10,9,6,1,0,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,0,15] [[1,4,4,15,4,3,0,10,7],[1,4,4,15,9,2,10,9,17]]
    (by decide +kernel) (dead_all_cons checkedNode3121 (dead_all_cons checkedNode3122 rfl))

private theorem checkedNode3124 :
    Dead 1 [1,4,7,4,17,2,10,9,17] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,9,17] []
    (by decide +kernel) rfl

private theorem checkedNode3125 :
    Dead 2 [2,8,14,9,14,6,1,0,15] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,0,15] [[1,4,7,4,17,2,10,9,17]]
    (by decide +kernel) (dead_all_cons checkedNode3124 rfl)

private theorem checkedNode3126 :
    Dead 3 [4,17,9,0,9,13,2,1,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,1,10] [[2,8,9,10,4,6,11,0,5],[2,8,9,10,9,6,1,0,15],[2,8,14,9,14,6,1,0,15]]
    (by decide +kernel) (dead_all_cons checkedNode3120 (dead_all_cons checkedNode3123 (dead_all_cons checkedNode3125 rfl)))

private theorem checkedNode3127 :
    Dead 1 [1,4,4,15,2,18,2,5,4] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,5,4] []
    (by decide +kernel) rfl

private theorem checkedNode3128 :
    Dead 2 [2,8,9,10,6,16,5,10,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,10,9] [[1,4,4,15,2,18,2,5,4]]
    (by decide +kernel) (dead_all_cons checkedNode3127 rfl)

private theorem checkedNode3129 :
    Dead 3 [4,17,9,0,14,12,12,1,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,1,0] [[2,8,9,10,6,16,5,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode3128 rfl)

private theorem checkedNode3130 :
    Dead 4 [9,14,9,2,9,6,5,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,3,0] [[4,17,4,1,4,13,2,1,10],[4,17,9,0,9,13,2,1,10],[4,17,9,0,14,12,12,1,0]]
    (by decide +kernel) (dead_all_cons checkedNode3118 (dead_all_cons checkedNode3126 (dead_all_cons checkedNode3129 rfl)))

private theorem checkedNode3131 :
    Dead 1 [1,4,6,0,1,3,5,11,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,11,4] []
    (by decide +kernel) rfl

private theorem checkedNode3132 :
    Dead 2 [2,8,12,0,2,6,11,2,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,2,10] [[1,4,6,0,1,3,5,11,4]]
    (by decide +kernel) (dead_all_cons checkedNode3131 rfl)

private theorem checkedNode3133 :
    Dead 3 [4,17,4,1,4,13,2,6,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,6,0] [[2,8,12,0,2,6,11,2,10]]
    (by decide +kernel) (dead_all_cons checkedNode3132 rfl)

private theorem checkedNode3134 :
    Dead 1 [1,4,4,15,1,13,5,1,5] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,1,5] []
    (by decide +kernel) rfl

private theorem checkedNode3135 :
    Dead 2 [2,8,9,10,4,6,11,2,10] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,2,10] [[1,4,4,15,1,13,5,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode3134 rfl)

private theorem checkedNode3136 :
    Dead 1 [1,4,4,15,4,3,0,11,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,11,9] []
    (by decide +kernel) rfl

private theorem checkedNode3137 :
    Dead 2 [2,8,9,10,9,6,1,3,0] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,3,0] [[1,4,4,15,4,3,0,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode3136 rfl)

private theorem checkedNode3138 :
    Dead 2 [2,8,14,9,14,6,1,3,0] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,3,0] []
    (by decide +kernel) rfl

private theorem checkedNode3139 :
    Dead 3 [4,17,9,0,9,13,2,6,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,6,0] [[2,8,9,10,4,6,11,2,10],[2,8,9,10,9,6,1,3,0],[2,8,14,9,14,6,1,3,0]]
    (by decide +kernel) (dead_all_cons checkedNode3135 (dead_all_cons checkedNode3137 (dead_all_cons checkedNode3138 rfl)))

private theorem checkedNode3140 :
    Dead 3 [4,17,9,0,14,12,12,5,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,5,10] [[2,8,9,10,6,16,5,12,14],[2,8,14,9,16,15,15,12,4]]
    (by decide +kernel) (dead_all_cons checkedNode3049 (dead_all_cons checkedNode3051 rfl))

private theorem checkedNode3141 :
    Dead 4 [9,14,9,2,9,6,5,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,12,0] [[4,17,4,1,4,13,2,6,0],[4,17,9,0,9,13,2,6,0],[4,17,9,0,14,12,12,5,10]]
    (by decide +kernel) (dead_all_cons checkedNode3133 (dead_all_cons checkedNode3139 (dead_all_cons checkedNode3140 rfl)))

private theorem checkedNode3142 :
    Dead 1 [1,4,6,0,1,3,6,12,11] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,12,11] []
    (by decide +kernel) rfl

private theorem checkedNode3143 :
    Dead 2 [2,8,12,0,2,6,13,5,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,5,4] [[1,4,6,0,1,3,6,12,11]]
    (by decide +kernel) (dead_all_cons checkedNode3142 rfl)

private theorem checkedNode3144 :
    Dead 3 [4,17,4,1,4,13,6,11,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,11,9] [[2,8,12,0,2,6,13,5,4]]
    (by decide +kernel) (dead_all_cons checkedNode3143 rfl)

private theorem checkedNode3145 :
    Dead 1 [1,4,4,15,1,13,6,2,12] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,2,12] []
    (by decide +kernel) rfl

private theorem checkedNode3146 :
    Dead 2 [2,8,9,10,4,6,13,5,4] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,5,4] [[1,4,4,15,1,13,6,2,12]]
    (by decide +kernel) (dead_all_cons checkedNode3145 rfl)

private theorem checkedNode3147 :
    Dead 1 [1,4,4,15,4,3,1,12,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,12,14] []
    (by decide +kernel) rfl

private theorem checkedNode3148 :
    Dead 1 [1,4,4,15,9,2,11,12,4] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,12,4] []
    (by decide +kernel) rfl

private theorem checkedNode3149 :
    Dead 1 [1,4,4,15,9,2,11,12,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,12,9] []
    (by decide +kernel) rfl

private theorem checkedNode3150 :
    Dead 2 [2,8,9,10,9,6,3,5,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,5,9] [[1,4,4,15,4,3,1,12,14],[1,4,4,15,9,2,11,12,4],[1,4,4,15,9,2,11,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode3147 (dead_all_cons checkedNode3148 (dead_all_cons checkedNode3149 rfl)))

private theorem checkedNode3151 :
    Dead 1 [1,4,4,15,4,3,1,12,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,12,16] []
    (by decide +kernel) rfl

private theorem checkedNode3152 :
    Dead 1 [1,4,4,15,9,2,11,12,6] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,12,6] []
    (by decide +kernel) rfl

private theorem checkedNode3153 :
    Dead 2 [2,8,9,10,9,6,3,5,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,5,14] [[1,4,4,15,4,3,1,12,16],[1,4,4,15,9,2,11,12,6]]
    (by decide +kernel) (dead_all_cons checkedNode3151 (dead_all_cons checkedNode3152 rfl))

private theorem checkedNode3154 :
    Dead 1 [1,4,7,4,17,2,11,12,4] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,12,4] []
    (by decide +kernel) rfl

private theorem checkedNode3155 :
    Dead 1 [1,4,7,4,17,2,11,12,9] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,12,9] []
    (by decide +kernel) rfl

private theorem checkedNode3156 :
    Dead 2 [2,8,14,9,14,6,3,5,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,5,9] [[1,4,7,4,17,2,11,12,4],[1,4,7,4,17,2,11,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode3154 (dead_all_cons checkedNode3155 rfl))

private theorem checkedNode3157 :
    Dead 1 [1,4,7,4,17,2,11,12,6] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,12,6] []
    (by decide +kernel) rfl

private theorem checkedNode3158 :
    Dead 2 [2,8,14,9,14,6,3,5,14] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,5,14] [[1,4,7,4,17,2,11,12,6]]
    (by decide +kernel) (dead_all_cons checkedNode3157 rfl)

private theorem checkedNode3159 :
    Dead 3 [4,17,9,0,9,13,6,11,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,11,9] [[2,8,9,10,4,6,13,5,4],[2,8,9,10,9,6,3,5,9],[2,8,9,10,9,6,3,5,14],[2,8,14,9,14,6,3,5,9],[2,8,14,9,14,6,3,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode3146 (dead_all_cons checkedNode3150 (dead_all_cons checkedNode3153 (dead_all_cons checkedNode3156 (dead_all_cons checkedNode3158 rfl)))))

private theorem checkedNode3160 :
    Dead 4 [9,14,9,2,9,6,14,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,3,0] [[4,17,4,1,4,13,6,11,9],[4,17,9,0,9,13,6,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode3144 (dead_all_cons checkedNode3159 rfl))

private theorem checkedNode3161 :
    Dead 1 [1,4,4,15,2,18,3,8,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,3,8,17] []
    (by decide +kernel) rfl

private theorem checkedNode3162 :
    Dead 2 [2,8,9,10,6,16,7,17,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,17,14] [[1,4,4,15,2,18,3,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode3161 rfl)

private theorem checkedNode3163 :
    Dead 1 [1,4,7,4,18,7,8,18,11] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,18,11] []
    (by decide +kernel) rfl

private theorem checkedNode3164 :
    Dead 2 [2,8,14,9,16,15,17,17,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,17,4] [[1,4,7,4,18,7,8,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode3163 rfl)

private theorem checkedNode3165 :
    Dead 1 [1,4,7,4,18,7,8,18,14] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,18,14] []
    (by decide +kernel) rfl

private theorem checkedNode3166 :
    Dead 2 [2,8,14,9,16,15,17,17,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,17,9] [[1,4,7,4,18,7,8,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode3165 rfl)

private theorem checkedNode3167 :
    Dead 3 [4,17,9,0,14,12,16,15,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,15,9] [[2,8,9,10,6,16,7,17,14],[2,8,14,9,16,15,17,17,4],[2,8,14,9,16,15,17,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode3162 (dead_all_cons checkedNode3164 (dead_all_cons checkedNode3166 rfl)))

private theorem checkedNode3168 :
    Dead 4 [9,14,9,2,9,6,14,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,12,0] [[4,17,9,0,14,12,16,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode3167 rfl)

private theorem checkedNode3169 :
    Dead 1 [1,4,6,0,2,5,15,7,2] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,7,2] []
    (by decide +kernel) rfl

private theorem checkedNode3170 :
    Dead 2 [2,8,12,0,4,11,10,15,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,15,4] [[1,4,6,0,2,5,15,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode3169 rfl)

private theorem checkedNode3171 :
    Dead 1 [1,4,6,0,2,5,15,7,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,7,4] []
    (by decide +kernel) rfl

private theorem checkedNode3172 :
    Dead 2 [2,8,12,0,4,11,10,15,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,15,9] [[1,4,6,0,2,5,15,7,4]]
    (by decide +kernel) (dead_all_cons checkedNode3171 rfl)

private theorem checkedNode3173 :
    Dead 3 [4,17,4,1,9,3,2,11,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,11,9] [[2,8,12,0,4,11,10,15,4],[2,8,12,0,4,11,10,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode3170 (dead_all_cons checkedNode3172 rfl))

private theorem checkedNode3174 :
    Dead 4 [9,14,9,2,18,6,5,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,3,0] [[4,17,4,1,9,3,2,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode3173 rfl)

private theorem checkedNode3175 :
    Dead 4 [9,14,9,2,18,6,5,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,12,0] []
    (by decide +kernel) rfl

private theorem checkedNode3176 :
    Dead 1 [1,4,6,0,2,5,16,9,12] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,9,12] []
    (by decide +kernel) rfl

private theorem checkedNode3177 :
    Dead 2 [2,8,12,0,4,11,13,0,5] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,0,5] [[1,4,6,0,2,5,16,9,12]]
    (by decide +kernel) (dead_all_cons checkedNode3176 rfl)

private theorem checkedNode3178 :
    Dead 3 [4,17,4,1,9,3,7,1,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,1,10] [[2,8,12,0,4,11,13,0,5]]
    (by decide +kernel) (dead_all_cons checkedNode3177 rfl)

private theorem checkedNode3179 :
    Dead 4 [9,14,9,2,18,6,14,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,3,0] [[4,17,4,1,9,3,7,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode3178 rfl)

private theorem checkedNode3180 :
    Dead 1 [1,4,6,0,2,5,16,10,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,10,14] []
    (by decide +kernel) rfl

private theorem checkedNode3181 :
    Dead 2 [2,8,12,0,4,11,13,2,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,2,10] [[1,4,6,0,2,5,16,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode3180 rfl)

private theorem checkedNode3182 :
    Dead 3 [4,17,4,1,9,3,7,6,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,6,0] [[2,8,12,0,4,11,13,2,10]]
    (by decide +kernel) (dead_all_cons checkedNode3181 rfl)

private theorem checkedNode3183 :
    Dead 4 [9,14,9,2,18,6,14,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,12,0] [[4,17,4,1,9,3,7,6,0]]
    (by decide +kernel) (dead_all_cons checkedNode3182 rfl)

private theorem checkedNode3184 :
    Dead 4 [9,14,9,2,18,15,5,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,3,0] []
    (by decide +kernel) rfl

private theorem checkedNode3185 :
    Dead 1 [1,4,6,0,2,6,17,18,1] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,18,1] []
    (by decide +kernel) rfl

private theorem checkedNode3186 :
    Dead 2 [2,8,12,0,4,13,15,17,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,17,4] [[1,4,6,0,2,6,17,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode3185 rfl)

private theorem checkedNode3187 :
    Dead 1 [1,4,6,0,2,6,17,18,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,18,4] []
    (by decide +kernel) rfl

private theorem checkedNode3188 :
    Dead 1 [1,4,6,0,2,6,17,18,9] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,18,9] []
    (by decide +kernel) rfl

private theorem checkedNode3189 :
    Dead 2 [2,8,12,0,4,13,15,17,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,17,9] [[1,4,6,0,2,6,17,18,4],[1,4,6,0,2,6,17,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode3187 (dead_all_cons checkedNode3188 rfl))

private theorem checkedNode3190 :
    Dead 3 [4,17,4,1,9,7,12,15,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,15,9] [[2,8,12,0,4,13,15,17,4],[2,8,12,0,4,13,15,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode3186 (dead_all_cons checkedNode3189 rfl))

private theorem checkedNode3191 :
    Dead 4 [9,14,9,2,18,15,5,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,12,0] [[4,17,4,1,9,7,12,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode3190 rfl)

private theorem checkedNode3192 :
    Dead 2 [2,8,12,0,4,13,18,0,0] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,0,0] []
    (by decide +kernel) rfl

private theorem checkedNode3193 :
    Dead 3 [4,17,4,1,9,7,17,1,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,1,0] [[2,8,12,0,4,13,18,0,0]]
    (by decide +kernel) (dead_all_cons checkedNode3192 rfl)

private theorem checkedNode3194 :
    Dead 4 [9,14,9,2,18,15,14,3,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,3,0] [[4,17,4,1,9,7,17,1,0]]
    (by decide +kernel) (dead_all_cons checkedNode3193 rfl)

private theorem checkedNode3195 :
    Dead 2 [2,8,12,0,4,13,18,2,5] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,2,5] []
    (by decide +kernel) rfl

private theorem checkedNode3196 :
    Dead 3 [4,17,4,1,9,7,17,5,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,5,10] [[2,8,12,0,4,13,18,2,5]]
    (by decide +kernel) (dead_all_cons checkedNode3195 rfl)

private theorem checkedNode3197 :
    Dead 4 [9,14,9,2,18,15,14,12,0] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,12,0] [[4,17,4,1,9,7,17,5,10]]
    (by decide +kernel) (dead_all_cons checkedNode3196 rfl)

private theorem checkedNode3198 :
    Dead 5 [10,4,4,12,11,15,11,8,3] = true :=
  dead_succ_of_cover 4 [10,4,4,12,11,15,11,8,3] [[5,2,2,6,5,17,15,3,11],[9,14,9,2,9,6,5,3,0],[9,14,9,2,9,6,5,12,0],[9,14,9,2,9,6,5,12,9],[9,14,9,2,9,6,14,3,0],[9,14,9,2,9,6,14,12,0],[9,14,9,2,9,6,14,12,9],[9,14,9,2,18,6,5,3,0],[9,14,9,2,18,6,5,12,0],[9,14,9,2,18,6,5,12,9],[9,14,9,2,18,6,14,3,0],[9,14,9,2,18,6,14,12,0],[9,14,9,2,18,6,14,12,9],[9,14,9,2,18,15,5,3,0],[9,14,9,2,18,15,5,12,0],[9,14,9,2,18,15,5,12,9],[9,14,9,2,18,15,14,3,0],[9,14,9,2,18,15,14,12,0],[9,14,9,2,18,15,14,12,9]]
    (by decide +kernel) (dead_all_cons checkedNode3036 (dead_all_cons checkedNode3130 (dead_all_cons checkedNode3141 (dead_all_cons checkedNode3061 (dead_all_cons checkedNode3160 (dead_all_cons checkedNode3168 (dead_all_cons checkedNode3094 (dead_all_cons checkedNode3174 (dead_all_cons checkedNode3175 (dead_all_cons checkedNode3101 (dead_all_cons checkedNode3179 (dead_all_cons checkedNode3183 (dead_all_cons checkedNode3105 (dead_all_cons checkedNode3184 (dead_all_cons checkedNode3191 (dead_all_cons checkedNode3109 (dead_all_cons checkedNode3194 (dead_all_cons checkedNode3197 (dead_all_cons checkedNode3114 rfl)))))))))))))))))))

private theorem checkedNode3199 :
    Dead 2 [1,5,10,6,1,4,8,15,13] = true :=
  dead_succ_of_cover 1 [1,5,10,6,1,4,8,15,13] []
    (by decide +kernel) rfl

private theorem checkedNode3200 :
    Dead 3 [2,11,0,13,2,8,17,11,7] = true :=
  dead_succ_of_cover 2 [2,11,0,13,2,8,17,11,7] [[1,5,10,6,1,4,8,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3199 rfl)

private theorem checkedNode3201 :
    Dead 4 [5,2,2,6,5,17,15,3,15] = true :=
  dead_succ_of_cover 3 [5,2,2,6,5,17,15,3,15] [[2,11,0,13,2,8,17,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode3200 rfl)

private theorem checkedNode3202 :
    Dead 2 [2,8,12,0,2,6,11,0,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,0,6] [[1,4,6,0,1,3,5,10,2]]
    (by decide +kernel) (dead_all_cons checkedNode3116 rfl)

private theorem checkedNode3203 :
    Dead 3 [4,17,4,1,4,13,2,1,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,1,13] [[2,8,12,0,2,6,11,0,6]]
    (by decide +kernel) (dead_all_cons checkedNode3202 rfl)

private theorem checkedNode3204 :
    Dead 1 [1,4,4,15,1,13,5,0,3] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,0,3] []
    (by decide +kernel) rfl

private theorem checkedNode3205 :
    Dead 2 [2,8,9,10,4,6,11,0,6] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,0,6] [[1,4,4,15,1,13,5,0,3]]
    (by decide +kernel) (dead_all_cons checkedNode3204 rfl)

private theorem checkedNode3206 :
    Dead 2 [2,8,9,10,9,6,1,0,16] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,0,16] [[1,4,4,15,4,3,0,10,7],[1,4,4,15,9,2,10,9,17]]
    (by decide +kernel) (dead_all_cons checkedNode3121 (dead_all_cons checkedNode3122 rfl))

private theorem checkedNode3207 :
    Dead 2 [2,8,14,9,14,6,1,0,16] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,0,16] [[1,4,7,4,17,2,10,9,17]]
    (by decide +kernel) (dead_all_cons checkedNode3124 rfl)

private theorem checkedNode3208 :
    Dead 3 [4,17,9,0,9,13,2,1,13] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,1,13] [[2,8,9,10,4,6,11,0,6],[2,8,9,10,9,6,1,0,16],[2,8,14,9,14,6,1,0,16]]
    (by decide +kernel) (dead_all_cons checkedNode3205 (dead_all_cons checkedNode3206 (dead_all_cons checkedNode3207 rfl)))

private theorem checkedNode3209 :
    Dead 1 [1,4,4,15,2,18,2,5,5] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,5,5] []
    (by decide +kernel) rfl

private theorem checkedNode3210 :
    Dead 2 [2,8,9,10,6,16,5,10,11] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,10,11] [[1,4,4,15,2,18,2,5,5]]
    (by decide +kernel) (dead_all_cons checkedNode3209 rfl)

private theorem checkedNode3211 :
    Dead 1 [1,4,7,4,18,7,7,15,0] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,15,0] []
    (by decide +kernel) rfl

private theorem checkedNode3212 :
    Dead 2 [2,8,14,9,16,15,15,10,1] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,10,1] [[1,4,7,4,18,7,7,15,0]]
    (by decide +kernel) (dead_all_cons checkedNode3211 rfl)

private theorem checkedNode3213 :
    Dead 3 [4,17,9,0,14,12,12,1,3] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,1,3] [[2,8,9,10,6,16,5,10,11],[2,8,14,9,16,15,15,10,1]]
    (by decide +kernel) (dead_all_cons checkedNode3210 (dead_all_cons checkedNode3212 rfl))

private theorem checkedNode3214 :
    Dead 4 [9,14,9,2,9,6,5,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,3,7] [[4,17,4,1,4,13,2,1,13],[4,17,9,0,9,13,2,1,13],[4,17,9,0,14,12,12,1,3]]
    (by decide +kernel) (dead_all_cons checkedNode3203 (dead_all_cons checkedNode3208 (dead_all_cons checkedNode3213 rfl)))

private theorem checkedNode3215 :
    Dead 1 [1,4,6,0,1,3,5,10,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,10,4] []
    (by decide +kernel) rfl

private theorem checkedNode3216 :
    Dead 1 [1,4,6,0,1,3,5,10,9] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,10,9] []
    (by decide +kernel) rfl

private theorem checkedNode3217 :
    Dead 2 [2,8,12,0,2,6,11,0,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,0,9] [[1,4,6,0,1,3,5,10,4],[1,4,6,0,1,3,5,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode3215 (dead_all_cons checkedNode3216 rfl))

private theorem checkedNode3218 :
    Dead 3 [4,17,4,1,4,13,2,1,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,1,18] [[2,8,12,0,2,6,11,0,9]]
    (by decide +kernel) (dead_all_cons checkedNode3217 rfl)

private theorem checkedNode3219 :
    Dead 1 [1,4,4,15,1,13,5,0,4] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,0,4] []
    (by decide +kernel) rfl

private theorem checkedNode3220 :
    Dead 2 [2,8,9,10,4,6,11,0,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,0,9] [[1,4,4,15,1,13,5,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode3219 rfl)

private theorem checkedNode3221 :
    Dead 3 [4,17,9,0,9,13,2,1,18] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,1,18] [[2,8,9,10,4,6,11,0,9]]
    (by decide +kernel) (dead_all_cons checkedNode3220 rfl)

private theorem checkedNode3222 :
    Dead 1 [1,4,4,15,2,18,2,5,6] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,5,6] []
    (by decide +kernel) rfl

private theorem checkedNode3223 :
    Dead 2 [2,8,9,10,6,16,5,10,13] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,10,13] [[1,4,4,15,2,18,2,5,6]]
    (by decide +kernel) (dead_all_cons checkedNode3222 rfl)

private theorem checkedNode3224 :
    Dead 1 [1,4,7,4,18,7,7,15,1] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,15,1] []
    (by decide +kernel) rfl

private theorem checkedNode3225 :
    Dead 2 [2,8,14,9,16,15,15,10,3] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,10,3] [[1,4,7,4,18,7,7,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode3224 rfl)

private theorem checkedNode3226 :
    Dead 3 [4,17,9,0,14,12,12,1,8] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,1,8] [[2,8,9,10,6,16,5,10,13],[2,8,14,9,16,15,15,10,3]]
    (by decide +kernel) (dead_all_cons checkedNode3223 (dead_all_cons checkedNode3225 rfl))

private theorem checkedNode3227 :
    Dead 4 [9,14,9,2,9,6,5,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,3,16] [[4,17,4,1,4,13,2,1,18],[4,17,9,0,9,13,2,1,18],[4,17,9,0,14,12,12,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode3218 (dead_all_cons checkedNode3221 (dead_all_cons checkedNode3226 rfl)))

private theorem checkedNode3228 :
    Dead 2 [2,8,12,0,2,6,11,2,11] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,2,11] [[1,4,6,0,1,3,5,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode3037 rfl)

private theorem checkedNode3229 :
    Dead 3 [4,17,4,1,4,13,2,6,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,6,3] [[2,8,12,0,2,6,11,2,11]]
    (by decide +kernel) (dead_all_cons checkedNode3228 rfl)

private theorem checkedNode3230 :
    Dead 2 [2,8,9,10,4,6,11,2,11] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,2,11] [[1,4,4,15,1,13,5,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode3134 rfl)

private theorem checkedNode3231 :
    Dead 2 [2,8,9,10,9,6,1,3,1] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,3,1] [[1,4,4,15,4,3,0,11,10],[1,4,4,15,9,2,10,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode3042 (dead_all_cons checkedNode3043 rfl))

private theorem checkedNode3232 :
    Dead 2 [2,8,14,9,14,6,1,3,1] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,3,1] [[1,4,7,4,17,2,10,11,0]]
    (by decide +kernel) (dead_all_cons checkedNode3045 rfl)

private theorem checkedNode3233 :
    Dead 3 [4,17,9,0,9,13,2,6,3] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,6,3] [[2,8,9,10,4,6,11,2,11],[2,8,9,10,9,6,1,3,1],[2,8,14,9,14,6,1,3,1]]
    (by decide +kernel) (dead_all_cons checkedNode3230 (dead_all_cons checkedNode3231 (dead_all_cons checkedNode3232 rfl)))

private theorem checkedNode3234 :
    Dead 3 [4,17,9,0,14,12,12,5,13] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,5,13] [[2,8,9,10,6,16,5,12,16],[2,8,14,9,16,15,15,12,6]]
    (by decide +kernel) (dead_all_cons checkedNode3057 (dead_all_cons checkedNode3059 rfl))

private theorem checkedNode3235 :
    Dead 4 [9,14,9,2,9,6,5,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,12,7] [[4,17,4,1,4,13,2,6,3],[4,17,9,0,9,13,2,6,3],[4,17,9,0,14,12,12,5,13]]
    (by decide +kernel) (dead_all_cons checkedNode3229 (dead_all_cons checkedNode3233 (dead_all_cons checkedNode3234 rfl)))

private theorem checkedNode3236 :
    Dead 1 [1,4,6,0,1,3,5,11,6] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,11,6] []
    (by decide +kernel) rfl

private theorem checkedNode3237 :
    Dead 2 [2,8,12,0,2,6,11,2,14] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,2,14] [[1,4,6,0,1,3,5,11,6]]
    (by decide +kernel) (dead_all_cons checkedNode3236 rfl)

private theorem checkedNode3238 :
    Dead 3 [4,17,4,1,4,13,2,6,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,6,8] [[2,8,12,0,2,6,11,2,14]]
    (by decide +kernel) (dead_all_cons checkedNode3237 rfl)

private theorem checkedNode3239 :
    Dead 1 [1,4,4,15,1,13,5,1,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,1,7] []
    (by decide +kernel) rfl

private theorem checkedNode3240 :
    Dead 2 [2,8,9,10,4,6,11,2,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,2,14] [[1,4,4,15,1,13,5,1,7]]
    (by decide +kernel) (dead_all_cons checkedNode3239 rfl)

private theorem checkedNode3241 :
    Dead 1 [1,4,4,15,4,3,0,11,11] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,11,11] []
    (by decide +kernel) rfl

private theorem checkedNode3242 :
    Dead 1 [1,4,4,15,9,2,10,11,1] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,11,1] []
    (by decide +kernel) rfl

private theorem checkedNode3243 :
    Dead 2 [2,8,9,10,9,6,1,3,4] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,3,4] [[1,4,4,15,4,3,0,11,11],[1,4,4,15,9,2,10,11,1]]
    (by decide +kernel) (dead_all_cons checkedNode3241 (dead_all_cons checkedNode3242 rfl))

private theorem checkedNode3244 :
    Dead 1 [1,4,7,4,17,2,10,11,1] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,11,1] []
    (by decide +kernel) rfl

private theorem checkedNode3245 :
    Dead 2 [2,8,14,9,14,6,1,3,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,3,4] [[1,4,7,4,17,2,10,11,1]]
    (by decide +kernel) (dead_all_cons checkedNode3244 rfl)

private theorem checkedNode3246 :
    Dead 3 [4,17,9,0,9,13,2,6,8] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,6,8] [[2,8,9,10,4,6,11,2,14],[2,8,9,10,9,6,1,3,4],[2,8,14,9,14,6,1,3,4]]
    (by decide +kernel) (dead_all_cons checkedNode3240 (dead_all_cons checkedNode3243 (dead_all_cons checkedNode3245 rfl)))

private theorem checkedNode3247 :
    Dead 1 [1,4,4,15,2,18,2,6,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,6,9] []
    (by decide +kernel) rfl

private theorem checkedNode3248 :
    Dead 2 [2,8,9,10,6,16,5,12,18] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,12,18] [[1,4,4,15,2,18,2,6,9]]
    (by decide +kernel) (dead_all_cons checkedNode3247 rfl)

private theorem checkedNode3249 :
    Dead 1 [1,4,7,4,18,7,7,16,3] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,16,3] []
    (by decide +kernel) rfl

private theorem checkedNode3250 :
    Dead 2 [2,8,14,9,16,15,15,12,8] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,12,8] [[1,4,7,4,18,7,7,16,3]]
    (by decide +kernel) (dead_all_cons checkedNode3249 rfl)

private theorem checkedNode3251 :
    Dead 3 [4,17,9,0,14,12,12,5,18] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,5,18] [[2,8,9,10,6,16,5,12,18],[2,8,14,9,16,15,15,12,8]]
    (by decide +kernel) (dead_all_cons checkedNode3248 (dead_all_cons checkedNode3250 rfl))

private theorem checkedNode3252 :
    Dead 4 [9,14,9,2,9,6,5,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,12,16] [[4,17,4,1,4,13,2,6,8],[4,17,9,0,9,13,2,6,8],[4,17,9,0,14,12,12,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode3238 (dead_all_cons checkedNode3246 (dead_all_cons checkedNode3251 rfl)))

private theorem checkedNode3253 :
    Dead 1 [1,4,6,0,1,3,6,12,12] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,12,12] []
    (by decide +kernel) rfl

private theorem checkedNode3254 :
    Dead 2 [2,8,12,0,2,6,13,5,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,5,6] [[1,4,6,0,1,3,6,12,12]]
    (by decide +kernel) (dead_all_cons checkedNode3253 rfl)

private theorem checkedNode3255 :
    Dead 3 [4,17,4,1,4,13,6,11,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,11,13] [[2,8,12,0,2,6,13,5,6]]
    (by decide +kernel) (dead_all_cons checkedNode3254 rfl)

private theorem checkedNode3256 :
    Dead 1 [1,4,4,15,1,13,6,2,13] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,2,13] []
    (by decide +kernel) rfl

private theorem checkedNode3257 :
    Dead 2 [2,8,9,10,4,6,13,5,6] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,5,6] [[1,4,4,15,1,13,6,2,13]]
    (by decide +kernel) (dead_all_cons checkedNode3256 rfl)

private theorem checkedNode3258 :
    Dead 1 [1,4,4,15,4,3,1,12,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,12,17] []
    (by decide +kernel) rfl

private theorem checkedNode3259 :
    Dead 1 [1,4,4,15,9,2,11,12,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,12,7] []
    (by decide +kernel) rfl

private theorem checkedNode3260 :
    Dead 2 [2,8,9,10,9,6,3,5,16] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,5,16] [[1,4,4,15,4,3,1,12,17],[1,4,4,15,9,2,11,12,7]]
    (by decide +kernel) (dead_all_cons checkedNode3258 (dead_all_cons checkedNode3259 rfl))

private theorem checkedNode3261 :
    Dead 1 [1,4,7,4,17,2,11,12,7] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,12,7] []
    (by decide +kernel) rfl

private theorem checkedNode3262 :
    Dead 2 [2,8,14,9,14,6,3,5,16] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,5,16] [[1,4,7,4,17,2,11,12,7]]
    (by decide +kernel) (dead_all_cons checkedNode3261 rfl)

private theorem checkedNode3263 :
    Dead 3 [4,17,9,0,9,13,6,11,13] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,11,13] [[2,8,9,10,4,6,13,5,6],[2,8,9,10,9,6,3,5,16],[2,8,14,9,14,6,3,5,16]]
    (by decide +kernel) (dead_all_cons checkedNode3257 (dead_all_cons checkedNode3260 (dead_all_cons checkedNode3262 rfl)))

private theorem checkedNode3264 :
    Dead 1 [1,4,4,15,2,18,3,7,15] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,3,7,15] []
    (by decide +kernel) rfl

private theorem checkedNode3265 :
    Dead 2 [2,8,9,10,6,16,7,15,11] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,15,11] [[1,4,4,15,2,18,3,7,15]]
    (by decide +kernel) (dead_all_cons checkedNode3264 rfl)

private theorem checkedNode3266 :
    Dead 1 [1,4,7,4,18,7,8,17,10] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,17,10] []
    (by decide +kernel) rfl

private theorem checkedNode3267 :
    Dead 2 [2,8,14,9,16,15,17,15,1] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,15,1] [[1,4,7,4,18,7,8,17,10]]
    (by decide +kernel) (dead_all_cons checkedNode3266 rfl)

private theorem checkedNode3268 :
    Dead 3 [4,17,9,0,14,12,16,11,3] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,11,3] [[2,8,9,10,6,16,7,15,11],[2,8,14,9,16,15,17,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode3265 (dead_all_cons checkedNode3267 rfl))

private theorem checkedNode3269 :
    Dead 4 [9,14,9,2,9,6,14,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,3,7] [[4,17,4,1,4,13,6,11,13],[4,17,9,0,9,13,6,11,13],[4,17,9,0,14,12,16,11,3]]
    (by decide +kernel) (dead_all_cons checkedNode3255 (dead_all_cons checkedNode3263 (dead_all_cons checkedNode3268 rfl)))

private theorem checkedNode3270 :
    Dead 1 [1,4,6,0,1,3,6,12,13] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,12,13] []
    (by decide +kernel) rfl

private theorem checkedNode3271 :
    Dead 2 [2,8,12,0,2,6,13,5,8] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,5,8] [[1,4,6,0,1,3,6,12,13]]
    (by decide +kernel) (dead_all_cons checkedNode3270 rfl)

private theorem checkedNode3272 :
    Dead 3 [4,17,4,1,4,13,6,11,17] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,11,17] [[2,8,12,0,2,6,13,5,8]]
    (by decide +kernel) (dead_all_cons checkedNode3271 rfl)

private theorem checkedNode3273 :
    Dead 1 [1,4,4,15,1,13,6,2,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,2,14] []
    (by decide +kernel) rfl

private theorem checkedNode3274 :
    Dead 2 [2,8,9,10,4,6,13,5,8] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,5,8] [[1,4,4,15,1,13,6,2,14]]
    (by decide +kernel) (dead_all_cons checkedNode3273 rfl)

private theorem checkedNode3275 :
    Dead 1 [1,4,4,15,4,3,1,12,18] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,12,18] []
    (by decide +kernel) rfl

private theorem checkedNode3276 :
    Dead 1 [1,4,4,15,9,2,11,12,8] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,12,8] []
    (by decide +kernel) rfl

private theorem checkedNode3277 :
    Dead 2 [2,8,9,10,9,6,3,5,18] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,5,18] [[1,4,4,15,4,3,1,12,18],[1,4,4,15,9,2,11,12,8]]
    (by decide +kernel) (dead_all_cons checkedNode3275 (dead_all_cons checkedNode3276 rfl))

private theorem checkedNode3278 :
    Dead 1 [1,4,7,4,17,2,11,12,8] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,12,8] []
    (by decide +kernel) rfl

private theorem checkedNode3279 :
    Dead 2 [2,8,14,9,14,6,3,5,18] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,5,18] [[1,4,7,4,17,2,11,12,8]]
    (by decide +kernel) (dead_all_cons checkedNode3278 rfl)

private theorem checkedNode3280 :
    Dead 3 [4,17,9,0,9,13,6,11,17] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,11,17] [[2,8,9,10,4,6,13,5,8],[2,8,9,10,9,6,3,5,18],[2,8,14,9,14,6,3,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode3274 (dead_all_cons checkedNode3277 (dead_all_cons checkedNode3279 rfl)))

private theorem checkedNode3281 :
    Dead 1 [1,4,4,15,2,18,3,7,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,3,7,16] []
    (by decide +kernel) rfl

private theorem checkedNode3282 :
    Dead 2 [2,8,9,10,6,16,7,15,13] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,15,13] [[1,4,4,15,2,18,3,7,16]]
    (by decide +kernel) (dead_all_cons checkedNode3281 rfl)

private theorem checkedNode3283 :
    Dead 1 [1,4,7,4,18,7,8,17,11] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,17,11] []
    (by decide +kernel) rfl

private theorem checkedNode3284 :
    Dead 2 [2,8,14,9,16,15,17,15,3] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,15,3] [[1,4,7,4,18,7,8,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode3283 rfl)

private theorem checkedNode3285 :
    Dead 3 [4,17,9,0,14,12,16,11,7] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,11,7] [[2,8,9,10,6,16,7,15,13],[2,8,14,9,16,15,17,15,3]]
    (by decide +kernel) (dead_all_cons checkedNode3282 (dead_all_cons checkedNode3284 rfl))

private theorem checkedNode3286 :
    Dead 4 [9,14,9,2,9,6,14,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,3,16] [[4,17,4,1,4,13,6,11,17],[4,17,9,0,9,13,6,11,17],[4,17,9,0,14,12,16,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode3272 (dead_all_cons checkedNode3280 (dead_all_cons checkedNode3285 rfl)))

private theorem checkedNode3287 :
    Dead 2 [2,8,12,0,2,6,13,7,11] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,7,11] [[1,4,6,0,1,3,6,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode3062 rfl)

private theorem checkedNode3288 :
    Dead 3 [4,17,4,1,4,13,6,16,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,16,3] [[2,8,12,0,2,6,13,7,11]]
    (by decide +kernel) (dead_all_cons checkedNode3287 rfl)

private theorem checkedNode3289 :
    Dead 1 [1,4,4,15,1,13,6,3,15] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,3,15] []
    (by decide +kernel) rfl

private theorem checkedNode3290 :
    Dead 2 [2,8,9,10,4,6,13,7,11] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,7,11] [[1,4,4,15,1,13,6,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode3289 rfl)

private theorem checkedNode3291 :
    Dead 2 [2,8,9,10,9,6,3,8,1] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,8,1] [[1,4,4,15,4,3,1,14,0],[1,4,4,15,9,2,11,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode3072 (dead_all_cons checkedNode3073 rfl))

private theorem checkedNode3292 :
    Dead 2 [2,8,14,9,14,6,3,8,1] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,8,1] [[1,4,7,4,17,2,11,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode3075 rfl)

private theorem checkedNode3293 :
    Dead 3 [4,17,9,0,9,13,6,16,3] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,16,3] [[2,8,9,10,4,6,13,7,11],[2,8,9,10,9,6,3,8,1],[2,8,14,9,14,6,3,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode3290 (dead_all_cons checkedNode3291 (dead_all_cons checkedNode3292 rfl)))

private theorem checkedNode3294 :
    Dead 3 [4,17,9,0,14,12,16,15,13] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,15,13] [[2,8,9,10,6,16,7,17,16],[2,8,14,9,16,15,17,17,6]]
    (by decide +kernel) (dead_all_cons checkedNode3090 (dead_all_cons checkedNode3092 rfl))

private theorem checkedNode3295 :
    Dead 4 [9,14,9,2,9,6,14,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,12,7] [[4,17,4,1,4,13,6,16,3],[4,17,9,0,9,13,6,16,3],[4,17,9,0,14,12,16,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3288 (dead_all_cons checkedNode3293 (dead_all_cons checkedNode3294 rfl)))

private theorem checkedNode3296 :
    Dead 2 [2,8,12,0,2,6,13,7,13] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,7,13] [[1,4,6,0,1,3,6,13,16]]
    (by decide +kernel) (dead_all_cons checkedNode3067 rfl)

private theorem checkedNode3297 :
    Dead 3 [4,17,4,1,4,13,6,16,7] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,16,7] [[2,8,12,0,2,6,13,7,13]]
    (by decide +kernel) (dead_all_cons checkedNode3296 rfl)

private theorem checkedNode3298 :
    Dead 2 [2,8,9,10,4,6,13,7,13] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,7,13] [[1,4,4,15,1,13,6,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode3070 rfl)

private theorem checkedNode3299 :
    Dead 2 [2,8,9,10,9,6,3,8,3] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,8,3] [[1,4,4,15,4,3,1,14,1],[1,4,4,15,9,2,11,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode3083 (dead_all_cons checkedNode3084 rfl))

private theorem checkedNode3300 :
    Dead 2 [2,8,14,9,14,6,3,8,3] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,8,3] [[1,4,7,4,17,2,11,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode3086 rfl)

private theorem checkedNode3301 :
    Dead 3 [4,17,9,0,9,13,6,16,7] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,16,7] [[2,8,9,10,4,6,13,7,13],[2,8,9,10,9,6,3,8,3],[2,8,14,9,14,6,3,8,3]]
    (by decide +kernel) (dead_all_cons checkedNode3298 (dead_all_cons checkedNode3299 (dead_all_cons checkedNode3300 rfl)))

private theorem checkedNode3302 :
    Dead 2 [2,8,9,10,6,16,7,17,18] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,17,18] []
    (by decide +kernel) rfl

private theorem checkedNode3303 :
    Dead 1 [1,4,7,4,18,7,8,18,13] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,18,13] []
    (by decide +kernel) rfl

private theorem checkedNode3304 :
    Dead 2 [2,8,14,9,16,15,17,17,8] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,17,8] [[1,4,7,4,18,7,8,18,13]]
    (by decide +kernel) (dead_all_cons checkedNode3303 rfl)

private theorem checkedNode3305 :
    Dead 3 [4,17,9,0,14,12,16,15,17] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,15,17] [[2,8,9,10,6,16,7,17,18],[2,8,14,9,16,15,17,17,8]]
    (by decide +kernel) (dead_all_cons checkedNode3302 (dead_all_cons checkedNode3304 rfl))

private theorem checkedNode3306 :
    Dead 4 [9,14,9,2,9,6,14,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,12,16] [[4,17,4,1,4,13,6,16,7],[4,17,9,0,9,13,6,16,7],[4,17,9,0,14,12,16,15,17]]
    (by decide +kernel) (dead_all_cons checkedNode3297 (dead_all_cons checkedNode3301 (dead_all_cons checkedNode3305 rfl)))

private theorem checkedNode3307 :
    Dead 1 [1,4,6,0,2,5,15,7,3] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,7,3] []
    (by decide +kernel) rfl

private theorem checkedNode3308 :
    Dead 2 [2,8,12,0,4,11,10,15,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,15,6] [[1,4,6,0,2,5,15,7,3]]
    (by decide +kernel) (dead_all_cons checkedNode3307 rfl)

private theorem checkedNode3309 :
    Dead 3 [4,17,4,1,9,3,2,11,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,11,13] [[2,8,12,0,4,11,10,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode3308 rfl)

private theorem checkedNode3310 :
    Dead 4 [9,14,9,2,18,6,5,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,3,7] [[4,17,4,1,9,3,2,11,13]]
    (by decide +kernel) (dead_all_cons checkedNode3309 rfl)

private theorem checkedNode3311 :
    Dead 2 [2,8,12,0,4,11,10,15,8] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,15,8] [[1,4,6,0,2,5,15,7,4]]
    (by decide +kernel) (dead_all_cons checkedNode3171 rfl)

private theorem checkedNode3312 :
    Dead 3 [4,17,4,1,9,3,2,11,17] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,11,17] [[2,8,12,0,4,11,10,15,8]]
    (by decide +kernel) (dead_all_cons checkedNode3311 rfl)

private theorem checkedNode3313 :
    Dead 4 [9,14,9,2,18,6,5,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,3,16] [[4,17,4,1,9,3,2,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode3312 rfl)

private theorem checkedNode3314 :
    Dead 3 [4,17,4,1,9,3,2,16,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,16,3] [[2,8,12,0,4,11,10,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode3096 rfl)

private theorem checkedNode3315 :
    Dead 4 [9,14,9,2,18,6,5,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,12,7] [[4,17,4,1,9,3,2,16,3]]
    (by decide +kernel) (dead_all_cons checkedNode3314 rfl)

private theorem checkedNode3316 :
    Dead 1 [1,4,6,0,2,5,15,8,6] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,8,6] []
    (by decide +kernel) rfl

private theorem checkedNode3317 :
    Dead 2 [2,8,12,0,4,11,10,17,13] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,17,13] [[1,4,6,0,2,5,15,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode3316 rfl)

private theorem checkedNode3318 :
    Dead 3 [4,17,4,1,9,3,2,16,7] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,16,7] [[2,8,12,0,4,11,10,17,13]]
    (by decide +kernel) (dead_all_cons checkedNode3317 rfl)

private theorem checkedNode3319 :
    Dead 4 [9,14,9,2,18,6,5,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,12,16] [[4,17,4,1,9,3,2,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode3318 rfl)

private theorem checkedNode3320 :
    Dead 2 [2,8,12,0,4,11,13,0,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,0,6] [[1,4,6,0,2,5,16,9,12]]
    (by decide +kernel) (dead_all_cons checkedNode3176 rfl)

private theorem checkedNode3321 :
    Dead 3 [4,17,4,1,9,3,7,1,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,1,13] [[2,8,12,0,4,11,13,0,6]]
    (by decide +kernel) (dead_all_cons checkedNode3320 rfl)

private theorem checkedNode3322 :
    Dead 4 [9,14,9,2,18,6,14,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,3,7] [[4,17,4,1,9,3,7,1,13]]
    (by decide +kernel) (dead_all_cons checkedNode3321 rfl)

private theorem checkedNode3323 :
    Dead 1 [1,4,6,0,2,5,16,9,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,9,14] []
    (by decide +kernel) rfl

private theorem checkedNode3324 :
    Dead 2 [2,8,12,0,4,11,13,0,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,0,9] [[1,4,6,0,2,5,16,9,14]]
    (by decide +kernel) (dead_all_cons checkedNode3323 rfl)

private theorem checkedNode3325 :
    Dead 3 [4,17,4,1,9,3,7,1,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,1,18] [[2,8,12,0,4,11,13,0,9]]
    (by decide +kernel) (dead_all_cons checkedNode3324 rfl)

private theorem checkedNode3326 :
    Dead 4 [9,14,9,2,18,6,14,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,3,16] [[4,17,4,1,9,3,7,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode3325 rfl)

private theorem checkedNode3327 :
    Dead 2 [2,8,12,0,4,11,13,2,11] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,2,11] [[1,4,6,0,2,5,16,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode3102 rfl)

private theorem checkedNode3328 :
    Dead 3 [4,17,4,1,9,3,7,6,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,6,3] [[2,8,12,0,4,11,13,2,11]]
    (by decide +kernel) (dead_all_cons checkedNode3327 rfl)

private theorem checkedNode3329 :
    Dead 4 [9,14,9,2,18,6,14,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,12,7] [[4,17,4,1,9,3,7,6,3]]
    (by decide +kernel) (dead_all_cons checkedNode3328 rfl)

private theorem checkedNode3330 :
    Dead 1 [1,4,6,0,2,5,16,10,16] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,10,16] []
    (by decide +kernel) rfl

private theorem checkedNode3331 :
    Dead 2 [2,8,12,0,4,11,13,2,14] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,2,14] [[1,4,6,0,2,5,16,10,16]]
    (by decide +kernel) (dead_all_cons checkedNode3330 rfl)

private theorem checkedNode3332 :
    Dead 3 [4,17,4,1,9,3,7,6,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,6,8] [[2,8,12,0,4,11,13,2,14]]
    (by decide +kernel) (dead_all_cons checkedNode3331 rfl)

private theorem checkedNode3333 :
    Dead 4 [9,14,9,2,18,6,14,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,12,16] [[4,17,4,1,9,3,7,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode3332 rfl)

private theorem checkedNode3334 :
    Dead 1 [1,4,6,0,2,6,17,17,0] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,17,0] []
    (by decide +kernel) rfl

private theorem checkedNode3335 :
    Dead 2 [2,8,12,0,4,13,15,15,1] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,15,1] [[1,4,6,0,2,6,17,17,0]]
    (by decide +kernel) (dead_all_cons checkedNode3334 rfl)

private theorem checkedNode3336 :
    Dead 3 [4,17,4,1,9,7,12,11,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,11,3] [[2,8,12,0,4,13,15,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode3335 rfl)

private theorem checkedNode3337 :
    Dead 4 [9,14,9,2,18,15,5,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,3,7] [[4,17,4,1,9,7,12,11,3]]
    (by decide +kernel) (dead_all_cons checkedNode3336 rfl)

private theorem checkedNode3338 :
    Dead 1 [1,4,6,0,2,6,17,17,1] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,17,1] []
    (by decide +kernel) rfl

private theorem checkedNode3339 :
    Dead 2 [2,8,12,0,4,13,15,15,3] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,15,3] [[1,4,6,0,2,6,17,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode3338 rfl)

private theorem checkedNode3340 :
    Dead 3 [4,17,4,1,9,7,12,11,7] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,11,7] [[2,8,12,0,4,13,15,15,3]]
    (by decide +kernel) (dead_all_cons checkedNode3339 rfl)

private theorem checkedNode3341 :
    Dead 4 [9,14,9,2,18,15,5,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,3,16] [[4,17,4,1,9,7,12,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode3340 rfl)

private theorem checkedNode3342 :
    Dead 3 [4,17,4,1,9,7,12,15,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,15,13] [[2,8,12,0,4,13,15,17,6]]
    (by decide +kernel) (dead_all_cons checkedNode3107 rfl)

private theorem checkedNode3343 :
    Dead 4 [9,14,9,2,18,15,5,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,12,7] [[4,17,4,1,9,7,12,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3342 rfl)

private theorem checkedNode3344 :
    Dead 1 [1,4,6,0,2,6,17,18,3] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,18,3] []
    (by decide +kernel) rfl

private theorem checkedNode3345 :
    Dead 2 [2,8,12,0,4,13,15,17,8] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,17,8] [[1,4,6,0,2,6,17,18,3]]
    (by decide +kernel) (dead_all_cons checkedNode3344 rfl)

private theorem checkedNode3346 :
    Dead 3 [4,17,4,1,9,7,12,15,17] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,15,17] [[2,8,12,0,4,13,15,17,8]]
    (by decide +kernel) (dead_all_cons checkedNode3345 rfl)

private theorem checkedNode3347 :
    Dead 4 [9,14,9,2,18,15,5,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,12,16] [[4,17,4,1,9,7,12,15,17]]
    (by decide +kernel) (dead_all_cons checkedNode3346 rfl)

private theorem checkedNode3348 :
    Dead 2 [2,8,12,0,4,13,18,0,1] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,0,1] []
    (by decide +kernel) rfl

private theorem checkedNode3349 :
    Dead 3 [4,17,4,1,9,7,17,1,3] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,1,3] [[2,8,12,0,4,13,18,0,1]]
    (by decide +kernel) (dead_all_cons checkedNode3348 rfl)

private theorem checkedNode3350 :
    Dead 4 [9,14,9,2,18,15,14,3,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,3,7] [[4,17,4,1,9,7,17,1,3]]
    (by decide +kernel) (dead_all_cons checkedNode3349 rfl)

private theorem checkedNode3351 :
    Dead 2 [2,8,12,0,4,13,18,0,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,0,4] []
    (by decide +kernel) rfl

private theorem checkedNode3352 :
    Dead 3 [4,17,4,1,9,7,17,1,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,1,8] [[2,8,12,0,4,13,18,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode3351 rfl)

private theorem checkedNode3353 :
    Dead 4 [9,14,9,2,18,15,14,3,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,3,16] [[4,17,4,1,9,7,17,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode3352 rfl)

private theorem checkedNode3354 :
    Dead 2 [2,8,12,0,4,13,18,2,6] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,2,6] []
    (by decide +kernel) rfl

private theorem checkedNode3355 :
    Dead 3 [4,17,4,1,9,7,17,5,13] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,5,13] [[2,8,12,0,4,13,18,2,6]]
    (by decide +kernel) (dead_all_cons checkedNode3354 rfl)

private theorem checkedNode3356 :
    Dead 4 [9,14,9,2,18,15,14,12,7] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,12,7] [[4,17,4,1,9,7,17,5,13]]
    (by decide +kernel) (dead_all_cons checkedNode3355 rfl)

private theorem checkedNode3357 :
    Dead 2 [2,8,12,0,4,13,18,2,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,2,9] []
    (by decide +kernel) rfl

private theorem checkedNode3358 :
    Dead 3 [4,17,4,1,9,7,17,5,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,5,18] [[2,8,12,0,4,13,18,2,9]]
    (by decide +kernel) (dead_all_cons checkedNode3357 rfl)

private theorem checkedNode3359 :
    Dead 4 [9,14,9,2,18,15,14,12,16] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,12,16] [[4,17,4,1,9,7,17,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode3358 rfl)

private theorem checkedNode3360 :
    Dead 5 [10,4,4,12,11,15,11,8,10] = true :=
  dead_succ_of_cover 4 [10,4,4,12,11,15,11,8,10] [[5,2,2,6,5,17,15,3,15],[9,14,9,2,9,6,5,3,7],[9,14,9,2,9,6,5,3,16],[9,14,9,2,9,6,5,12,7],[9,14,9,2,9,6,5,12,16],[9,14,9,2,9,6,14,3,7],[9,14,9,2,9,6,14,3,16],[9,14,9,2,9,6,14,12,7],[9,14,9,2,9,6,14,12,16],[9,14,9,2,18,6,5,3,7],[9,14,9,2,18,6,5,3,16],[9,14,9,2,18,6,5,12,7],[9,14,9,2,18,6,5,12,16],[9,14,9,2,18,6,14,3,7],[9,14,9,2,18,6,14,3,16],[9,14,9,2,18,6,14,12,7],[9,14,9,2,18,6,14,12,16],[9,14,9,2,18,15,5,3,7],[9,14,9,2,18,15,5,3,16],[9,14,9,2,18,15,5,12,7],[9,14,9,2,18,15,5,12,16],[9,14,9,2,18,15,14,3,7],[9,14,9,2,18,15,14,3,16],[9,14,9,2,18,15,14,12,7],[9,14,9,2,18,15,14,12,16]]
    (by decide +kernel) (dead_all_cons checkedNode3201 (dead_all_cons checkedNode3214 (dead_all_cons checkedNode3227 (dead_all_cons checkedNode3235 (dead_all_cons checkedNode3252 (dead_all_cons checkedNode3269 (dead_all_cons checkedNode3286 (dead_all_cons checkedNode3295 (dead_all_cons checkedNode3306 (dead_all_cons checkedNode3310 (dead_all_cons checkedNode3313 (dead_all_cons checkedNode3315 (dead_all_cons checkedNode3319 (dead_all_cons checkedNode3322 (dead_all_cons checkedNode3326 (dead_all_cons checkedNode3329 (dead_all_cons checkedNode3333 (dead_all_cons checkedNode3337 (dead_all_cons checkedNode3341 (dead_all_cons checkedNode3343 (dead_all_cons checkedNode3347 (dead_all_cons checkedNode3350 (dead_all_cons checkedNode3353 (dead_all_cons checkedNode3356 (dead_all_cons checkedNode3359 rfl)))))))))))))))))))))))))

private theorem checkedNode3361 :
    Dead 1 [1,4,6,0,1,3,5,10,3] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,10,3] []
    (by decide +kernel) rfl

private theorem checkedNode3362 :
    Dead 2 [2,8,12,0,2,6,11,0,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,0,7] [[1,4,6,0,1,3,5,10,3]]
    (by decide +kernel) (dead_all_cons checkedNode3361 rfl)

private theorem checkedNode3363 :
    Dead 3 [4,17,4,1,4,13,2,1,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,1,14] [[2,8,12,0,2,6,11,0,7]]
    (by decide +kernel) (dead_all_cons checkedNode3362 rfl)

private theorem checkedNode3364 :
    Dead 2 [2,8,9,10,4,6,11,0,7] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,0,7] [[1,4,4,15,1,13,5,0,3]]
    (by decide +kernel) (dead_all_cons checkedNode3204 rfl)

private theorem checkedNode3365 :
    Dead 1 [1,4,4,15,4,3,0,10,8] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,10,8] []
    (by decide +kernel) rfl

private theorem checkedNode3366 :
    Dead 1 [1,4,4,15,9,2,10,9,18] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,9,18] []
    (by decide +kernel) rfl

private theorem checkedNode3367 :
    Dead 2 [2,8,9,10,9,6,1,0,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,0,17] [[1,4,4,15,4,3,0,10,8],[1,4,4,15,9,2,10,9,18]]
    (by decide +kernel) (dead_all_cons checkedNode3365 (dead_all_cons checkedNode3366 rfl))

private theorem checkedNode3368 :
    Dead 1 [1,4,7,4,17,2,10,9,18] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,9,18] []
    (by decide +kernel) rfl

private theorem checkedNode3369 :
    Dead 2 [2,8,14,9,14,6,1,0,17] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,0,17] [[1,4,7,4,17,2,10,9,18]]
    (by decide +kernel) (dead_all_cons checkedNode3368 rfl)

private theorem checkedNode3370 :
    Dead 3 [4,17,9,0,9,13,2,1,14] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,1,14] [[2,8,9,10,4,6,11,0,7],[2,8,9,10,9,6,1,0,17],[2,8,14,9,14,6,1,0,17]]
    (by decide +kernel) (dead_all_cons checkedNode3364 (dead_all_cons checkedNode3367 (dead_all_cons checkedNode3369 rfl)))

private theorem checkedNode3371 :
    Dead 3 [4,17,9,0,14,12,12,1,4] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,1,4] [[2,8,9,10,6,16,5,10,11],[2,8,14,9,16,15,15,10,1]]
    (by decide +kernel) (dead_all_cons checkedNode3210 (dead_all_cons checkedNode3212 rfl))

private theorem checkedNode3372 :
    Dead 4 [9,14,9,2,9,6,5,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,3,8] [[4,17,4,1,4,13,2,1,14],[4,17,9,0,9,13,2,1,14],[4,17,9,0,14,12,12,1,4]]
    (by decide +kernel) (dead_all_cons checkedNode3363 (dead_all_cons checkedNode3370 (dead_all_cons checkedNode3371 rfl)))

private theorem checkedNode3373 :
    Dead 4 [9,14,9,2,9,6,5,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,3,17] [[4,17,4,1,4,13,2,1,18],[4,17,9,0,9,13,2,1,18],[4,17,9,0,14,12,12,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode3218 (dead_all_cons checkedNode3221 (dead_all_cons checkedNode3226 rfl)))

private theorem checkedNode3374 :
    Dead 4 [9,14,9,2,9,6,5,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,12,8] [[4,17,4,1,4,13,2,6,4],[4,17,9,0,9,13,2,6,4],[4,17,9,0,14,12,12,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode3039 (dead_all_cons checkedNode3047 (dead_all_cons checkedNode3060 rfl)))

private theorem checkedNode3375 :
    Dead 4 [9,14,9,2,9,6,5,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,12,17] [[4,17,4,1,4,13,2,6,8],[4,17,9,0,9,13,2,6,8],[4,17,9,0,14,12,12,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode3238 (dead_all_cons checkedNode3246 (dead_all_cons checkedNode3251 rfl)))

private theorem checkedNode3376 :
    Dead 4 [9,14,9,2,9,6,14,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,3,8] [[4,17,4,1,4,13,6,11,13],[4,17,9,0,9,13,6,11,13],[4,17,9,0,14,12,16,11,3]]
    (by decide +kernel) (dead_all_cons checkedNode3255 (dead_all_cons checkedNode3263 (dead_all_cons checkedNode3268 rfl)))

private theorem checkedNode3377 :
    Dead 1 [1,4,6,0,1,3,6,12,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,12,14] []
    (by decide +kernel) rfl

private theorem checkedNode3378 :
    Dead 2 [2,8,12,0,2,6,13,5,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,5,9] [[1,4,6,0,1,3,6,12,14]]
    (by decide +kernel) (dead_all_cons checkedNode3377 rfl)

private theorem checkedNode3379 :
    Dead 3 [4,17,4,1,4,13,6,11,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,11,18] [[2,8,12,0,2,6,13,5,9]]
    (by decide +kernel) (dead_all_cons checkedNode3378 rfl)

private theorem checkedNode3380 :
    Dead 1 [1,4,4,15,1,13,6,2,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,2,9] []
    (by decide +kernel) rfl

private theorem checkedNode3381 :
    Dead 2 [2,8,9,10,4,6,13,5,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,5,9] [[1,4,4,15,1,13,6,2,9],[1,4,4,15,1,13,6,2,14]]
    (by decide +kernel) (dead_all_cons checkedNode3380 (dead_all_cons checkedNode3273 rfl))

private theorem checkedNode3382 :
    Dead 3 [4,17,9,0,9,13,6,11,18] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,11,18] [[2,8,9,10,4,6,13,5,9]]
    (by decide +kernel) (dead_all_cons checkedNode3381 rfl)

private theorem checkedNode3383 :
    Dead 3 [4,17,9,0,14,12,16,11,8] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,11,8] [[2,8,9,10,6,16,7,15,13],[2,8,14,9,16,15,17,15,3]]
    (by decide +kernel) (dead_all_cons checkedNode3282 (dead_all_cons checkedNode3284 rfl))

private theorem checkedNode3384 :
    Dead 4 [9,14,9,2,9,6,14,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,3,17] [[4,17,4,1,4,13,6,11,18],[4,17,9,0,9,13,6,11,18],[4,17,9,0,14,12,16,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode3379 (dead_all_cons checkedNode3382 (dead_all_cons checkedNode3383 rfl)))

private theorem checkedNode3385 :
    Dead 4 [9,14,9,2,9,6,14,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,12,8] [[4,17,4,1,4,13,6,16,3],[4,17,9,0,9,13,6,16,3],[4,17,9,0,14,12,16,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3288 (dead_all_cons checkedNode3293 (dead_all_cons checkedNode3294 rfl)))

private theorem checkedNode3386 :
    Dead 3 [4,17,4,1,4,13,6,16,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,16,8] [[2,8,12,0,2,6,13,7,14]]
    (by decide +kernel) (dead_all_cons checkedNode3068 rfl)

private theorem checkedNode3387 :
    Dead 3 [4,17,9,0,9,13,6,16,8] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,16,8] [[2,8,9,10,4,6,13,7,14],[2,8,9,10,9,6,3,8,4],[2,8,14,9,14,6,3,8,4]]
    (by decide +kernel) (dead_all_cons checkedNode3082 (dead_all_cons checkedNode3085 (dead_all_cons checkedNode3087 rfl)))

private theorem checkedNode3388 :
    Dead 3 [4,17,9,0,14,12,16,15,18] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,15,18] [[2,8,9,10,6,16,7,17,18],[2,8,14,9,16,15,17,17,8]]
    (by decide +kernel) (dead_all_cons checkedNode3302 (dead_all_cons checkedNode3304 rfl))

private theorem checkedNode3389 :
    Dead 4 [9,14,9,2,9,6,14,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,12,17] [[4,17,4,1,4,13,6,16,8],[4,17,9,0,9,13,6,16,8],[4,17,9,0,14,12,16,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode3386 (dead_all_cons checkedNode3387 (dead_all_cons checkedNode3388 rfl)))

private theorem checkedNode3390 :
    Dead 4 [9,14,9,2,18,6,5,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,3,8] [[4,17,4,1,9,3,2,11,13]]
    (by decide +kernel) (dead_all_cons checkedNode3309 rfl)

private theorem checkedNode3391 :
    Dead 3 [4,17,4,1,9,3,2,11,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,11,18] [[2,8,12,0,4,11,10,15,8]]
    (by decide +kernel) (dead_all_cons checkedNode3311 rfl)

private theorem checkedNode3392 :
    Dead 4 [9,14,9,2,18,6,5,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,3,17] [[4,17,4,1,9,3,2,11,18]]
    (by decide +kernel) (dead_all_cons checkedNode3391 rfl)

private theorem checkedNode3393 :
    Dead 4 [9,14,9,2,18,6,5,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,12,8] [[4,17,4,1,9,3,2,16,3]]
    (by decide +kernel) (dead_all_cons checkedNode3314 rfl)

private theorem checkedNode3394 :
    Dead 3 [4,17,4,1,9,3,2,16,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,16,8] [[2,8,12,0,4,11,10,17,13]]
    (by decide +kernel) (dead_all_cons checkedNode3317 rfl)

private theorem checkedNode3395 :
    Dead 4 [9,14,9,2,18,6,5,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,12,17] [[4,17,4,1,9,3,2,16,8]]
    (by decide +kernel) (dead_all_cons checkedNode3394 rfl)

private theorem checkedNode3396 :
    Dead 1 [1,4,6,0,2,5,16,9,13] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,9,13] []
    (by decide +kernel) rfl

private theorem checkedNode3397 :
    Dead 2 [2,8,12,0,4,11,13,0,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,0,7] [[1,4,6,0,2,5,16,9,13]]
    (by decide +kernel) (dead_all_cons checkedNode3396 rfl)

private theorem checkedNode3398 :
    Dead 3 [4,17,4,1,9,3,7,1,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,1,14] [[2,8,12,0,4,11,13,0,7]]
    (by decide +kernel) (dead_all_cons checkedNode3397 rfl)

private theorem checkedNode3399 :
    Dead 4 [9,14,9,2,18,6,14,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,3,8] [[4,17,4,1,9,3,7,1,14]]
    (by decide +kernel) (dead_all_cons checkedNode3398 rfl)

private theorem checkedNode3400 :
    Dead 4 [9,14,9,2,18,6,14,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,3,17] [[4,17,4,1,9,3,7,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode3325 rfl)

private theorem checkedNode3401 :
    Dead 4 [9,14,9,2,18,6,14,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,12,8] [[4,17,4,1,9,3,7,6,4]]
    (by decide +kernel) (dead_all_cons checkedNode3104 rfl)

private theorem checkedNode3402 :
    Dead 4 [9,14,9,2,18,6,14,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,12,17] [[4,17,4,1,9,3,7,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode3332 rfl)

private theorem checkedNode3403 :
    Dead 4 [9,14,9,2,18,15,5,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,3,8] [[4,17,4,1,9,7,12,11,3]]
    (by decide +kernel) (dead_all_cons checkedNode3336 rfl)

private theorem checkedNode3404 :
    Dead 3 [4,17,4,1,9,7,12,11,8] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,11,8] [[2,8,12,0,4,13,15,15,3]]
    (by decide +kernel) (dead_all_cons checkedNode3339 rfl)

private theorem checkedNode3405 :
    Dead 4 [9,14,9,2,18,15,5,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,3,17] [[4,17,4,1,9,7,12,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode3404 rfl)

private theorem checkedNode3406 :
    Dead 4 [9,14,9,2,18,15,5,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,12,8] [[4,17,4,1,9,7,12,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3342 rfl)

private theorem checkedNode3407 :
    Dead 3 [4,17,4,1,9,7,12,15,18] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,15,18] [[2,8,12,0,4,13,15,17,8]]
    (by decide +kernel) (dead_all_cons checkedNode3345 rfl)

private theorem checkedNode3408 :
    Dead 4 [9,14,9,2,18,15,5,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,12,17] [[4,17,4,1,9,7,12,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode3407 rfl)

private theorem checkedNode3409 :
    Dead 2 [2,8,12,0,4,13,18,0,2] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,0,2] []
    (by decide +kernel) rfl

private theorem checkedNode3410 :
    Dead 3 [4,17,4,1,9,7,17,1,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,1,4] [[2,8,12,0,4,13,18,0,2]]
    (by decide +kernel) (dead_all_cons checkedNode3409 rfl)

private theorem checkedNode3411 :
    Dead 4 [9,14,9,2,18,15,14,3,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,3,8] [[4,17,4,1,9,7,17,1,4]]
    (by decide +kernel) (dead_all_cons checkedNode3410 rfl)

private theorem checkedNode3412 :
    Dead 4 [9,14,9,2,18,15,14,3,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,3,17] [[4,17,4,1,9,7,17,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode3352 rfl)

private theorem checkedNode3413 :
    Dead 4 [9,14,9,2,18,15,14,12,8] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,12,8] [[4,17,4,1,9,7,17,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode3113 rfl)

private theorem checkedNode3414 :
    Dead 4 [9,14,9,2,18,15,14,12,17] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,12,17] [[4,17,4,1,9,7,17,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode3358 rfl)

private theorem checkedNode3415 :
    Dead 5 [10,4,4,12,11,15,11,8,11] = true :=
  dead_succ_of_cover 4 [10,4,4,12,11,15,11,8,11] [[5,2,2,6,5,17,15,3,15],[9,14,9,2,9,6,5,3,8],[9,14,9,2,9,6,5,3,17],[9,14,9,2,9,6,5,12,8],[9,14,9,2,9,6,5,12,17],[9,14,9,2,9,6,14,3,8],[9,14,9,2,9,6,14,3,17],[9,14,9,2,9,6,14,12,8],[9,14,9,2,9,6,14,12,17],[9,14,9,2,18,6,5,3,8],[9,14,9,2,18,6,5,3,17],[9,14,9,2,18,6,5,12,8],[9,14,9,2,18,6,5,12,17],[9,14,9,2,18,6,14,3,8],[9,14,9,2,18,6,14,3,17],[9,14,9,2,18,6,14,12,8],[9,14,9,2,18,6,14,12,17],[9,14,9,2,18,15,5,3,8],[9,14,9,2,18,15,5,3,17],[9,14,9,2,18,15,5,12,8],[9,14,9,2,18,15,5,12,17],[9,14,9,2,18,15,14,3,8],[9,14,9,2,18,15,14,3,17],[9,14,9,2,18,15,14,12,8],[9,14,9,2,18,15,14,12,17]]
    (by decide +kernel) (dead_all_cons checkedNode3201 (dead_all_cons checkedNode3372 (dead_all_cons checkedNode3373 (dead_all_cons checkedNode3374 (dead_all_cons checkedNode3375 (dead_all_cons checkedNode3376 (dead_all_cons checkedNode3384 (dead_all_cons checkedNode3385 (dead_all_cons checkedNode3389 (dead_all_cons checkedNode3390 (dead_all_cons checkedNode3392 (dead_all_cons checkedNode3393 (dead_all_cons checkedNode3395 (dead_all_cons checkedNode3399 (dead_all_cons checkedNode3400 (dead_all_cons checkedNode3401 (dead_all_cons checkedNode3402 (dead_all_cons checkedNode3403 (dead_all_cons checkedNode3405 (dead_all_cons checkedNode3406 (dead_all_cons checkedNode3408 (dead_all_cons checkedNode3411 (dead_all_cons checkedNode3412 (dead_all_cons checkedNode3413 (dead_all_cons checkedNode3414 rfl)))))))))))))))))))))))))

private theorem checkedNode3416 :
    Dead 4 [5,2,2,6,5,17,15,3,16] = true :=
  dead_succ_of_cover 3 [5,2,2,6,5,17,15,3,16] [[2,11,0,13,2,8,17,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode3200 rfl)

private theorem checkedNode3417 :
    Dead 1 [1,4,6,0,1,3,5,10,1] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,10,1] []
    (by decide +kernel) rfl

private theorem checkedNode3418 :
    Dead 2 [2,8,12,0,2,6,11,0,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,0,4] [[1,4,6,0,1,3,5,10,1]]
    (by decide +kernel) (dead_all_cons checkedNode3417 rfl)

private theorem checkedNode3419 :
    Dead 3 [4,17,4,1,4,13,2,1,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,1,9] [[2,8,12,0,2,6,11,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode3418 rfl)

private theorem checkedNode3420 :
    Dead 2 [2,8,9,10,4,6,11,0,4] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,0,4] [[1,4,4,15,1,13,5,0,2]]
    (by decide +kernel) (dead_all_cons checkedNode3119 rfl)

private theorem checkedNode3421 :
    Dead 1 [1,4,4,15,4,3,0,10,4] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,10,4] []
    (by decide +kernel) rfl

private theorem checkedNode3422 :
    Dead 1 [1,4,4,15,4,3,0,10,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,10,9] []
    (by decide +kernel) rfl

private theorem checkedNode3423 :
    Dead 1 [1,4,4,15,9,2,10,9,14] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,9,14] []
    (by decide +kernel) rfl

private theorem checkedNode3424 :
    Dead 2 [2,8,9,10,9,6,1,0,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,0,9] [[1,4,4,15,4,3,0,10,4],[1,4,4,15,4,3,0,10,9],[1,4,4,15,9,2,10,9,14]]
    (by decide +kernel) (dead_all_cons checkedNode3421 (dead_all_cons checkedNode3422 (dead_all_cons checkedNode3423 rfl)))

private theorem checkedNode3425 :
    Dead 1 [1,4,4,15,4,3,0,10,6] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,10,6] []
    (by decide +kernel) rfl

private theorem checkedNode3426 :
    Dead 1 [1,4,4,15,9,2,10,9,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,9,16] []
    (by decide +kernel) rfl

private theorem checkedNode3427 :
    Dead 2 [2,8,9,10,9,6,1,0,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,0,14] [[1,4,4,15,4,3,0,10,6],[1,4,4,15,9,2,10,9,16]]
    (by decide +kernel) (dead_all_cons checkedNode3425 (dead_all_cons checkedNode3426 rfl))

private theorem checkedNode3428 :
    Dead 1 [1,4,7,4,17,2,10,9,14] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,9,14] []
    (by decide +kernel) rfl

private theorem checkedNode3429 :
    Dead 2 [2,8,14,9,14,6,1,0,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,0,9] [[1,4,7,4,17,2,10,9,14]]
    (by decide +kernel) (dead_all_cons checkedNode3428 rfl)

private theorem checkedNode3430 :
    Dead 1 [1,4,7,4,17,2,10,9,16] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,9,16] []
    (by decide +kernel) rfl

private theorem checkedNode3431 :
    Dead 2 [2,8,14,9,14,6,1,0,14] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,0,14] [[1,4,7,4,17,2,10,9,16]]
    (by decide +kernel) (dead_all_cons checkedNode3430 rfl)

private theorem checkedNode3432 :
    Dead 3 [4,17,9,0,9,13,2,1,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,1,9] [[2,8,9,10,4,6,11,0,4],[2,8,9,10,9,6,1,0,9],[2,8,9,10,9,6,1,0,14],[2,8,14,9,14,6,1,0,9],[2,8,14,9,14,6,1,0,14]]
    (by decide +kernel) (dead_all_cons checkedNode3420 (dead_all_cons checkedNode3424 (dead_all_cons checkedNode3427 (dead_all_cons checkedNode3429 (dead_all_cons checkedNode3431 rfl)))))

private theorem checkedNode3433 :
    Dead 4 [9,14,9,2,9,6,5,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,3,9] [[4,17,4,1,4,13,2,1,9],[4,17,4,1,4,13,2,1,14],[4,17,9,0,9,13,2,1,9],[4,17,9,0,9,13,2,1,14],[4,17,9,0,14,12,12,1,4]]
    (by decide +kernel) (dead_all_cons checkedNode3419 (dead_all_cons checkedNode3363 (dead_all_cons checkedNode3432 (dead_all_cons checkedNode3370 (dead_all_cons checkedNode3371 rfl)))))

private theorem checkedNode3434 :
    Dead 1 [1,4,4,15,2,18,2,5,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,5,7] []
    (by decide +kernel) rfl

private theorem checkedNode3435 :
    Dead 2 [2,8,9,10,6,16,5,10,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,10,14] [[1,4,4,15,2,18,2,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode3434 rfl)

private theorem checkedNode3436 :
    Dead 2 [2,8,14,9,16,15,15,10,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,10,4] [[1,4,7,4,18,7,7,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode3224 rfl)

private theorem checkedNode3437 :
    Dead 1 [1,4,7,4,18,7,7,15,4] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,15,4] []
    (by decide +kernel) rfl

private theorem checkedNode3438 :
    Dead 1 [1,4,7,4,18,7,7,15,9] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,15,9] []
    (by decide +kernel) rfl

private theorem checkedNode3439 :
    Dead 2 [2,8,14,9,16,15,15,10,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,10,9] [[1,4,7,4,18,7,7,15,4],[1,4,7,4,18,7,7,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode3437 (dead_all_cons checkedNode3438 rfl))

private theorem checkedNode3440 :
    Dead 3 [4,17,9,0,14,12,12,1,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,1,9] [[2,8,9,10,6,16,5,10,14],[2,8,14,9,16,15,15,10,4],[2,8,14,9,16,15,15,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode3435 (dead_all_cons checkedNode3436 (dead_all_cons checkedNode3439 rfl)))

private theorem checkedNode3441 :
    Dead 4 [9,14,9,2,9,6,5,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,3,18] [[4,17,9,0,14,12,12,1,9]]
    (by decide +kernel) (dead_all_cons checkedNode3440 rfl)

private theorem checkedNode3442 :
    Dead 1 [1,4,6,0,1,3,5,11,9] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,11,9] []
    (by decide +kernel) rfl

private theorem checkedNode3443 :
    Dead 2 [2,8,12,0,2,6,11,2,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,2,9] [[1,4,6,0,1,3,5,11,4],[1,4,6,0,1,3,5,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode3131 (dead_all_cons checkedNode3442 rfl))

private theorem checkedNode3444 :
    Dead 3 [4,17,4,1,4,13,2,6,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,6,9] [[2,8,12,0,2,6,11,2,9],[2,8,12,0,2,6,11,2,14]]
    (by decide +kernel) (dead_all_cons checkedNode3443 (dead_all_cons checkedNode3237 rfl))

private theorem checkedNode3445 :
    Dead 1 [1,4,4,15,1,13,5,1,4] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,1,4] []
    (by decide +kernel) rfl

private theorem checkedNode3446 :
    Dead 2 [2,8,9,10,4,6,11,2,9] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,2,9] [[1,4,4,15,1,13,5,1,4]]
    (by decide +kernel) (dead_all_cons checkedNode3445 rfl)

private theorem checkedNode3447 :
    Dead 3 [4,17,9,0,9,13,2,6,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,6,9] [[2,8,9,10,4,6,11,2,9],[2,8,9,10,4,6,11,2,14],[2,8,9,10,9,6,1,3,4],[2,8,14,9,14,6,1,3,4]]
    (by decide +kernel) (dead_all_cons checkedNode3446 (dead_all_cons checkedNode3240 (dead_all_cons checkedNode3243 (dead_all_cons checkedNode3245 rfl))))

private theorem checkedNode3448 :
    Dead 4 [9,14,9,2,9,6,5,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,12,18] [[4,17,4,1,4,13,2,6,9],[4,17,9,0,9,13,2,6,9]]
    (by decide +kernel) (dead_all_cons checkedNode3444 (dead_all_cons checkedNode3447 rfl))

private theorem checkedNode3449 :
    Dead 2 [2,8,12,0,2,6,13,5,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,5,7] [[1,4,6,0,1,3,6,12,13]]
    (by decide +kernel) (dead_all_cons checkedNode3270 rfl)

private theorem checkedNode3450 :
    Dead 3 [4,17,4,1,4,13,6,11,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,11,14] [[2,8,12,0,2,6,13,5,7]]
    (by decide +kernel) (dead_all_cons checkedNode3449 rfl)

private theorem checkedNode3451 :
    Dead 2 [2,8,9,10,4,6,13,5,7] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,5,7] [[1,4,4,15,1,13,6,2,13]]
    (by decide +kernel) (dead_all_cons checkedNode3256 rfl)

private theorem checkedNode3452 :
    Dead 2 [2,8,9,10,9,6,3,5,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,5,17] [[1,4,4,15,4,3,1,12,18],[1,4,4,15,9,2,11,12,8]]
    (by decide +kernel) (dead_all_cons checkedNode3275 (dead_all_cons checkedNode3276 rfl))

private theorem checkedNode3453 :
    Dead 2 [2,8,14,9,14,6,3,5,17] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,5,17] [[1,4,7,4,17,2,11,12,8]]
    (by decide +kernel) (dead_all_cons checkedNode3278 rfl)

private theorem checkedNode3454 :
    Dead 3 [4,17,9,0,9,13,6,11,14] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,11,14] [[2,8,9,10,4,6,13,5,7],[2,8,9,10,9,6,3,5,17],[2,8,14,9,14,6,3,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode3451 (dead_all_cons checkedNode3452 (dead_all_cons checkedNode3453 rfl)))

private theorem checkedNode3455 :
    Dead 3 [4,17,9,0,14,12,16,11,4] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,11,4] [[2,8,9,10,6,16,7,15,11],[2,8,14,9,16,15,17,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode3265 (dead_all_cons checkedNode3267 rfl))

private theorem checkedNode3456 :
    Dead 1 [1,4,4,15,2,18,3,7,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,3,7,17] []
    (by decide +kernel) rfl

private theorem checkedNode3457 :
    Dead 2 [2,8,9,10,6,16,7,15,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,15,14] [[1,4,4,15,2,18,3,7,17]]
    (by decide +kernel) (dead_all_cons checkedNode3456 rfl)

private theorem checkedNode3458 :
    Dead 2 [2,8,14,9,16,15,17,15,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,15,4] [[1,4,7,4,18,7,8,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode3283 rfl)

private theorem checkedNode3459 :
    Dead 1 [1,4,7,4,18,7,8,17,14] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,17,14] []
    (by decide +kernel) rfl

private theorem checkedNode3460 :
    Dead 2 [2,8,14,9,16,15,17,15,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,15,9] [[1,4,7,4,18,7,8,17,14]]
    (by decide +kernel) (dead_all_cons checkedNode3459 rfl)

private theorem checkedNode3461 :
    Dead 3 [4,17,9,0,14,12,16,11,9] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,11,9] [[2,8,9,10,6,16,7,15,14],[2,8,14,9,16,15,17,15,4],[2,8,14,9,16,15,17,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode3457 (dead_all_cons checkedNode3458 (dead_all_cons checkedNode3460 rfl)))

private theorem checkedNode3462 :
    Dead 4 [9,14,9,2,9,6,14,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,3,9] [[4,17,4,1,4,13,6,11,14],[4,17,9,0,9,13,6,11,14],[4,17,9,0,14,12,16,11,4],[4,17,9,0,14,12,16,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode3450 (dead_all_cons checkedNode3454 (dead_all_cons checkedNode3455 (dead_all_cons checkedNode3461 rfl))))

private theorem checkedNode3463 :
    Dead 4 [9,14,9,2,9,6,14,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,3,18] [[4,17,4,1,4,13,6,11,18],[4,17,9,0,9,13,6,11,18],[4,17,9,0,14,12,16,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode3379 (dead_all_cons checkedNode3382 (dead_all_cons checkedNode3383 rfl)))

private theorem checkedNode3464 :
    Dead 4 [9,14,9,2,9,6,14,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,12,18] [[4,17,4,1,4,13,6,16,8],[4,17,9,0,9,13,6,16,8],[4,17,9,0,14,12,16,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode3386 (dead_all_cons checkedNode3387 (dead_all_cons checkedNode3388 rfl)))

private theorem checkedNode3465 :
    Dead 3 [4,17,4,1,9,3,2,11,14] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,11,14] [[2,8,12,0,4,11,10,15,6]]
    (by decide +kernel) (dead_all_cons checkedNode3308 rfl)

private theorem checkedNode3466 :
    Dead 4 [9,14,9,2,18,6,5,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,3,9] [[4,17,4,1,9,3,2,11,14]]
    (by decide +kernel) (dead_all_cons checkedNode3465 rfl)

private theorem checkedNode3467 :
    Dead 4 [9,14,9,2,18,6,5,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,3,18] [[4,17,4,1,9,3,2,11,18]]
    (by decide +kernel) (dead_all_cons checkedNode3391 rfl)

private theorem checkedNode3468 :
    Dead 4 [9,14,9,2,18,6,5,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,12,18] [[4,17,4,1,9,3,2,16,8]]
    (by decide +kernel) (dead_all_cons checkedNode3394 rfl)

private theorem checkedNode3469 :
    Dead 1 [1,4,6,0,2,5,16,9,11] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,9,11] []
    (by decide +kernel) rfl

private theorem checkedNode3470 :
    Dead 2 [2,8,12,0,4,11,13,0,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,0,4] [[1,4,6,0,2,5,16,9,11]]
    (by decide +kernel) (dead_all_cons checkedNode3469 rfl)

private theorem checkedNode3471 :
    Dead 3 [4,17,4,1,9,3,7,1,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,1,9] [[2,8,12,0,4,11,13,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode3470 rfl)

private theorem checkedNode3472 :
    Dead 4 [9,14,9,2,18,6,14,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,3,9] [[4,17,4,1,9,3,7,1,9],[4,17,4,1,9,3,7,1,14]]
    (by decide +kernel) (dead_all_cons checkedNode3471 (dead_all_cons checkedNode3398 rfl))

private theorem checkedNode3473 :
    Dead 4 [9,14,9,2,18,6,14,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,3,18] []
    (by decide +kernel) rfl

private theorem checkedNode3474 :
    Dead 2 [2,8,12,0,4,11,13,2,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,2,9] [[1,4,6,0,2,5,16,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode3180 rfl)

private theorem checkedNode3475 :
    Dead 3 [4,17,4,1,9,3,7,6,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,6,9] [[2,8,12,0,4,11,13,2,9],[2,8,12,0,4,11,13,2,14]]
    (by decide +kernel) (dead_all_cons checkedNode3474 (dead_all_cons checkedNode3331 rfl))

private theorem checkedNode3476 :
    Dead 4 [9,14,9,2,18,6,14,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,12,18] [[4,17,4,1,9,3,7,6,9]]
    (by decide +kernel) (dead_all_cons checkedNode3475 rfl)

private theorem checkedNode3477 :
    Dead 3 [4,17,4,1,9,7,12,11,4] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,11,4] [[2,8,12,0,4,13,15,15,1]]
    (by decide +kernel) (dead_all_cons checkedNode3335 rfl)

private theorem checkedNode3478 :
    Dead 2 [2,8,12,0,4,13,15,15,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,15,4] [[1,4,6,0,2,6,17,17,1]]
    (by decide +kernel) (dead_all_cons checkedNode3338 rfl)

private theorem checkedNode3479 :
    Dead 1 [1,4,6,0,2,6,17,17,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,17,4] []
    (by decide +kernel) rfl

private theorem checkedNode3480 :
    Dead 1 [1,4,6,0,2,6,17,17,9] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,17,9] []
    (by decide +kernel) rfl

private theorem checkedNode3481 :
    Dead 2 [2,8,12,0,4,13,15,15,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,15,9] [[1,4,6,0,2,6,17,17,4],[1,4,6,0,2,6,17,17,9]]
    (by decide +kernel) (dead_all_cons checkedNode3479 (dead_all_cons checkedNode3480 rfl))

private theorem checkedNode3482 :
    Dead 3 [4,17,4,1,9,7,12,11,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,11,9] [[2,8,12,0,4,13,15,15,4],[2,8,12,0,4,13,15,15,9]]
    (by decide +kernel) (dead_all_cons checkedNode3478 (dead_all_cons checkedNode3481 rfl))

private theorem checkedNode3483 :
    Dead 4 [9,14,9,2,18,15,5,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,3,9] [[4,17,4,1,9,7,12,11,4],[4,17,4,1,9,7,12,11,9]]
    (by decide +kernel) (dead_all_cons checkedNode3477 (dead_all_cons checkedNode3482 rfl))

private theorem checkedNode3484 :
    Dead 4 [9,14,9,2,18,15,5,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,3,18] [[4,17,4,1,9,7,12,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode3404 rfl)

private theorem checkedNode3485 :
    Dead 4 [9,14,9,2,18,15,5,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,12,18] [[4,17,4,1,9,7,12,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode3407 rfl)

private theorem checkedNode3486 :
    Dead 4 [9,14,9,2,18,15,14,3,9] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,3,9] [[4,17,4,1,9,7,17,1,4]]
    (by decide +kernel) (dead_all_cons checkedNode3410 rfl)

private theorem checkedNode3487 :
    Dead 3 [4,17,4,1,9,7,17,1,9] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,1,9] [[2,8,12,0,4,13,18,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode3351 rfl)

private theorem checkedNode3488 :
    Dead 4 [9,14,9,2,18,15,14,3,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,3,18] [[4,17,4,1,9,7,17,1,9]]
    (by decide +kernel) (dead_all_cons checkedNode3487 rfl)

private theorem checkedNode3489 :
    Dead 4 [9,14,9,2,18,15,14,12,18] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,12,18] []
    (by decide +kernel) rfl

private theorem checkedNode3490 :
    Dead 5 [10,4,4,12,11,15,11,8,12] = true :=
  dead_succ_of_cover 4 [10,4,4,12,11,15,11,8,12] [[5,2,2,6,5,17,15,3,16],[9,14,9,2,9,6,5,3,9],[9,14,9,2,9,6,5,3,18],[9,14,9,2,9,6,5,12,18],[9,14,9,2,9,6,14,3,9],[9,14,9,2,9,6,14,3,18],[9,14,9,2,9,6,14,12,18],[9,14,9,2,18,6,5,3,9],[9,14,9,2,18,6,5,3,18],[9,14,9,2,18,6,5,12,18],[9,14,9,2,18,6,14,3,9],[9,14,9,2,18,6,14,3,18],[9,14,9,2,18,6,14,12,18],[9,14,9,2,18,15,5,3,9],[9,14,9,2,18,15,5,3,18],[9,14,9,2,18,15,5,12,18],[9,14,9,2,18,15,14,3,9],[9,14,9,2,18,15,14,3,18],[9,14,9,2,18,15,14,12,18]]
    (by decide +kernel) (dead_all_cons checkedNode3416 (dead_all_cons checkedNode3433 (dead_all_cons checkedNode3441 (dead_all_cons checkedNode3448 (dead_all_cons checkedNode3462 (dead_all_cons checkedNode3463 (dead_all_cons checkedNode3464 (dead_all_cons checkedNode3466 (dead_all_cons checkedNode3467 (dead_all_cons checkedNode3468 (dead_all_cons checkedNode3472 (dead_all_cons checkedNode3473 (dead_all_cons checkedNode3476 (dead_all_cons checkedNode3483 (dead_all_cons checkedNode3484 (dead_all_cons checkedNode3485 (dead_all_cons checkedNode3486 (dead_all_cons checkedNode3488 (dead_all_cons checkedNode3489 rfl)))))))))))))))))))

private theorem checkedNode3491 :
    Dead 2 [1,5,10,6,1,4,8,16,5] = true :=
  dead_succ_of_cover 1 [1,5,10,6,1,4,8,16,5] []
    (by decide +kernel) rfl

private theorem checkedNode3492 :
    Dead 3 [2,11,0,13,2,8,17,12,12] = true :=
  dead_succ_of_cover 2 [2,11,0,13,2,8,17,12,12] [[1,5,10,6,1,4,8,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode3491 rfl)

private theorem checkedNode3493 :
    Dead 4 [5,2,2,6,5,17,15,6,5] = true :=
  dead_succ_of_cover 3 [5,2,2,6,5,17,15,6,5] [[2,11,0,13,2,8,17,12,12]]
    (by decide +kernel) (dead_all_cons checkedNode3492 rfl)

private theorem checkedNode3494 :
    Dead 1 [1,4,6,0,1,3,5,10,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,10,14] []
    (by decide +kernel) rfl

private theorem checkedNode3495 :
    Dead 2 [2,8,12,0,2,6,11,1,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,1,10] [[1,4,6,0,1,3,5,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode3494 rfl)

private theorem checkedNode3496 :
    Dead 3 [4,17,4,1,4,13,2,4,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,4,1] [[2,8,12,0,2,6,11,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode3495 rfl)

private theorem checkedNode3497 :
    Dead 1 [1,4,4,15,1,13,5,0,15] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,0,15] []
    (by decide +kernel) rfl

private theorem checkedNode3498 :
    Dead 2 [2,8,9,10,4,6,11,1,10] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,1,10] [[1,4,4,15,1,13,5,0,15]]
    (by decide +kernel) (dead_all_cons checkedNode3497 rfl)

private theorem checkedNode3499 :
    Dead 1 [1,4,4,15,9,2,10,10,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,10,9] []
    (by decide +kernel) rfl

private theorem checkedNode3500 :
    Dead 2 [2,8,9,10,9,6,1,2,0] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,2,0] [[1,4,4,15,9,2,10,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode3499 rfl)

private theorem checkedNode3501 :
    Dead 1 [1,4,7,4,17,2,10,10,9] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,10,9] []
    (by decide +kernel) rfl

private theorem checkedNode3502 :
    Dead 2 [2,8,14,9,14,6,1,2,0] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,2,0] [[1,4,7,4,17,2,10,10,9]]
    (by decide +kernel) (dead_all_cons checkedNode3501 rfl)

private theorem checkedNode3503 :
    Dead 3 [4,17,9,0,9,13,2,4,1] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,4,1] [[2,8,9,10,4,6,11,1,10],[2,8,9,10,9,6,1,2,0],[2,8,14,9,14,6,1,2,0]]
    (by decide +kernel) (dead_all_cons checkedNode3498 (dead_all_cons checkedNode3500 (dead_all_cons checkedNode3502 rfl)))

private theorem checkedNode3504 :
    Dead 1 [1,4,4,15,2,18,2,5,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,5,17] []
    (by decide +kernel) rfl

private theorem checkedNode3505 :
    Dead 2 [2,8,9,10,6,16,5,11,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,11,15] [[1,4,4,15,2,18,2,5,17]]
    (by decide +kernel) (dead_all_cons checkedNode3504 rfl)

private theorem checkedNode3506 :
    Dead 1 [1,4,7,4,18,7,7,15,12] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,15,12] []
    (by decide +kernel) rfl

private theorem checkedNode3507 :
    Dead 2 [2,8,14,9,16,15,15,11,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,11,5] [[1,4,7,4,18,7,7,15,12]]
    (by decide +kernel) (dead_all_cons checkedNode3506 rfl)

private theorem checkedNode3508 :
    Dead 3 [4,17,9,0,14,12,12,3,11] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,3,11] [[2,8,9,10,6,16,5,11,15],[2,8,14,9,16,15,15,11,5]]
    (by decide +kernel) (dead_all_cons checkedNode3505 (dead_all_cons checkedNode3507 rfl))

private theorem checkedNode3509 :
    Dead 4 [9,14,9,2,9,6,5,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,8,2] [[4,17,4,1,4,13,2,4,1],[4,17,9,0,9,13,2,4,1],[4,17,9,0,14,12,12,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode3496 (dead_all_cons checkedNode3503 (dead_all_cons checkedNode3508 rfl)))

private theorem checkedNode3510 :
    Dead 1 [1,4,6,0,1,3,5,10,15] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,10,15] []
    (by decide +kernel) rfl

private theorem checkedNode3511 :
    Dead 2 [2,8,12,0,2,6,11,1,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,1,12] [[1,4,6,0,1,3,5,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode3510 rfl)

private theorem checkedNode3512 :
    Dead 3 [4,17,4,1,4,13,2,4,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,4,5] [[2,8,12,0,2,6,11,1,12]]
    (by decide +kernel) (dead_all_cons checkedNode3511 rfl)

private theorem checkedNode3513 :
    Dead 1 [1,4,4,15,1,13,5,0,16] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,0,16] []
    (by decide +kernel) rfl

private theorem checkedNode3514 :
    Dead 2 [2,8,9,10,4,6,11,1,12] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,1,12] [[1,4,4,15,1,13,5,0,16]]
    (by decide +kernel) (dead_all_cons checkedNode3513 rfl)

private theorem checkedNode3515 :
    Dead 1 [1,4,4,15,4,3,0,11,0] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,11,0] []
    (by decide +kernel) rfl

private theorem checkedNode3516 :
    Dead 1 [1,4,4,15,9,2,10,10,10] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,10,10] []
    (by decide +kernel) rfl

private theorem checkedNode3517 :
    Dead 2 [2,8,9,10,9,6,1,2,2] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,2,2] [[1,4,4,15,4,3,0,11,0],[1,4,4,15,9,2,10,10,10]]
    (by decide +kernel) (dead_all_cons checkedNode3515 (dead_all_cons checkedNode3516 rfl))

private theorem checkedNode3518 :
    Dead 1 [1,4,7,4,17,2,10,10,10] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,10,10] []
    (by decide +kernel) rfl

private theorem checkedNode3519 :
    Dead 2 [2,8,14,9,14,6,1,2,2] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,2,2] [[1,4,7,4,17,2,10,10,10]]
    (by decide +kernel) (dead_all_cons checkedNode3518 rfl)

private theorem checkedNode3520 :
    Dead 3 [4,17,9,0,9,13,2,4,5] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,4,5] [[2,8,9,10,4,6,11,1,12],[2,8,9,10,9,6,1,2,2],[2,8,14,9,14,6,1,2,2]]
    (by decide +kernel) (dead_all_cons checkedNode3514 (dead_all_cons checkedNode3517 (dead_all_cons checkedNode3519 rfl)))

private theorem checkedNode3521 :
    Dead 1 [1,4,4,15,2,18,2,5,18] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,5,18] []
    (by decide +kernel) rfl

private theorem checkedNode3522 :
    Dead 2 [2,8,9,10,6,16,5,11,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,11,17] [[1,4,4,15,2,18,2,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode3521 rfl)

private theorem checkedNode3523 :
    Dead 1 [1,4,7,4,18,7,7,15,13] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,15,13] []
    (by decide +kernel) rfl

private theorem checkedNode3524 :
    Dead 2 [2,8,14,9,16,15,15,11,7] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,11,7] [[1,4,7,4,18,7,7,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3523 rfl)

private theorem checkedNode3525 :
    Dead 3 [4,17,9,0,14,12,12,3,15] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,3,15] [[2,8,9,10,6,16,5,11,17],[2,8,14,9,16,15,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode3522 (dead_all_cons checkedNode3524 rfl))

private theorem checkedNode3526 :
    Dead 4 [9,14,9,2,9,6,5,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,8,11] [[4,17,4,1,4,13,2,4,5],[4,17,9,0,9,13,2,4,5],[4,17,9,0,14,12,12,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode3512 (dead_all_cons checkedNode3520 (dead_all_cons checkedNode3525 rfl)))

private theorem checkedNode3527 :
    Dead 1 [1,4,6,0,1,3,5,11,17] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,11,17] []
    (by decide +kernel) rfl

private theorem checkedNode3528 :
    Dead 2 [2,8,12,0,2,6,11,3,15] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,3,15] [[1,4,6,0,1,3,5,11,17]]
    (by decide +kernel) (dead_all_cons checkedNode3527 rfl)

private theorem checkedNode3529 :
    Dead 3 [4,17,4,1,4,13,2,8,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,8,11] [[2,8,12,0,2,6,11,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode3528 rfl)

private theorem checkedNode3530 :
    Dead 1 [1,4,4,15,1,13,5,1,17] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,1,17] []
    (by decide +kernel) rfl

private theorem checkedNode3531 :
    Dead 2 [2,8,9,10,4,6,11,3,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,3,15] [[1,4,4,15,1,13,5,1,17]]
    (by decide +kernel) (dead_all_cons checkedNode3530 rfl)

private theorem checkedNode3532 :
    Dead 1 [1,4,4,15,4,3,0,12,2] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,12,2] []
    (by decide +kernel) rfl

private theorem checkedNode3533 :
    Dead 1 [1,4,4,15,9,2,10,11,12] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,11,12] []
    (by decide +kernel) rfl

private theorem checkedNode3534 :
    Dead 2 [2,8,9,10,9,6,1,4,5] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,4,5] [[1,4,4,15,4,3,0,12,2],[1,4,4,15,9,2,10,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode3532 (dead_all_cons checkedNode3533 rfl))

private theorem checkedNode3535 :
    Dead 1 [1,4,7,4,17,2,10,11,12] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,11,12] []
    (by decide +kernel) rfl

private theorem checkedNode3536 :
    Dead 2 [2,8,14,9,14,6,1,4,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,4,5] [[1,4,7,4,17,2,10,11,12]]
    (by decide +kernel) (dead_all_cons checkedNode3535 rfl)

private theorem checkedNode3537 :
    Dead 3 [4,17,9,0,9,13,2,8,11] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,8,11] [[2,8,9,10,4,6,11,3,15],[2,8,9,10,9,6,1,4,5],[2,8,14,9,14,6,1,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode3531 (dead_all_cons checkedNode3534 (dead_all_cons checkedNode3536 rfl)))

private theorem checkedNode3538 :
    Dead 1 [1,4,4,15,2,18,2,7,0] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,7,0] []
    (by decide +kernel) rfl

private theorem checkedNode3539 :
    Dead 2 [2,8,9,10,6,16,5,14,0] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,14,0] [[1,4,4,15,2,18,2,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode3538 rfl)

private theorem checkedNode3540 :
    Dead 1 [1,4,7,4,18,7,7,16,14] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,16,14] []
    (by decide +kernel) rfl

private theorem checkedNode3541 :
    Dead 2 [2,8,14,9,16,15,15,13,10] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,13,10] [[1,4,7,4,18,7,7,16,14]]
    (by decide +kernel) (dead_all_cons checkedNode3540 rfl)

private theorem checkedNode3542 :
    Dead 3 [4,17,9,0,14,12,12,8,1] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,8,1] [[2,8,9,10,6,16,5,14,0],[2,8,14,9,16,15,15,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode3539 (dead_all_cons checkedNode3541 rfl))

private theorem checkedNode3543 :
    Dead 4 [9,14,9,2,9,6,5,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,17,2] [[4,17,4,1,4,13,2,8,11],[4,17,9,0,9,13,2,8,11],[4,17,9,0,14,12,12,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode3529 (dead_all_cons checkedNode3537 (dead_all_cons checkedNode3542 rfl)))

private theorem checkedNode3544 :
    Dead 1 [1,4,6,0,1,3,5,11,18] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,11,18] []
    (by decide +kernel) rfl

private theorem checkedNode3545 :
    Dead 2 [2,8,12,0,2,6,11,3,17] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,3,17] [[1,4,6,0,1,3,5,11,18]]
    (by decide +kernel) (dead_all_cons checkedNode3544 rfl)

private theorem checkedNode3546 :
    Dead 3 [4,17,4,1,4,13,2,8,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,8,15] [[2,8,12,0,2,6,11,3,17]]
    (by decide +kernel) (dead_all_cons checkedNode3545 rfl)

private theorem checkedNode3547 :
    Dead 1 [1,4,4,15,1,13,5,1,18] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,5,1,18] []
    (by decide +kernel) rfl

private theorem checkedNode3548 :
    Dead 2 [2,8,9,10,4,6,11,3,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,3,17] [[1,4,4,15,1,13,5,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode3547 rfl)

private theorem checkedNode3549 :
    Dead 1 [1,4,4,15,4,3,0,12,3] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,12,3] []
    (by decide +kernel) rfl

private theorem checkedNode3550 :
    Dead 1 [1,4,4,15,9,2,10,11,13] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,11,13] []
    (by decide +kernel) rfl

private theorem checkedNode3551 :
    Dead 2 [2,8,9,10,9,6,1,4,7] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,4,7] [[1,4,4,15,4,3,0,12,3],[1,4,4,15,9,2,10,11,13]]
    (by decide +kernel) (dead_all_cons checkedNode3549 (dead_all_cons checkedNode3550 rfl))

private theorem checkedNode3552 :
    Dead 1 [1,4,7,4,17,2,10,11,13] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,11,13] []
    (by decide +kernel) rfl

private theorem checkedNode3553 :
    Dead 2 [2,8,14,9,14,6,1,4,7] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,4,7] [[1,4,7,4,17,2,10,11,13]]
    (by decide +kernel) (dead_all_cons checkedNode3552 rfl)

private theorem checkedNode3554 :
    Dead 3 [4,17,9,0,9,13,2,8,15] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,8,15] [[2,8,9,10,4,6,11,3,17],[2,8,9,10,9,6,1,4,7],[2,8,14,9,14,6,1,4,7]]
    (by decide +kernel) (dead_all_cons checkedNode3548 (dead_all_cons checkedNode3551 (dead_all_cons checkedNode3553 rfl)))

private theorem checkedNode3555 :
    Dead 1 [1,4,4,15,2,18,2,7,1] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,2,7,1] []
    (by decide +kernel) rfl

private theorem checkedNode3556 :
    Dead 2 [2,8,9,10,6,16,5,14,2] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,5,14,2] [[1,4,4,15,2,18,2,7,1]]
    (by decide +kernel) (dead_all_cons checkedNode3555 rfl)

private theorem checkedNode3557 :
    Dead 1 [1,4,7,4,18,7,7,16,15] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,7,16,15] []
    (by decide +kernel) rfl

private theorem checkedNode3558 :
    Dead 2 [2,8,14,9,16,15,15,13,12] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,15,13,12] [[1,4,7,4,18,7,7,16,15]]
    (by decide +kernel) (dead_all_cons checkedNode3557 rfl)

private theorem checkedNode3559 :
    Dead 3 [4,17,9,0,14,12,12,8,5] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,8,5] [[2,8,9,10,6,16,5,14,2],[2,8,14,9,16,15,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode3556 (dead_all_cons checkedNode3558 rfl))

private theorem checkedNode3560 :
    Dead 4 [9,14,9,2,9,6,5,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,17,11] [[4,17,4,1,4,13,2,8,15],[4,17,9,0,9,13,2,8,15],[4,17,9,0,14,12,12,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode3546 (dead_all_cons checkedNode3554 (dead_all_cons checkedNode3559 rfl)))

private theorem checkedNode3561 :
    Dead 1 [1,4,6,0,1,3,6,13,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,13,4] []
    (by decide +kernel) rfl

private theorem checkedNode3562 :
    Dead 2 [2,8,12,0,2,6,13,6,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,6,10] [[1,4,6,0,1,3,6,13,4]]
    (by decide +kernel) (dead_all_cons checkedNode3561 rfl)

private theorem checkedNode3563 :
    Dead 3 [4,17,4,1,4,13,6,14,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,14,0] [[2,8,12,0,2,6,13,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode3562 rfl)

private theorem checkedNode3564 :
    Dead 1 [1,4,4,15,1,13,6,3,5] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,3,5] []
    (by decide +kernel) rfl

private theorem checkedNode3565 :
    Dead 2 [2,8,9,10,4,6,13,6,10] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,6,10] [[1,4,4,15,1,13,6,3,5]]
    (by decide +kernel) (dead_all_cons checkedNode3564 rfl)

private theorem checkedNode3566 :
    Dead 1 [1,4,4,15,4,3,1,13,9] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,13,9] []
    (by decide +kernel) rfl

private theorem checkedNode3567 :
    Dead 2 [2,8,9,10,9,6,3,7,0] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,7,0] [[1,4,4,15,4,3,1,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode3566 rfl)

private theorem checkedNode3568 :
    Dead 2 [2,8,14,9,14,6,3,7,0] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,7,0] []
    (by decide +kernel) rfl

private theorem checkedNode3569 :
    Dead 3 [4,17,9,0,9,13,6,14,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,14,0] [[2,8,9,10,4,6,13,6,10],[2,8,9,10,9,6,3,7,0],[2,8,14,9,14,6,3,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode3565 (dead_all_cons checkedNode3567 (dead_all_cons checkedNode3568 rfl)))

private theorem checkedNode3570 :
    Dead 1 [1,4,4,15,2,18,3,8,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,3,8,7] []
    (by decide +kernel) rfl

private theorem checkedNode3571 :
    Dead 2 [2,8,9,10,6,16,7,16,14] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,16,14] [[1,4,4,15,2,18,3,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode3570 rfl)

private theorem checkedNode3572 :
    Dead 1 [1,4,7,4,18,7,8,18,1] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,18,1] []
    (by decide +kernel) rfl

private theorem checkedNode3573 :
    Dead 2 [2,8,14,9,16,15,17,16,4] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,16,4] [[1,4,7,4,18,7,8,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode3572 rfl)

private theorem checkedNode3574 :
    Dead 3 [4,17,9,0,14,12,16,13,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,13,10] [[2,8,9,10,6,16,7,16,14],[2,8,14,9,16,15,17,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode3571 (dead_all_cons checkedNode3573 rfl))

private theorem checkedNode3575 :
    Dead 4 [9,14,9,2,9,6,14,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,8,2] [[4,17,4,1,4,13,6,14,0],[4,17,9,0,9,13,6,14,0],[4,17,9,0,14,12,16,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode3563 (dead_all_cons checkedNode3569 (dead_all_cons checkedNode3574 rfl)))

private theorem checkedNode3576 :
    Dead 1 [1,4,6,0,1,3,6,13,5] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,13,5] []
    (by decide +kernel) rfl

private theorem checkedNode3577 :
    Dead 2 [2,8,12,0,2,6,13,6,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,6,12] [[1,4,6,0,1,3,6,13,5]]
    (by decide +kernel) (dead_all_cons checkedNode3576 rfl)

private theorem checkedNode3578 :
    Dead 3 [4,17,4,1,4,13,6,14,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,14,5] [[2,8,12,0,2,6,13,6,12]]
    (by decide +kernel) (dead_all_cons checkedNode3577 rfl)

private theorem checkedNode3579 :
    Dead 1 [1,4,4,15,1,13,6,3,6] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,3,6] []
    (by decide +kernel) rfl

private theorem checkedNode3580 :
    Dead 2 [2,8,9,10,4,6,13,6,12] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,6,12] [[1,4,4,15,1,13,6,3,6]]
    (by decide +kernel) (dead_all_cons checkedNode3579 rfl)

private theorem checkedNode3581 :
    Dead 1 [1,4,4,15,4,3,1,13,10] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,13,10] []
    (by decide +kernel) rfl

private theorem checkedNode3582 :
    Dead 1 [1,4,4,15,9,2,11,13,0] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,13,0] []
    (by decide +kernel) rfl

private theorem checkedNode3583 :
    Dead 2 [2,8,9,10,9,6,3,7,2] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,7,2] [[1,4,4,15,4,3,1,13,10],[1,4,4,15,9,2,11,13,0]]
    (by decide +kernel) (dead_all_cons checkedNode3581 (dead_all_cons checkedNode3582 rfl))

private theorem checkedNode3584 :
    Dead 1 [1,4,7,4,17,2,11,13,0] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,13,0] []
    (by decide +kernel) rfl

private theorem checkedNode3585 :
    Dead 2 [2,8,14,9,14,6,3,7,2] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,7,2] [[1,4,7,4,17,2,11,13,0]]
    (by decide +kernel) (dead_all_cons checkedNode3584 rfl)

private theorem checkedNode3586 :
    Dead 3 [4,17,9,0,9,13,6,14,5] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,14,5] [[2,8,9,10,4,6,13,6,12],[2,8,9,10,9,6,3,7,2],[2,8,14,9,14,6,3,7,2]]
    (by decide +kernel) (dead_all_cons checkedNode3580 (dead_all_cons checkedNode3583 (dead_all_cons checkedNode3585 rfl)))

private theorem checkedNode3587 :
    Dead 1 [1,4,4,15,2,18,3,8,8] = true :=
  dead_succ_of_cover 0 [1,4,4,15,2,18,3,8,8] []
    (by decide +kernel) rfl

private theorem checkedNode3588 :
    Dead 2 [2,8,9,10,6,16,7,16,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,16,17] [[1,4,4,15,2,18,3,8,8]]
    (by decide +kernel) (dead_all_cons checkedNode3587 rfl)

private theorem checkedNode3589 :
    Dead 1 [1,4,7,4,18,7,8,18,3] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,18,3] []
    (by decide +kernel) rfl

private theorem checkedNode3590 :
    Dead 2 [2,8,14,9,16,15,17,16,7] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,16,7] [[1,4,7,4,18,7,8,18,3]]
    (by decide +kernel) (dead_all_cons checkedNode3589 rfl)

private theorem checkedNode3591 :
    Dead 3 [4,17,9,0,14,12,16,13,15] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,13,15] [[2,8,9,10,6,16,7,16,17],[2,8,14,9,16,15,17,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode3588 (dead_all_cons checkedNode3590 rfl))

private theorem checkedNode3592 :
    Dead 4 [9,14,9,2,9,6,14,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,8,11] [[4,17,4,1,4,13,6,14,5],[4,17,9,0,9,13,6,14,5],[4,17,9,0,14,12,16,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode3578 (dead_all_cons checkedNode3586 (dead_all_cons checkedNode3591 rfl)))

private theorem checkedNode3593 :
    Dead 1 [1,4,6,0,1,3,6,14,7] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,14,7] []
    (by decide +kernel) rfl

private theorem checkedNode3594 :
    Dead 2 [2,8,12,0,2,6,13,8,15] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,8,15] [[1,4,6,0,1,3,6,14,7]]
    (by decide +kernel) (dead_all_cons checkedNode3593 rfl)

private theorem checkedNode3595 :
    Dead 3 [4,17,4,1,4,13,6,18,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,18,10] [[2,8,12,0,2,6,13,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode3594 rfl)

private theorem checkedNode3596 :
    Dead 1 [1,4,4,15,1,13,6,4,7] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,4,7] []
    (by decide +kernel) rfl

private theorem checkedNode3597 :
    Dead 2 [2,8,9,10,4,6,13,8,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,8,15] [[1,4,4,15,1,13,6,4,7]]
    (by decide +kernel) (dead_all_cons checkedNode3596 rfl)

private theorem checkedNode3598 :
    Dead 1 [1,4,4,15,4,3,1,9,12] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,9,12] []
    (by decide +kernel) rfl

private theorem checkedNode3599 :
    Dead 1 [1,4,4,15,4,3,1,14,12] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,14,12] []
    (by decide +kernel) rfl

private theorem checkedNode3600 :
    Dead 1 [1,4,4,15,9,2,11,14,2] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,14,2] []
    (by decide +kernel) rfl

private theorem checkedNode3601 :
    Dead 2 [2,8,9,10,9,6,3,9,5] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,9,5] [[1,4,4,15,4,3,1,9,12],[1,4,4,15,4,3,1,14,12],[1,4,4,15,9,2,11,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode3598 (dead_all_cons checkedNode3599 (dead_all_cons checkedNode3600 rfl)))

private theorem checkedNode3602 :
    Dead 1 [1,4,7,4,17,2,11,14,2] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,14,2] []
    (by decide +kernel) rfl

private theorem checkedNode3603 :
    Dead 2 [2,8,14,9,14,6,3,9,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,9,5] [[1,4,7,4,17,2,11,14,2]]
    (by decide +kernel) (dead_all_cons checkedNode3602 rfl)

private theorem checkedNode3604 :
    Dead 3 [4,17,9,0,9,13,6,18,10] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,18,10] [[2,8,9,10,4,6,13,8,15],[2,8,9,10,9,6,3,9,5],[2,8,14,9,14,6,3,9,5]]
    (by decide +kernel) (dead_all_cons checkedNode3597 (dead_all_cons checkedNode3601 (dead_all_cons checkedNode3603 rfl)))

private theorem checkedNode3605 :
    Dead 2 [2,8,14,9,16,15,17,18,9] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,18,9] []
    (by decide +kernel) rfl

private theorem checkedNode3606 :
    Dead 3 [4,17,9,0,14,12,16,18,0] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,18,0] [[2,8,14,9,16,15,17,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode3605 rfl)

private theorem checkedNode3607 :
    Dead 4 [9,14,9,2,9,6,14,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,17,2] [[4,17,4,1,4,13,6,18,10],[4,17,9,0,9,13,6,18,10],[4,17,9,0,14,12,16,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode3595 (dead_all_cons checkedNode3604 (dead_all_cons checkedNode3606 rfl)))

private theorem checkedNode3608 :
    Dead 1 [1,4,6,0,1,3,6,14,8] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,6,14,8] []
    (by decide +kernel) rfl

private theorem checkedNode3609 :
    Dead 2 [2,8,12,0,2,6,13,8,17] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,13,8,17] [[1,4,6,0,1,3,6,14,8]]
    (by decide +kernel) (dead_all_cons checkedNode3608 rfl)

private theorem checkedNode3610 :
    Dead 3 [4,17,4,1,4,13,6,18,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,18,15] [[2,8,12,0,2,6,13,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode3609 rfl)

private theorem checkedNode3611 :
    Dead 1 [1,4,4,15,1,13,6,4,8] = true :=
  dead_succ_of_cover 0 [1,4,4,15,1,13,6,4,8] []
    (by decide +kernel) rfl

private theorem checkedNode3612 :
    Dead 2 [2,8,9,10,4,6,13,8,17] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,13,8,17] [[1,4,4,15,1,13,6,4,8]]
    (by decide +kernel) (dead_all_cons checkedNode3611 rfl)

private theorem checkedNode3613 :
    Dead 1 [1,4,4,15,4,3,1,9,13] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,9,13] []
    (by decide +kernel) rfl

private theorem checkedNode3614 :
    Dead 1 [1,4,4,15,4,3,1,14,13] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,1,14,13] []
    (by decide +kernel) rfl

private theorem checkedNode3615 :
    Dead 1 [1,4,4,15,9,2,11,14,3] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,11,14,3] []
    (by decide +kernel) rfl

private theorem checkedNode3616 :
    Dead 2 [2,8,9,10,9,6,3,9,7] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,3,9,7] [[1,4,4,15,4,3,1,9,13],[1,4,4,15,4,3,1,14,13],[1,4,4,15,9,2,11,14,3]]
    (by decide +kernel) (dead_all_cons checkedNode3613 (dead_all_cons checkedNode3614 (dead_all_cons checkedNode3615 rfl)))

private theorem checkedNode3617 :
    Dead 1 [1,4,7,4,17,2,11,14,3] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,11,14,3] []
    (by decide +kernel) rfl

private theorem checkedNode3618 :
    Dead 2 [2,8,14,9,14,6,3,9,7] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,3,9,7] [[1,4,7,4,17,2,11,14,3]]
    (by decide +kernel) (dead_all_cons checkedNode3617 rfl)

private theorem checkedNode3619 :
    Dead 3 [4,17,9,0,9,13,6,18,15] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,18,15] [[2,8,9,10,4,6,13,8,17],[2,8,9,10,9,6,3,9,7],[2,8,14,9,14,6,3,9,7]]
    (by decide +kernel) (dead_all_cons checkedNode3612 (dead_all_cons checkedNode3616 (dead_all_cons checkedNode3618 rfl)))

private theorem checkedNode3620 :
    Dead 2 [2,8,14,9,16,15,17,18,12] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,18,12] []
    (by decide +kernel) rfl

private theorem checkedNode3621 :
    Dead 3 [4,17,9,0,14,12,16,18,5] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,18,5] [[2,8,14,9,16,15,17,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode3620 rfl)

private theorem checkedNode3622 :
    Dead 4 [9,14,9,2,9,6,14,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,17,11] [[4,17,4,1,4,13,6,18,15],[4,17,9,0,9,13,6,18,15],[4,17,9,0,14,12,16,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode3610 (dead_all_cons checkedNode3619 (dead_all_cons checkedNode3621 rfl)))

private theorem checkedNode3623 :
    Dead 1 [1,4,6,0,2,5,15,7,9] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,7,9] []
    (by decide +kernel) rfl

private theorem checkedNode3624 :
    Dead 1 [1,4,6,0,2,5,15,7,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,7,14] []
    (by decide +kernel) rfl

private theorem checkedNode3625 :
    Dead 2 [2,8,12,0,4,11,10,16,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,16,9] [[1,4,6,0,2,5,15,7,9],[1,4,6,0,2,5,15,7,14]]
    (by decide +kernel) (dead_all_cons checkedNode3623 (dead_all_cons checkedNode3624 rfl))

private theorem checkedNode3626 :
    Dead 3 [4,17,4,1,9,3,2,14,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,14,0] [[2,8,12,0,4,11,10,16,9]]
    (by decide +kernel) (dead_all_cons checkedNode3625 rfl)

private theorem checkedNode3627 :
    Dead 4 [9,14,9,2,18,6,5,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,8,2] [[4,17,4,1,9,3,2,14,0]]
    (by decide +kernel) (dead_all_cons checkedNode3626 rfl)

private theorem checkedNode3628 :
    Dead 1 [1,4,6,0,2,5,15,7,16] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,7,16] []
    (by decide +kernel) rfl

private theorem checkedNode3629 :
    Dead 2 [2,8,12,0,4,11,10,16,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,16,12] [[1,4,6,0,2,5,15,7,16]]
    (by decide +kernel) (dead_all_cons checkedNode3628 rfl)

private theorem checkedNode3630 :
    Dead 3 [4,17,4,1,9,3,2,14,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,14,5] [[2,8,12,0,4,11,10,16,12]]
    (by decide +kernel) (dead_all_cons checkedNode3629 rfl)

private theorem checkedNode3631 :
    Dead 4 [9,14,9,2,18,6,5,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,8,11] [[4,17,4,1,9,3,2,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode3630 rfl)

private theorem checkedNode3632 :
    Dead 1 [1,4,6,0,2,5,15,8,17] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,8,17] []
    (by decide +kernel) rfl

private theorem checkedNode3633 :
    Dead 2 [2,8,12,0,4,11,10,18,14] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,18,14] [[1,4,6,0,2,5,15,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode3632 rfl)

private theorem checkedNode3634 :
    Dead 3 [4,17,4,1,9,3,2,18,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,18,10] [[2,8,12,0,4,11,10,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode3633 rfl)

private theorem checkedNode3635 :
    Dead 4 [9,14,9,2,18,6,5,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,17,2] [[4,17,4,1,9,3,2,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode3634 rfl)

private theorem checkedNode3636 :
    Dead 1 [1,4,6,0,2,5,15,8,18] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,8,18] []
    (by decide +kernel) rfl

private theorem checkedNode3637 :
    Dead 2 [2,8,12,0,4,11,10,18,17] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,18,17] [[1,4,6,0,2,5,15,8,18]]
    (by decide +kernel) (dead_all_cons checkedNode3636 rfl)

private theorem checkedNode3638 :
    Dead 3 [4,17,4,1,9,3,2,18,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,18,15] [[2,8,12,0,4,11,10,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode3637 rfl)

private theorem checkedNode3639 :
    Dead 4 [9,14,9,2,18,6,5,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,17,11] [[4,17,4,1,9,3,2,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode3638 rfl)

private theorem checkedNode3640 :
    Dead 1 [1,4,6,0,2,5,16,10,4] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,10,4] []
    (by decide +kernel) rfl

private theorem checkedNode3641 :
    Dead 2 [2,8,12,0,4,11,13,1,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,1,10] [[1,4,6,0,2,5,16,10,4]]
    (by decide +kernel) (dead_all_cons checkedNode3640 rfl)

private theorem checkedNode3642 :
    Dead 3 [4,17,4,1,9,3,7,4,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,4,1] [[2,8,12,0,4,11,13,1,10]]
    (by decide +kernel) (dead_all_cons checkedNode3641 rfl)

private theorem checkedNode3643 :
    Dead 4 [9,14,9,2,18,6,14,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,8,2] [[4,17,4,1,9,3,7,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode3642 rfl)

private theorem checkedNode3644 :
    Dead 1 [1,4,6,0,2,5,16,10,5] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,10,5] []
    (by decide +kernel) rfl

private theorem checkedNode3645 :
    Dead 2 [2,8,12,0,4,11,13,1,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,1,12] [[1,4,6,0,2,5,16,10,5]]
    (by decide +kernel) (dead_all_cons checkedNode3644 rfl)

private theorem checkedNode3646 :
    Dead 3 [4,17,4,1,9,3,7,4,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,4,5] [[2,8,12,0,4,11,13,1,12]]
    (by decide +kernel) (dead_all_cons checkedNode3645 rfl)

private theorem checkedNode3647 :
    Dead 4 [9,14,9,2,18,6,14,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,8,11] [[4,17,4,1,9,3,7,4,5]]
    (by decide +kernel) (dead_all_cons checkedNode3646 rfl)

private theorem checkedNode3648 :
    Dead 1 [1,4,6,0,2,5,16,11,7] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,11,7] []
    (by decide +kernel) rfl

private theorem checkedNode3649 :
    Dead 2 [2,8,12,0,4,11,13,3,15] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,3,15] [[1,4,6,0,2,5,16,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode3648 rfl)

private theorem checkedNode3650 :
    Dead 3 [4,17,4,1,9,3,7,8,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,8,11] [[2,8,12,0,4,11,13,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode3649 rfl)

private theorem checkedNode3651 :
    Dead 4 [9,14,9,2,18,6,14,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,17,2] [[4,17,4,1,9,3,7,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode3650 rfl)

private theorem checkedNode3652 :
    Dead 1 [1,4,6,0,2,5,16,11,8] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,11,8] []
    (by decide +kernel) rfl

private theorem checkedNode3653 :
    Dead 2 [2,8,12,0,4,11,13,3,17] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,3,17] [[1,4,6,0,2,5,16,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode3652 rfl)

private theorem checkedNode3654 :
    Dead 3 [4,17,4,1,9,3,7,8,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,8,15] [[2,8,12,0,4,11,13,3,17]]
    (by decide +kernel) (dead_all_cons checkedNode3653 rfl)

private theorem checkedNode3655 :
    Dead 4 [9,14,9,2,18,6,14,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,17,11] [[4,17,4,1,9,3,7,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode3654 rfl)

private theorem checkedNode3656 :
    Dead 1 [1,4,6,0,2,6,17,17,11] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,17,11] []
    (by decide +kernel) rfl

private theorem checkedNode3657 :
    Dead 2 [2,8,12,0,4,13,15,16,4] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,16,4] [[1,4,6,0,2,6,17,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode3656 rfl)

private theorem checkedNode3658 :
    Dead 3 [4,17,4,1,9,7,12,13,10] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,13,10] [[2,8,12,0,4,13,15,16,4]]
    (by decide +kernel) (dead_all_cons checkedNode3657 rfl)

private theorem checkedNode3659 :
    Dead 4 [9,14,9,2,18,15,5,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,8,2] [[4,17,4,1,9,7,12,13,10]]
    (by decide +kernel) (dead_all_cons checkedNode3658 rfl)

private theorem checkedNode3660 :
    Dead 1 [1,4,6,0,2,6,17,17,13] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,17,13] []
    (by decide +kernel) rfl

private theorem checkedNode3661 :
    Dead 2 [2,8,12,0,4,13,15,16,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,16,7] [[1,4,6,0,2,6,17,17,13]]
    (by decide +kernel) (dead_all_cons checkedNode3660 rfl)

private theorem checkedNode3662 :
    Dead 3 [4,17,4,1,9,7,12,13,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,13,15] [[2,8,12,0,4,13,15,16,7]]
    (by decide +kernel) (dead_all_cons checkedNode3661 rfl)

private theorem checkedNode3663 :
    Dead 4 [9,14,9,2,18,15,5,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,8,11] [[4,17,4,1,9,7,12,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode3662 rfl)

private theorem checkedNode3664 :
    Dead 1 [1,4,6,0,2,6,17,18,14] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,18,14] []
    (by decide +kernel) rfl

private theorem checkedNode3665 :
    Dead 2 [2,8,12,0,4,13,15,18,9] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,18,9] [[1,4,6,0,2,6,17,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode3664 rfl)

private theorem checkedNode3666 :
    Dead 3 [4,17,4,1,9,7,12,18,0] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,18,0] [[2,8,12,0,4,13,15,18,9]]
    (by decide +kernel) (dead_all_cons checkedNode3665 rfl)

private theorem checkedNode3667 :
    Dead 4 [9,14,9,2,18,15,5,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,17,2] [[4,17,4,1,9,7,12,18,0]]
    (by decide +kernel) (dead_all_cons checkedNode3666 rfl)

private theorem checkedNode3668 :
    Dead 1 [1,4,6,0,2,6,17,18,15] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,18,15] []
    (by decide +kernel) rfl

private theorem checkedNode3669 :
    Dead 2 [2,8,12,0,4,13,15,18,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,18,12] [[1,4,6,0,2,6,17,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode3668 rfl)

private theorem checkedNode3670 :
    Dead 3 [4,17,4,1,9,7,12,18,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,18,5] [[2,8,12,0,4,13,15,18,12]]
    (by decide +kernel) (dead_all_cons checkedNode3669 rfl)

private theorem checkedNode3671 :
    Dead 4 [9,14,9,2,18,15,5,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,17,11] [[4,17,4,1,9,7,12,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode3670 rfl)

private theorem checkedNode3672 :
    Dead 2 [2,8,12,0,4,13,18,1,5] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,1,5] []
    (by decide +kernel) rfl

private theorem checkedNode3673 :
    Dead 3 [4,17,4,1,9,7,17,3,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,3,11] [[2,8,12,0,4,13,18,1,5]]
    (by decide +kernel) (dead_all_cons checkedNode3672 rfl)

private theorem checkedNode3674 :
    Dead 4 [9,14,9,2,18,15,14,8,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,8,2] [[4,17,4,1,9,7,17,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode3673 rfl)

private theorem checkedNode3675 :
    Dead 2 [2,8,12,0,4,13,18,1,7] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,1,7] []
    (by decide +kernel) rfl

private theorem checkedNode3676 :
    Dead 3 [4,17,4,1,9,7,17,3,15] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,3,15] [[2,8,12,0,4,13,18,1,7]]
    (by decide +kernel) (dead_all_cons checkedNode3675 rfl)

private theorem checkedNode3677 :
    Dead 4 [9,14,9,2,18,15,14,8,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,8,11] [[4,17,4,1,9,7,17,3,15]]
    (by decide +kernel) (dead_all_cons checkedNode3676 rfl)

private theorem checkedNode3678 :
    Dead 2 [2,8,12,0,4,13,18,3,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,3,10] []
    (by decide +kernel) rfl

private theorem checkedNode3679 :
    Dead 3 [4,17,4,1,9,7,17,8,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,8,1] [[2,8,12,0,4,13,18,3,10]]
    (by decide +kernel) (dead_all_cons checkedNode3678 rfl)

private theorem checkedNode3680 :
    Dead 4 [9,14,9,2,18,15,14,17,2] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,17,2] [[4,17,4,1,9,7,17,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode3679 rfl)

private theorem checkedNode3681 :
    Dead 2 [2,8,12,0,4,13,18,3,12] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,3,12] []
    (by decide +kernel) rfl

private theorem checkedNode3682 :
    Dead 3 [4,17,4,1,9,7,17,8,5] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,8,5] [[2,8,12,0,4,13,18,3,12]]
    (by decide +kernel) (dead_all_cons checkedNode3681 rfl)

private theorem checkedNode3683 :
    Dead 4 [9,14,9,2,18,15,14,17,11] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,17,11] [[4,17,4,1,9,7,17,8,5]]
    (by decide +kernel) (dead_all_cons checkedNode3682 rfl)

private theorem checkedNode3684 :
    Dead 5 [10,4,4,12,11,15,11,13,10] = true :=
  dead_succ_of_cover 4 [10,4,4,12,11,15,11,13,10] [[5,2,2,6,5,17,15,6,5],[9,14,9,2,9,6,5,8,2],[9,14,9,2,9,6,5,8,11],[9,14,9,2,9,6,5,17,2],[9,14,9,2,9,6,5,17,11],[9,14,9,2,9,6,14,8,2],[9,14,9,2,9,6,14,8,11],[9,14,9,2,9,6,14,17,2],[9,14,9,2,9,6,14,17,11],[9,14,9,2,18,6,5,8,2],[9,14,9,2,18,6,5,8,11],[9,14,9,2,18,6,5,17,2],[9,14,9,2,18,6,5,17,11],[9,14,9,2,18,6,14,8,2],[9,14,9,2,18,6,14,8,11],[9,14,9,2,18,6,14,17,2],[9,14,9,2,18,6,14,17,11],[9,14,9,2,18,15,5,8,2],[9,14,9,2,18,15,5,8,11],[9,14,9,2,18,15,5,17,2],[9,14,9,2,18,15,5,17,11],[9,14,9,2,18,15,14,8,2],[9,14,9,2,18,15,14,8,11],[9,14,9,2,18,15,14,17,2],[9,14,9,2,18,15,14,17,11]]
    (by decide +kernel) (dead_all_cons checkedNode3493 (dead_all_cons checkedNode3509 (dead_all_cons checkedNode3526 (dead_all_cons checkedNode3543 (dead_all_cons checkedNode3560 (dead_all_cons checkedNode3575 (dead_all_cons checkedNode3592 (dead_all_cons checkedNode3607 (dead_all_cons checkedNode3622 (dead_all_cons checkedNode3627 (dead_all_cons checkedNode3631 (dead_all_cons checkedNode3635 (dead_all_cons checkedNode3639 (dead_all_cons checkedNode3643 (dead_all_cons checkedNode3647 (dead_all_cons checkedNode3651 (dead_all_cons checkedNode3655 (dead_all_cons checkedNode3659 (dead_all_cons checkedNode3663 (dead_all_cons checkedNode3667 (dead_all_cons checkedNode3671 (dead_all_cons checkedNode3674 (dead_all_cons checkedNode3677 (dead_all_cons checkedNode3680 (dead_all_cons checkedNode3683 rfl)))))))))))))))))))))))))

private theorem checkedNode3685 :
    Dead 4 [9,14,9,2,9,6,5,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,8,3] [[4,17,4,1,4,13,2,4,1],[4,17,9,0,9,13,2,4,1],[4,17,9,0,14,12,12,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode3496 (dead_all_cons checkedNode3503 (dead_all_cons checkedNode3508 rfl)))

private theorem checkedNode3686 :
    Dead 1 [1,4,6,0,1,3,5,10,16] = true :=
  dead_succ_of_cover 0 [1,4,6,0,1,3,5,10,16] []
    (by decide +kernel) rfl

private theorem checkedNode3687 :
    Dead 2 [2,8,12,0,2,6,11,1,13] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,1,13] [[1,4,6,0,1,3,5,10,16]]
    (by decide +kernel) (dead_all_cons checkedNode3686 rfl)

private theorem checkedNode3688 :
    Dead 3 [4,17,4,1,4,13,2,4,6] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,4,6] [[2,8,12,0,2,6,11,1,13]]
    (by decide +kernel) (dead_all_cons checkedNode3687 rfl)

private theorem checkedNode3689 :
    Dead 2 [2,8,9,10,4,6,11,1,13] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,1,13] [[1,4,4,15,1,13,5,0,16]]
    (by decide +kernel) (dead_all_cons checkedNode3513 rfl)

private theorem checkedNode3690 :
    Dead 1 [1,4,4,15,4,3,0,11,1] = true :=
  dead_succ_of_cover 0 [1,4,4,15,4,3,0,11,1] []
    (by decide +kernel) rfl

private theorem checkedNode3691 :
    Dead 1 [1,4,4,15,9,2,10,10,11] = true :=
  dead_succ_of_cover 0 [1,4,4,15,9,2,10,10,11] []
    (by decide +kernel) rfl

private theorem checkedNode3692 :
    Dead 2 [2,8,9,10,9,6,1,2,3] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,2,3] [[1,4,4,15,4,3,0,11,1],[1,4,4,15,9,2,10,10,11]]
    (by decide +kernel) (dead_all_cons checkedNode3690 (dead_all_cons checkedNode3691 rfl))

private theorem checkedNode3693 :
    Dead 1 [1,4,7,4,17,2,10,10,11] = true :=
  dead_succ_of_cover 0 [1,4,7,4,17,2,10,10,11] []
    (by decide +kernel) rfl

private theorem checkedNode3694 :
    Dead 2 [2,8,14,9,14,6,1,2,3] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,2,3] [[1,4,7,4,17,2,10,10,11]]
    (by decide +kernel) (dead_all_cons checkedNode3693 rfl)

private theorem checkedNode3695 :
    Dead 3 [4,17,9,0,9,13,2,4,6] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,4,6] [[2,8,9,10,4,6,11,1,13],[2,8,9,10,9,6,1,2,3],[2,8,14,9,14,6,1,2,3]]
    (by decide +kernel) (dead_all_cons checkedNode3689 (dead_all_cons checkedNode3692 (dead_all_cons checkedNode3694 rfl)))

private theorem checkedNode3696 :
    Dead 3 [4,17,9,0,14,12,12,3,16] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,3,16] [[2,8,9,10,6,16,5,11,17],[2,8,14,9,16,15,15,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode3522 (dead_all_cons checkedNode3524 rfl))

private theorem checkedNode3697 :
    Dead 4 [9,14,9,2,9,6,5,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,8,12] [[4,17,4,1,4,13,2,4,6],[4,17,9,0,9,13,2,4,6],[4,17,9,0,14,12,12,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode3688 (dead_all_cons checkedNode3695 (dead_all_cons checkedNode3696 rfl)))

private theorem checkedNode3698 :
    Dead 4 [9,14,9,2,9,6,5,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,17,3] [[4,17,4,1,4,13,2,8,11],[4,17,9,0,9,13,2,8,11],[4,17,9,0,14,12,12,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode3529 (dead_all_cons checkedNode3537 (dead_all_cons checkedNode3542 rfl)))

private theorem checkedNode3699 :
    Dead 2 [2,8,12,0,2,6,11,3,18] = true :=
  dead_succ_of_cover 1 [2,8,12,0,2,6,11,3,18] [[1,4,6,0,1,3,5,11,18]]
    (by decide +kernel) (dead_all_cons checkedNode3544 rfl)

private theorem checkedNode3700 :
    Dead 3 [4,17,4,1,4,13,2,8,16] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,2,8,16] [[2,8,12,0,2,6,11,3,18]]
    (by decide +kernel) (dead_all_cons checkedNode3699 rfl)

private theorem checkedNode3701 :
    Dead 2 [2,8,9,10,4,6,11,3,18] = true :=
  dead_succ_of_cover 1 [2,8,9,10,4,6,11,3,18] []
    (by decide +kernel) rfl

private theorem checkedNode3702 :
    Dead 2 [2,8,9,10,9,6,1,4,8] = true :=
  dead_succ_of_cover 1 [2,8,9,10,9,6,1,4,8] [[1,4,4,15,4,3,0,12,3],[1,4,4,15,9,2,10,11,13]]
    (by decide +kernel) (dead_all_cons checkedNode3549 (dead_all_cons checkedNode3550 rfl))

private theorem checkedNode3703 :
    Dead 2 [2,8,14,9,14,6,1,4,8] = true :=
  dead_succ_of_cover 1 [2,8,14,9,14,6,1,4,8] [[1,4,7,4,17,2,10,11,13]]
    (by decide +kernel) (dead_all_cons checkedNode3552 rfl)

private theorem checkedNode3704 :
    Dead 3 [4,17,9,0,9,13,2,8,16] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,2,8,16] [[2,8,9,10,4,6,11,3,18],[2,8,9,10,9,6,1,4,8],[2,8,14,9,14,6,1,4,8]]
    (by decide +kernel) (dead_all_cons checkedNode3701 (dead_all_cons checkedNode3702 (dead_all_cons checkedNode3703 rfl)))

private theorem checkedNode3705 :
    Dead 3 [4,17,9,0,14,12,12,8,6] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,12,8,6] [[2,8,9,10,6,16,5,14,2],[2,8,14,9,16,15,15,13,12]]
    (by decide +kernel) (dead_all_cons checkedNode3556 (dead_all_cons checkedNode3558 rfl))

private theorem checkedNode3706 :
    Dead 4 [9,14,9,2,9,6,5,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,5,17,12] [[4,17,4,1,4,13,2,8,16],[4,17,9,0,9,13,2,8,16],[4,17,9,0,14,12,12,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode3700 (dead_all_cons checkedNode3704 (dead_all_cons checkedNode3705 rfl)))

private theorem checkedNode3707 :
    Dead 3 [4,17,4,1,4,13,6,14,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,14,1] [[2,8,12,0,2,6,13,6,10]]
    (by decide +kernel) (dead_all_cons checkedNode3562 rfl)

private theorem checkedNode3708 :
    Dead 3 [4,17,9,0,9,13,6,14,1] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,14,1] [[2,8,9,10,4,6,13,6,10],[2,8,9,10,9,6,3,7,0],[2,8,14,9,14,6,3,7,0]]
    (by decide +kernel) (dead_all_cons checkedNode3565 (dead_all_cons checkedNode3567 (dead_all_cons checkedNode3568 rfl)))

private theorem checkedNode3709 :
    Dead 2 [2,8,9,10,6,16,7,16,15] = true :=
  dead_succ_of_cover 1 [2,8,9,10,6,16,7,16,15] [[1,4,4,15,2,18,3,8,7]]
    (by decide +kernel) (dead_all_cons checkedNode3570 rfl)

private theorem checkedNode3710 :
    Dead 1 [1,4,7,4,18,7,8,18,2] = true :=
  dead_succ_of_cover 0 [1,4,7,4,18,7,8,18,2] []
    (by decide +kernel) rfl

private theorem checkedNode3711 :
    Dead 2 [2,8,14,9,16,15,17,16,5] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,16,5] [[1,4,7,4,18,7,8,18,2]]
    (by decide +kernel) (dead_all_cons checkedNode3710 rfl)

private theorem checkedNode3712 :
    Dead 3 [4,17,9,0,14,12,16,13,11] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,13,11] [[2,8,9,10,6,16,7,16,15],[2,8,14,9,16,15,17,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode3709 (dead_all_cons checkedNode3711 rfl))

private theorem checkedNode3713 :
    Dead 4 [9,14,9,2,9,6,14,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,8,3] [[4,17,4,1,4,13,6,14,1],[4,17,9,0,9,13,6,14,1],[4,17,9,0,14,12,16,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode3707 (dead_all_cons checkedNode3708 (dead_all_cons checkedNode3712 rfl)))

private theorem checkedNode3714 :
    Dead 4 [9,14,9,2,9,6,14,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,8,12] [[4,17,4,1,4,13,6,14,5],[4,17,9,0,9,13,6,14,5],[4,17,9,0,14,12,16,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode3578 (dead_all_cons checkedNode3586 (dead_all_cons checkedNode3591 rfl)))

private theorem checkedNode3715 :
    Dead 3 [4,17,4,1,4,13,6,18,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,4,13,6,18,11] [[2,8,12,0,2,6,13,8,15]]
    (by decide +kernel) (dead_all_cons checkedNode3594 rfl)

private theorem checkedNode3716 :
    Dead 3 [4,17,9,0,9,13,6,18,11] = true :=
  dead_succ_of_cover 2 [4,17,9,0,9,13,6,18,11] [[2,8,9,10,4,6,13,8,15],[2,8,9,10,9,6,3,9,5],[2,8,14,9,14,6,3,9,5]]
    (by decide +kernel) (dead_all_cons checkedNode3597 (dead_all_cons checkedNode3601 (dead_all_cons checkedNode3603 rfl)))

private theorem checkedNode3717 :
    Dead 2 [2,8,14,9,16,15,17,18,10] = true :=
  dead_succ_of_cover 1 [2,8,14,9,16,15,17,18,10] []
    (by decide +kernel) rfl

private theorem checkedNode3718 :
    Dead 3 [4,17,9,0,14,12,16,18,1] = true :=
  dead_succ_of_cover 2 [4,17,9,0,14,12,16,18,1] [[2,8,14,9,16,15,17,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode3717 rfl)

private theorem checkedNode3719 :
    Dead 4 [9,14,9,2,9,6,14,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,17,3] [[4,17,4,1,4,13,6,18,11],[4,17,9,0,9,13,6,18,11],[4,17,9,0,14,12,16,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode3715 (dead_all_cons checkedNode3716 (dead_all_cons checkedNode3718 rfl)))

private theorem checkedNode3720 :
    Dead 4 [9,14,9,2,9,6,14,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,9,6,14,17,12] [[4,17,4,1,4,13,6,18,15],[4,17,9,0,9,13,6,18,15],[4,17,9,0,14,12,16,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode3610 (dead_all_cons checkedNode3619 (dead_all_cons checkedNode3621 rfl)))

private theorem checkedNode3721 :
    Dead 1 [1,4,6,0,2,5,15,7,15] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,15,7,15] []
    (by decide +kernel) rfl

private theorem checkedNode3722 :
    Dead 2 [2,8,12,0,4,11,10,16,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,16,10] [[1,4,6,0,2,5,15,7,15]]
    (by decide +kernel) (dead_all_cons checkedNode3721 rfl)

private theorem checkedNode3723 :
    Dead 3 [4,17,4,1,9,3,2,14,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,14,1] [[2,8,12,0,4,11,10,16,10]]
    (by decide +kernel) (dead_all_cons checkedNode3722 rfl)

private theorem checkedNode3724 :
    Dead 4 [9,14,9,2,18,6,5,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,8,3] [[4,17,4,1,9,3,2,14,1]]
    (by decide +kernel) (dead_all_cons checkedNode3723 rfl)

private theorem checkedNode3725 :
    Dead 4 [9,14,9,2,18,6,5,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,8,12] [[4,17,4,1,9,3,2,14,5]]
    (by decide +kernel) (dead_all_cons checkedNode3630 rfl)

private theorem checkedNode3726 :
    Dead 2 [2,8,12,0,4,11,10,18,15] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,10,18,15] [[1,4,6,0,2,5,15,8,17]]
    (by decide +kernel) (dead_all_cons checkedNode3632 rfl)

private theorem checkedNode3727 :
    Dead 3 [4,17,4,1,9,3,2,18,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,2,18,11] [[2,8,12,0,4,11,10,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode3726 rfl)

private theorem checkedNode3728 :
    Dead 4 [9,14,9,2,18,6,5,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,17,3] [[4,17,4,1,9,3,2,18,11]]
    (by decide +kernel) (dead_all_cons checkedNode3727 rfl)

private theorem checkedNode3729 :
    Dead 4 [9,14,9,2,18,6,5,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,5,17,12] [[4,17,4,1,9,3,2,18,15]]
    (by decide +kernel) (dead_all_cons checkedNode3638 rfl)

private theorem checkedNode3730 :
    Dead 4 [9,14,9,2,18,6,14,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,8,3] [[4,17,4,1,9,3,7,4,1]]
    (by decide +kernel) (dead_all_cons checkedNode3642 rfl)

private theorem checkedNode3731 :
    Dead 1 [1,4,6,0,2,5,16,10,6] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,5,16,10,6] []
    (by decide +kernel) rfl

private theorem checkedNode3732 :
    Dead 2 [2,8,12,0,4,11,13,1,13] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,1,13] [[1,4,6,0,2,5,16,10,6]]
    (by decide +kernel) (dead_all_cons checkedNode3731 rfl)

private theorem checkedNode3733 :
    Dead 3 [4,17,4,1,9,3,7,4,6] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,4,6] [[2,8,12,0,4,11,13,1,13]]
    (by decide +kernel) (dead_all_cons checkedNode3732 rfl)

private theorem checkedNode3734 :
    Dead 4 [9,14,9,2,18,6,14,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,8,12] [[4,17,4,1,9,3,7,4,6]]
    (by decide +kernel) (dead_all_cons checkedNode3733 rfl)

private theorem checkedNode3735 :
    Dead 4 [9,14,9,2,18,6,14,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,17,3] [[4,17,4,1,9,3,7,8,11]]
    (by decide +kernel) (dead_all_cons checkedNode3650 rfl)

private theorem checkedNode3736 :
    Dead 2 [2,8,12,0,4,11,13,3,18] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,11,13,3,18] [[1,4,6,0,2,5,16,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode3652 rfl)

private theorem checkedNode3737 :
    Dead 3 [4,17,4,1,9,3,7,8,16] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,3,7,8,16] [[2,8,12,0,4,11,13,3,18]]
    (by decide +kernel) (dead_all_cons checkedNode3736 rfl)

private theorem checkedNode3738 :
    Dead 4 [9,14,9,2,18,6,14,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,6,14,17,12] [[4,17,4,1,9,3,7,8,16]]
    (by decide +kernel) (dead_all_cons checkedNode3737 rfl)

private theorem checkedNode3739 :
    Dead 1 [1,4,6,0,2,6,17,17,12] = true :=
  dead_succ_of_cover 0 [1,4,6,0,2,6,17,17,12] []
    (by decide +kernel) rfl

private theorem checkedNode3740 :
    Dead 2 [2,8,12,0,4,13,15,16,5] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,16,5] [[1,4,6,0,2,6,17,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode3739 rfl)

private theorem checkedNode3741 :
    Dead 3 [4,17,4,1,9,7,12,13,11] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,13,11] [[2,8,12,0,4,13,15,16,5]]
    (by decide +kernel) (dead_all_cons checkedNode3740 rfl)

private theorem checkedNode3742 :
    Dead 4 [9,14,9,2,18,15,5,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,8,3] [[4,17,4,1,9,7,12,13,11]]
    (by decide +kernel) (dead_all_cons checkedNode3741 rfl)

private theorem checkedNode3743 :
    Dead 4 [9,14,9,2,18,15,5,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,8,12] [[4,17,4,1,9,7,12,13,15]]
    (by decide +kernel) (dead_all_cons checkedNode3662 rfl)

private theorem checkedNode3744 :
    Dead 2 [2,8,12,0,4,13,15,18,10] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,15,18,10] [[1,4,6,0,2,6,17,18,14]]
    (by decide +kernel) (dead_all_cons checkedNode3664 rfl)

private theorem checkedNode3745 :
    Dead 3 [4,17,4,1,9,7,12,18,1] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,12,18,1] [[2,8,12,0,4,13,15,18,10]]
    (by decide +kernel) (dead_all_cons checkedNode3744 rfl)

private theorem checkedNode3746 :
    Dead 4 [9,14,9,2,18,15,5,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,17,3] [[4,17,4,1,9,7,12,18,1]]
    (by decide +kernel) (dead_all_cons checkedNode3745 rfl)

private theorem checkedNode3747 :
    Dead 4 [9,14,9,2,18,15,5,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,5,17,12] [[4,17,4,1,9,7,12,18,5]]
    (by decide +kernel) (dead_all_cons checkedNode3670 rfl)

private theorem checkedNode3748 :
    Dead 4 [9,14,9,2,18,15,14,8,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,8,3] [[4,17,4,1,9,7,17,3,11]]
    (by decide +kernel) (dead_all_cons checkedNode3673 rfl)

private theorem checkedNode3749 :
    Dead 2 [2,8,12,0,4,13,18,1,8] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,1,8] []
    (by decide +kernel) rfl

private theorem checkedNode3750 :
    Dead 3 [4,17,4,1,9,7,17,3,16] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,3,16] [[2,8,12,0,4,13,18,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode3749 rfl)

private theorem checkedNode3751 :
    Dead 4 [9,14,9,2,18,15,14,8,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,8,12] [[4,17,4,1,9,7,17,3,16]]
    (by decide +kernel) (dead_all_cons checkedNode3750 rfl)

private theorem checkedNode3752 :
    Dead 4 [9,14,9,2,18,15,14,17,3] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,17,3] [[4,17,4,1,9,7,17,8,1]]
    (by decide +kernel) (dead_all_cons checkedNode3679 rfl)

private theorem checkedNode3753 :
    Dead 2 [2,8,12,0,4,13,18,3,13] = true :=
  dead_succ_of_cover 1 [2,8,12,0,4,13,18,3,13] []
    (by decide +kernel) rfl

private theorem checkedNode3754 :
    Dead 3 [4,17,4,1,9,7,17,8,6] = true :=
  dead_succ_of_cover 2 [4,17,4,1,9,7,17,8,6] [[2,8,12,0,4,13,18,3,13]]
    (by decide +kernel) (dead_all_cons checkedNode3753 rfl)

private theorem checkedNode3755 :
    Dead 4 [9,14,9,2,18,15,14,17,12] = true :=
  dead_succ_of_cover 3 [9,14,9,2,18,15,14,17,12] [[4,17,4,1,9,7,17,8,6]]
    (by decide +kernel) (dead_all_cons checkedNode3754 rfl)

private theorem checkedNode3756 :
    Dead 5 [10,4,4,12,11,15,11,13,11] = true :=
  dead_succ_of_cover 4 [10,4,4,12,11,15,11,13,11] [[5,2,2,6,5,17,15,6,5],[9,14,9,2,9,6,5,8,3],[9,14,9,2,9,6,5,8,12],[9,14,9,2,9,6,5,17,3],[9,14,9,2,9,6,5,17,12],[9,14,9,2,9,6,14,8,3],[9,14,9,2,9,6,14,8,12],[9,14,9,2,9,6,14,17,3],[9,14,9,2,9,6,14,17,12],[9,14,9,2,18,6,5,8,3],[9,14,9,2,18,6,5,8,12],[9,14,9,2,18,6,5,17,3],[9,14,9,2,18,6,5,17,12],[9,14,9,2,18,6,14,8,3],[9,14,9,2,18,6,14,8,12],[9,14,9,2,18,6,14,17,3],[9,14,9,2,18,6,14,17,12],[9,14,9,2,18,15,5,8,3],[9,14,9,2,18,15,5,8,12],[9,14,9,2,18,15,5,17,3],[9,14,9,2,18,15,5,17,12],[9,14,9,2,18,15,14,8,3],[9,14,9,2,18,15,14,8,12],[9,14,9,2,18,15,14,17,3],[9,14,9,2,18,15,14,17,12]]
    (by decide +kernel) (dead_all_cons checkedNode3493 (dead_all_cons checkedNode3685 (dead_all_cons checkedNode3697 (dead_all_cons checkedNode3698 (dead_all_cons checkedNode3706 (dead_all_cons checkedNode3713 (dead_all_cons checkedNode3714 (dead_all_cons checkedNode3719 (dead_all_cons checkedNode3720 (dead_all_cons checkedNode3724 (dead_all_cons checkedNode3725 (dead_all_cons checkedNode3728 (dead_all_cons checkedNode3729 (dead_all_cons checkedNode3730 (dead_all_cons checkedNode3734 (dead_all_cons checkedNode3735 (dead_all_cons checkedNode3738 (dead_all_cons checkedNode3742 (dead_all_cons checkedNode3743 (dead_all_cons checkedNode3746 (dead_all_cons checkedNode3747 (dead_all_cons checkedNode3748 (dead_all_cons checkedNode3751 (dead_all_cons checkedNode3752 (dead_all_cons checkedNode3755 rfl)))))))))))))))))))))))))

private theorem checkedNode3757 :
    Dead 2 [1,5,11,8,11,0,6,7,15] = true :=
  dead_succ_of_cover 1 [1,5,11,8,11,0,6,7,15] []
    (by decide +kernel) rfl

private theorem checkedNode3758 :
    Dead 3 [2,11,2,18,2,1,12,15,11] = true :=
  dead_succ_of_cover 2 [2,11,2,18,2,1,12,15,11] [[1,5,11,8,11,0,6,7,15]]
    (by decide +kernel) (dead_all_cons checkedNode3757 rfl)

private theorem checkedNode3759 :
    Dead 4 [5,2,6,16,5,3,5,12,4] = true :=
  dead_succ_of_cover 3 [5,2,6,16,5,3,5,12,4] [[2,11,2,18,2,1,12,15,11]]
    (by decide +kernel) (dead_all_cons checkedNode3758 rfl)

private theorem checkedNode3760 :
    Dead 1 [1,4,5,17,16,1,12,12,5] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,1,12,12,5] []
    (by decide +kernel) rfl

private theorem checkedNode3761 :
    Dead 2 [2,8,11,15,13,4,5,5,11] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,4,5,5,11] [[1,4,5,17,16,1,12,12,5]]
    (by decide +kernel) (dead_all_cons checkedNode3760 rfl)

private theorem checkedNode3762 :
    Dead 1 [1,4,5,17,16,4,2,7,15] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,4,2,7,15] []
    (by decide +kernel) rfl

private theorem checkedNode3763 :
    Dead 1 [1,4,5,17,16,9,1,17,15] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,9,1,17,15] []
    (by decide +kernel) rfl

private theorem checkedNode3764 :
    Dead 2 [2,8,11,15,13,9,4,15,11] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,9,4,15,11] [[1,4,5,17,16,4,2,7,15],[1,4,5,17,16,9,1,17,15]]
    (by decide +kernel) (dead_all_cons checkedNode3762 (dead_all_cons checkedNode3763 rfl))

private theorem checkedNode3765 :
    Dead 3 [4,17,3,12,7,9,10,11,3] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,9,10,11,3] [[2,8,11,15,13,4,5,5,11],[2,8,11,15,13,9,4,15,11]]
    (by decide +kernel) (dead_all_cons checkedNode3761 (dead_all_cons checkedNode3764 rfl))

private theorem checkedNode3766 :
    Dead 1 [1,4,5,17,16,2,17,9,10] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,2,17,9,10] []
    (by decide +kernel) rfl

private theorem checkedNode3767 :
    Dead 2 [2,8,11,15,13,6,15,0,1] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,6,15,0,1] [[1,4,5,17,16,2,17,9,10]]
    (by decide +kernel) (dead_all_cons checkedNode3766 rfl)

private theorem checkedNode3768 :
    Dead 3 [4,17,3,12,7,14,10,1,3] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,14,10,1,3] [[2,8,11,15,13,6,15,0,1]]
    (by decide +kernel) (dead_all_cons checkedNode3767 rfl)

private theorem checkedNode3769 :
    Dead 4 [9,14,8,4,16,9,1,3,7] = true :=
  dead_succ_of_cover 3 [9,14,8,4,16,9,1,3,7] [[4,17,3,12,7,9,10,11,3],[4,17,3,12,7,14,10,1,3]]
    (by decide +kernel) (dead_all_cons checkedNode3765 (dead_all_cons checkedNode3768 rfl))

private theorem checkedNode3770 :
    Dead 1 [1,4,5,17,16,1,12,12,6] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,1,12,12,6] []
    (by decide +kernel) rfl

private theorem checkedNode3771 :
    Dead 2 [2,8,11,15,13,4,5,5,13] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,4,5,5,13] [[1,4,5,17,16,1,12,12,6]]
    (by decide +kernel) (dead_all_cons checkedNode3770 rfl)

private theorem checkedNode3772 :
    Dead 1 [1,4,5,17,16,4,2,7,16] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,4,2,7,16] []
    (by decide +kernel) rfl

private theorem checkedNode3773 :
    Dead 1 [1,4,5,17,16,9,1,17,16] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,9,1,17,16] []
    (by decide +kernel) rfl

private theorem checkedNode3774 :
    Dead 2 [2,8,11,15,13,9,4,15,13] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,9,4,15,13] [[1,4,5,17,16,4,2,7,16],[1,4,5,17,16,9,1,17,16]]
    (by decide +kernel) (dead_all_cons checkedNode3772 (dead_all_cons checkedNode3773 rfl))

private theorem checkedNode3775 :
    Dead 3 [4,17,3,12,7,9,10,11,7] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,9,10,11,7] [[2,8,11,15,13,4,5,5,13],[2,8,11,15,13,9,4,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3771 (dead_all_cons checkedNode3774 rfl))

private theorem checkedNode3776 :
    Dead 1 [1,4,5,17,16,2,17,9,11] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,2,17,9,11] []
    (by decide +kernel) rfl

private theorem checkedNode3777 :
    Dead 2 [2,8,11,15,13,6,15,0,4] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,6,15,0,4] [[1,4,5,17,16,2,17,9,11]]
    (by decide +kernel) (dead_all_cons checkedNode3776 rfl)

private theorem checkedNode3778 :
    Dead 3 [4,17,3,12,7,14,10,1,8] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,14,10,1,8] [[2,8,11,15,13,6,15,0,4]]
    (by decide +kernel) (dead_all_cons checkedNode3777 rfl)

private theorem checkedNode3779 :
    Dead 4 [9,14,8,4,16,9,1,3,16] = true :=
  dead_succ_of_cover 3 [9,14,8,4,16,9,1,3,16] [[4,17,3,12,7,9,10,11,7],[4,17,3,12,7,14,10,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode3775 (dead_all_cons checkedNode3778 rfl))

private theorem checkedNode3780 :
    Dead 1 [1,4,5,17,16,1,12,13,7] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,1,12,13,7] []
    (by decide +kernel) rfl

private theorem checkedNode3781 :
    Dead 2 [2,8,11,15,13,4,5,7,16] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,4,5,7,16] [[1,4,5,17,16,1,12,13,7]]
    (by decide +kernel) (dead_all_cons checkedNode3780 rfl)

private theorem checkedNode3782 :
    Dead 1 [1,4,5,17,16,4,2,8,18] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,4,2,8,18] []
    (by decide +kernel) rfl

private theorem checkedNode3783 :
    Dead 1 [1,4,5,17,16,9,1,18,17] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,9,1,18,17] []
    (by decide +kernel) rfl

private theorem checkedNode3784 :
    Dead 2 [2,8,11,15,13,9,4,17,16] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,9,4,17,16] [[1,4,5,17,16,4,2,8,18],[1,4,5,17,16,9,1,18,17]]
    (by decide +kernel) (dead_all_cons checkedNode3782 (dead_all_cons checkedNode3783 rfl))

private theorem checkedNode3785 :
    Dead 3 [4,17,3,12,7,9,10,15,13] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,9,10,15,13] [[2,8,11,15,13,4,5,7,16],[2,8,11,15,13,9,4,17,16]]
    (by decide +kernel) (dead_all_cons checkedNode3781 (dead_all_cons checkedNode3784 rfl))

private theorem checkedNode3786 :
    Dead 1 [1,4,5,17,16,2,17,10,12] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,2,17,10,12] []
    (by decide +kernel) rfl

private theorem checkedNode3787 :
    Dead 2 [2,8,11,15,13,6,15,2,6] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,6,15,2,6] [[1,4,5,17,16,2,17,10,12]]
    (by decide +kernel) (dead_all_cons checkedNode3786 rfl)

private theorem checkedNode3788 :
    Dead 3 [4,17,3,12,7,14,10,5,13] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,14,10,5,13] [[2,8,11,15,13,6,15,2,6]]
    (by decide +kernel) (dead_all_cons checkedNode3787 rfl)

private theorem checkedNode3789 :
    Dead 4 [9,14,8,4,16,9,1,12,7] = true :=
  dead_succ_of_cover 3 [9,14,8,4,16,9,1,12,7] [[4,17,3,12,7,9,10,15,13],[4,17,3,12,7,14,10,5,13]]
    (by decide +kernel) (dead_all_cons checkedNode3785 (dead_all_cons checkedNode3788 rfl))

private theorem checkedNode3790 :
    Dead 1 [1,4,5,17,16,1,12,13,8] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,1,12,13,8] []
    (by decide +kernel) rfl

private theorem checkedNode3791 :
    Dead 2 [2,8,11,15,13,4,5,7,18] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,4,5,7,18] [[1,4,5,17,16,1,12,13,8]]
    (by decide +kernel) (dead_all_cons checkedNode3790 rfl)

private theorem checkedNode3792 :
    Dead 1 [1,4,5,17,16,9,1,18,18] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,9,1,18,18] []
    (by decide +kernel) rfl

private theorem checkedNode3793 :
    Dead 2 [2,8,11,15,13,9,4,17,18] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,9,4,17,18] [[1,4,5,17,16,9,1,18,18]]
    (by decide +kernel) (dead_all_cons checkedNode3792 rfl)

private theorem checkedNode3794 :
    Dead 3 [4,17,3,12,7,9,10,15,17] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,9,10,15,17] [[2,8,11,15,13,4,5,7,18],[2,8,11,15,13,9,4,17,18]]
    (by decide +kernel) (dead_all_cons checkedNode3791 (dead_all_cons checkedNode3793 rfl))

private theorem checkedNode3795 :
    Dead 1 [1,4,5,17,16,2,17,10,14] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,2,17,10,14] []
    (by decide +kernel) rfl

private theorem checkedNode3796 :
    Dead 2 [2,8,11,15,13,6,15,2,9] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,6,15,2,9] [[1,4,5,17,16,2,17,10,14]]
    (by decide +kernel) (dead_all_cons checkedNode3795 rfl)

private theorem checkedNode3797 :
    Dead 3 [4,17,3,12,7,14,10,5,18] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,14,10,5,18] [[2,8,11,15,13,6,15,2,9]]
    (by decide +kernel) (dead_all_cons checkedNode3796 rfl)

private theorem checkedNode3798 :
    Dead 4 [9,14,8,4,16,9,1,12,16] = true :=
  dead_succ_of_cover 3 [9,14,8,4,16,9,1,12,16] [[4,17,3,12,7,9,10,15,17],[4,17,3,12,7,14,10,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode3794 (dead_all_cons checkedNode3797 rfl))

private theorem checkedNode3799 :
    Dead 1 [1,4,5,18,18,12,14,9,12] = true :=
  dead_succ_of_cover 0 [1,4,5,18,18,12,14,9,12] []
    (by decide +kernel) rfl

private theorem checkedNode3800 :
    Dead 2 [2,8,11,17,18,6,10,0,6] = true :=
  dead_succ_of_cover 1 [2,8,11,17,18,6,10,0,6] [[1,4,5,18,18,12,14,9,12]]
    (by decide +kernel) (dead_all_cons checkedNode3799 rfl)

private theorem checkedNode3801 :
    Dead 3 [4,17,3,16,17,14,0,1,13] = true :=
  dead_succ_of_cover 2 [4,17,3,16,17,14,0,1,13] [[2,8,11,17,18,6,10,0,6]]
    (by decide +kernel) (dead_all_cons checkedNode3800 rfl)

private theorem checkedNode3802 :
    Dead 4 [9,14,8,13,16,9,1,3,7] = true :=
  dead_succ_of_cover 3 [9,14,8,13,16,9,1,3,7] [[4,17,3,16,17,14,0,1,13]]
    (by decide +kernel) (dead_all_cons checkedNode3801 rfl)

private theorem checkedNode3803 :
    Dead 1 [1,4,5,18,18,12,14,9,14] = true :=
  dead_succ_of_cover 0 [1,4,5,18,18,12,14,9,14] []
    (by decide +kernel) rfl

private theorem checkedNode3804 :
    Dead 2 [2,8,11,17,18,6,10,0,9] = true :=
  dead_succ_of_cover 1 [2,8,11,17,18,6,10,0,9] [[1,4,5,18,18,12,14,9,14]]
    (by decide +kernel) (dead_all_cons checkedNode3803 rfl)

private theorem checkedNode3805 :
    Dead 3 [4,17,3,16,17,14,0,1,18] = true :=
  dead_succ_of_cover 2 [4,17,3,16,17,14,0,1,18] [[2,8,11,17,18,6,10,0,9]]
    (by decide +kernel) (dead_all_cons checkedNode3804 rfl)

private theorem checkedNode3806 :
    Dead 4 [9,14,8,13,16,9,1,3,16] = true :=
  dead_succ_of_cover 3 [9,14,8,13,16,9,1,3,16] [[4,17,3,16,17,14,0,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode3805 rfl)

private theorem checkedNode3807 :
    Dead 1 [1,4,5,18,18,12,14,10,15] = true :=
  dead_succ_of_cover 0 [1,4,5,18,18,12,14,10,15] []
    (by decide +kernel) rfl

private theorem checkedNode3808 :
    Dead 2 [2,8,11,17,18,6,10,2,11] = true :=
  dead_succ_of_cover 1 [2,8,11,17,18,6,10,2,11] [[1,4,5,18,18,12,14,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode3807 rfl)

private theorem checkedNode3809 :
    Dead 3 [4,17,3,16,17,14,0,6,3] = true :=
  dead_succ_of_cover 2 [4,17,3,16,17,14,0,6,3] [[2,8,11,17,18,6,10,2,11]]
    (by decide +kernel) (dead_all_cons checkedNode3808 rfl)

private theorem checkedNode3810 :
    Dead 4 [9,14,8,13,16,9,1,12,7] = true :=
  dead_succ_of_cover 3 [9,14,8,13,16,9,1,12,7] [[4,17,3,16,17,14,0,6,3]]
    (by decide +kernel) (dead_all_cons checkedNode3809 rfl)

private theorem checkedNode3811 :
    Dead 1 [1,4,5,18,18,12,14,10,16] = true :=
  dead_succ_of_cover 0 [1,4,5,18,18,12,14,10,16] []
    (by decide +kernel) rfl

private theorem checkedNode3812 :
    Dead 2 [2,8,11,17,18,6,10,2,14] = true :=
  dead_succ_of_cover 1 [2,8,11,17,18,6,10,2,14] [[1,4,5,18,18,12,14,10,16]]
    (by decide +kernel) (dead_all_cons checkedNode3811 rfl)

private theorem checkedNode3813 :
    Dead 3 [4,17,3,16,17,14,0,6,8] = true :=
  dead_succ_of_cover 2 [4,17,3,16,17,14,0,6,8] [[2,8,11,17,18,6,10,2,14]]
    (by decide +kernel) (dead_all_cons checkedNode3812 rfl)

private theorem checkedNode3814 :
    Dead 4 [9,14,8,13,16,9,1,12,16] = true :=
  dead_succ_of_cover 3 [9,14,8,13,16,9,1,12,16] [[4,17,3,16,17,14,0,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode3813 rfl)

private theorem checkedNode3815 :
    Dead 1 [1,4,7,0,7,0,17,12,0] = true :=
  dead_succ_of_cover 0 [1,4,7,0,7,0,17,12,0] []
    (by decide +kernel) rfl

private theorem checkedNode3816 :
    Dead 2 [2,8,14,0,14,1,15,5,1] = true :=
  dead_succ_of_cover 1 [2,8,14,0,14,1,15,5,1] [[1,4,7,0,7,0,17,12,0]]
    (by decide +kernel) (dead_all_cons checkedNode3815 rfl)

private theorem checkedNode3817 :
    Dead 3 [4,17,8,2,8,4,10,11,3] = true :=
  dead_succ_of_cover 2 [4,17,8,2,8,4,10,11,3] [[2,8,14,0,14,1,15,5,1]]
    (by decide +kernel) (dead_all_cons checkedNode3816 rfl)

private theorem checkedNode3818 :
    Dead 4 [9,14,17,4,16,9,1,3,7] = true :=
  dead_succ_of_cover 3 [9,14,17,4,16,9,1,3,7] [[4,17,8,2,8,4,10,11,3]]
    (by decide +kernel) (dead_all_cons checkedNode3817 rfl)

private theorem checkedNode3819 :
    Dead 1 [1,4,7,0,7,0,17,12,1] = true :=
  dead_succ_of_cover 0 [1,4,7,0,7,0,17,12,1] []
    (by decide +kernel) rfl

private theorem checkedNode3820 :
    Dead 2 [2,8,14,0,14,1,15,5,3] = true :=
  dead_succ_of_cover 1 [2,8,14,0,14,1,15,5,3] [[1,4,7,0,7,0,17,12,1]]
    (by decide +kernel) (dead_all_cons checkedNode3819 rfl)

private theorem checkedNode3821 :
    Dead 3 [4,17,8,2,8,4,10,11,7] = true :=
  dead_succ_of_cover 2 [4,17,8,2,8,4,10,11,7] [[2,8,14,0,14,1,15,5,3]]
    (by decide +kernel) (dead_all_cons checkedNode3820 rfl)

private theorem checkedNode3822 :
    Dead 4 [9,14,17,4,16,9,1,3,16] = true :=
  dead_succ_of_cover 3 [9,14,17,4,16,9,1,3,16] [[4,17,8,2,8,4,10,11,7]]
    (by decide +kernel) (dead_all_cons checkedNode3821 rfl)

private theorem checkedNode3823 :
    Dead 1 [1,4,7,0,7,0,17,13,2] = true :=
  dead_succ_of_cover 0 [1,4,7,0,7,0,17,13,2] []
    (by decide +kernel) rfl

private theorem checkedNode3824 :
    Dead 2 [2,8,14,0,14,1,15,7,6] = true :=
  dead_succ_of_cover 1 [2,8,14,0,14,1,15,7,6] [[1,4,7,0,7,0,17,13,2]]
    (by decide +kernel) (dead_all_cons checkedNode3823 rfl)

private theorem checkedNode3825 :
    Dead 3 [4,17,8,2,8,4,10,15,13] = true :=
  dead_succ_of_cover 2 [4,17,8,2,8,4,10,15,13] [[2,8,14,0,14,1,15,7,6]]
    (by decide +kernel) (dead_all_cons checkedNode3824 rfl)

private theorem checkedNode3826 :
    Dead 4 [9,14,17,4,16,9,1,12,7] = true :=
  dead_succ_of_cover 3 [9,14,17,4,16,9,1,12,7] [[4,17,8,2,8,4,10,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3825 rfl)

private theorem checkedNode3827 :
    Dead 1 [1,4,7,0,7,0,17,13,3] = true :=
  dead_succ_of_cover 0 [1,4,7,0,7,0,17,13,3] []
    (by decide +kernel) rfl

private theorem checkedNode3828 :
    Dead 2 [2,8,14,0,14,1,15,7,8] = true :=
  dead_succ_of_cover 1 [2,8,14,0,14,1,15,7,8] [[1,4,7,0,7,0,17,13,3]]
    (by decide +kernel) (dead_all_cons checkedNode3827 rfl)

private theorem checkedNode3829 :
    Dead 3 [4,17,8,2,8,4,10,15,17] = true :=
  dead_succ_of_cover 2 [4,17,8,2,8,4,10,15,17] [[2,8,14,0,14,1,15,7,8]]
    (by decide +kernel) (dead_all_cons checkedNode3828 rfl)

private theorem checkedNode3830 :
    Dead 4 [9,14,17,4,16,9,1,12,16] = true :=
  dead_succ_of_cover 3 [9,14,17,4,16,9,1,12,16] [[4,17,8,2,8,4,10,15,17]]
    (by decide +kernel) (dead_all_cons checkedNode3829 rfl)

private theorem checkedNode3831 :
    Dead 3 [4,17,8,6,18,4,0,11,13] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,4,0,11,13] []
    (by decide +kernel) rfl

private theorem checkedNode3832 :
    Dead 3 [4,17,8,6,18,9,0,1,13] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,9,0,1,13] []
    (by decide +kernel) rfl

private theorem checkedNode3833 :
    Dead 4 [9,14,17,13,16,9,1,3,7] = true :=
  dead_succ_of_cover 3 [9,14,17,13,16,9,1,3,7] [[4,17,8,6,18,4,0,11,13],[4,17,8,6,18,9,0,1,13]]
    (by decide +kernel) (dead_all_cons checkedNode3831 (dead_all_cons checkedNode3832 rfl))

private theorem checkedNode3834 :
    Dead 3 [4,17,8,6,18,4,0,11,17] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,4,0,11,17] []
    (by decide +kernel) rfl

private theorem checkedNode3835 :
    Dead 3 [4,17,8,6,18,9,0,1,18] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,9,0,1,18] []
    (by decide +kernel) rfl

private theorem checkedNode3836 :
    Dead 4 [9,14,17,13,16,9,1,3,16] = true :=
  dead_succ_of_cover 3 [9,14,17,13,16,9,1,3,16] [[4,17,8,6,18,4,0,11,17],[4,17,8,6,18,9,0,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode3834 (dead_all_cons checkedNode3835 rfl))

private theorem checkedNode3837 :
    Dead 3 [4,17,8,6,18,4,0,16,3] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,4,0,16,3] []
    (by decide +kernel) rfl

private theorem checkedNode3838 :
    Dead 3 [4,17,8,6,18,9,0,6,3] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,9,0,6,3] []
    (by decide +kernel) rfl

private theorem checkedNode3839 :
    Dead 4 [9,14,17,13,16,9,1,12,7] = true :=
  dead_succ_of_cover 3 [9,14,17,13,16,9,1,12,7] [[4,17,8,6,18,4,0,16,3],[4,17,8,6,18,9,0,6,3]]
    (by decide +kernel) (dead_all_cons checkedNode3837 (dead_all_cons checkedNode3838 rfl))

private theorem checkedNode3840 :
    Dead 3 [4,17,8,6,18,4,0,16,7] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,4,0,16,7] []
    (by decide +kernel) rfl

private theorem checkedNode3841 :
    Dead 3 [4,17,8,6,18,9,0,6,8] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,9,0,6,8] []
    (by decide +kernel) rfl

private theorem checkedNode3842 :
    Dead 4 [9,14,17,13,16,9,1,12,16] = true :=
  dead_succ_of_cover 3 [9,14,17,13,16,9,1,12,16] [[4,17,8,6,18,4,0,16,7],[4,17,8,6,18,9,0,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode3840 (dead_all_cons checkedNode3841 rfl))

private theorem checkedNode3843 :
    Dead 5 [10,4,13,12,11,6,11,4,10] = true :=
  dead_succ_of_cover 4 [10,4,13,12,11,6,11,4,10] [[5,2,6,16,5,3,5,12,4],[9,14,8,4,16,9,1,3,7],[9,14,8,4,16,9,1,3,16],[9,14,8,4,16,9,1,12,7],[9,14,8,4,16,9,1,12,16],[9,14,8,13,16,9,1,3,7],[9,14,8,13,16,9,1,3,16],[9,14,8,13,16,9,1,12,7],[9,14,8,13,16,9,1,12,16],[9,14,17,4,16,9,1,3,7],[9,14,17,4,16,9,1,3,16],[9,14,17,4,16,9,1,12,7],[9,14,17,4,16,9,1,12,16],[9,14,17,13,16,9,1,3,7],[9,14,17,13,16,9,1,3,16],[9,14,17,13,16,9,1,12,7],[9,14,17,13,16,9,1,12,16]]
    (by decide +kernel) (dead_all_cons checkedNode3759 (dead_all_cons checkedNode3769 (dead_all_cons checkedNode3779 (dead_all_cons checkedNode3789 (dead_all_cons checkedNode3798 (dead_all_cons checkedNode3802 (dead_all_cons checkedNode3806 (dead_all_cons checkedNode3810 (dead_all_cons checkedNode3814 (dead_all_cons checkedNode3818 (dead_all_cons checkedNode3822 (dead_all_cons checkedNode3826 (dead_all_cons checkedNode3830 (dead_all_cons checkedNode3833 (dead_all_cons checkedNode3836 (dead_all_cons checkedNode3839 (dead_all_cons checkedNode3842 rfl)))))))))))))))))

private theorem checkedNode3844 :
    Dead 2 [1,5,11,8,11,0,6,7,16] = true :=
  dead_succ_of_cover 1 [1,5,11,8,11,0,6,7,16] []
    (by decide +kernel) rfl

private theorem checkedNode3845 :
    Dead 3 [2,11,2,18,2,1,12,15,12] = true :=
  dead_succ_of_cover 2 [2,11,2,18,2,1,12,15,12] [[1,5,11,8,11,0,6,7,16]]
    (by decide +kernel) (dead_all_cons checkedNode3844 rfl)

private theorem checkedNode3846 :
    Dead 4 [5,2,6,16,5,3,5,12,5] = true :=
  dead_succ_of_cover 3 [5,2,6,16,5,3,5,12,5] [[2,11,2,18,2,1,12,15,12]]
    (by decide +kernel) (dead_all_cons checkedNode3845 rfl)

private theorem checkedNode3847 :
    Dead 2 [2,8,11,15,13,6,15,0,2] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,6,15,0,2] [[1,4,5,17,16,2,17,9,10]]
    (by decide +kernel) (dead_all_cons checkedNode3766 rfl)

private theorem checkedNode3848 :
    Dead 3 [4,17,3,12,7,14,10,1,4] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,14,10,1,4] [[2,8,11,15,13,6,15,0,2]]
    (by decide +kernel) (dead_all_cons checkedNode3847 rfl)

private theorem checkedNode3849 :
    Dead 4 [9,14,8,4,16,9,1,3,8] = true :=
  dead_succ_of_cover 3 [9,14,8,4,16,9,1,3,8] [[4,17,3,12,7,9,10,11,3],[4,17,3,12,7,14,10,1,4]]
    (by decide +kernel) (dead_all_cons checkedNode3765 (dead_all_cons checkedNode3848 rfl))

private theorem checkedNode3850 :
    Dead 2 [2,8,11,15,13,4,5,5,14] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,4,5,5,14] [[1,4,5,17,16,1,12,12,6]]
    (by decide +kernel) (dead_all_cons checkedNode3770 rfl)

private theorem checkedNode3851 :
    Dead 3 [4,17,3,12,7,9,10,11,8] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,9,10,11,8] [[2,8,11,15,13,4,5,5,14],[2,8,11,15,13,9,4,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3850 (dead_all_cons checkedNode3774 rfl))

private theorem checkedNode3852 :
    Dead 4 [9,14,8,4,16,9,1,3,17] = true :=
  dead_succ_of_cover 3 [9,14,8,4,16,9,1,3,17] [[4,17,3,12,7,9,10,11,8],[4,17,3,12,7,14,10,1,8]]
    (by decide +kernel) (dead_all_cons checkedNode3851 (dead_all_cons checkedNode3778 rfl))

private theorem checkedNode3853 :
    Dead 1 [1,4,5,17,16,2,17,10,13] = true :=
  dead_succ_of_cover 0 [1,4,5,17,16,2,17,10,13] []
    (by decide +kernel) rfl

private theorem checkedNode3854 :
    Dead 2 [2,8,11,15,13,6,15,2,7] = true :=
  dead_succ_of_cover 1 [2,8,11,15,13,6,15,2,7] [[1,4,5,17,16,2,17,10,13]]
    (by decide +kernel) (dead_all_cons checkedNode3853 rfl)

private theorem checkedNode3855 :
    Dead 3 [4,17,3,12,7,14,10,5,14] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,14,10,5,14] [[2,8,11,15,13,6,15,2,7]]
    (by decide +kernel) (dead_all_cons checkedNode3854 rfl)

private theorem checkedNode3856 :
    Dead 4 [9,14,8,4,16,9,1,12,8] = true :=
  dead_succ_of_cover 3 [9,14,8,4,16,9,1,12,8] [[4,17,3,12,7,9,10,15,13],[4,17,3,12,7,14,10,5,14]]
    (by decide +kernel) (dead_all_cons checkedNode3785 (dead_all_cons checkedNode3855 rfl))

private theorem checkedNode3857 :
    Dead 3 [4,17,3,12,7,9,10,15,18] = true :=
  dead_succ_of_cover 2 [4,17,3,12,7,9,10,15,18] [[2,8,11,15,13,9,4,17,18]]
    (by decide +kernel) (dead_all_cons checkedNode3793 rfl)

private theorem checkedNode3858 :
    Dead 4 [9,14,8,4,16,9,1,12,17] = true :=
  dead_succ_of_cover 3 [9,14,8,4,16,9,1,12,17] [[4,17,3,12,7,9,10,15,18],[4,17,3,12,7,14,10,5,18]]
    (by decide +kernel) (dead_all_cons checkedNode3857 (dead_all_cons checkedNode3797 rfl))

private theorem checkedNode3859 :
    Dead 1 [1,4,5,18,18,12,14,9,13] = true :=
  dead_succ_of_cover 0 [1,4,5,18,18,12,14,9,13] []
    (by decide +kernel) rfl

private theorem checkedNode3860 :
    Dead 2 [2,8,11,17,18,6,10,0,7] = true :=
  dead_succ_of_cover 1 [2,8,11,17,18,6,10,0,7] [[1,4,5,18,18,12,14,9,13]]
    (by decide +kernel) (dead_all_cons checkedNode3859 rfl)

private theorem checkedNode3861 :
    Dead 3 [4,17,3,16,17,14,0,1,14] = true :=
  dead_succ_of_cover 2 [4,17,3,16,17,14,0,1,14] [[2,8,11,17,18,6,10,0,7]]
    (by decide +kernel) (dead_all_cons checkedNode3860 rfl)

private theorem checkedNode3862 :
    Dead 4 [9,14,8,13,16,9,1,3,8] = true :=
  dead_succ_of_cover 3 [9,14,8,13,16,9,1,3,8] [[4,17,3,16,17,14,0,1,14]]
    (by decide +kernel) (dead_all_cons checkedNode3861 rfl)

private theorem checkedNode3863 :
    Dead 4 [9,14,8,13,16,9,1,3,17] = true :=
  dead_succ_of_cover 3 [9,14,8,13,16,9,1,3,17] [[4,17,3,16,17,14,0,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode3805 rfl)

private theorem checkedNode3864 :
    Dead 2 [2,8,11,17,18,6,10,2,12] = true :=
  dead_succ_of_cover 1 [2,8,11,17,18,6,10,2,12] [[1,4,5,18,18,12,14,10,15]]
    (by decide +kernel) (dead_all_cons checkedNode3807 rfl)

private theorem checkedNode3865 :
    Dead 3 [4,17,3,16,17,14,0,6,4] = true :=
  dead_succ_of_cover 2 [4,17,3,16,17,14,0,6,4] [[2,8,11,17,18,6,10,2,12]]
    (by decide +kernel) (dead_all_cons checkedNode3864 rfl)

private theorem checkedNode3866 :
    Dead 4 [9,14,8,13,16,9,1,12,8] = true :=
  dead_succ_of_cover 3 [9,14,8,13,16,9,1,12,8] [[4,17,3,16,17,14,0,6,4]]
    (by decide +kernel) (dead_all_cons checkedNode3865 rfl)

private theorem checkedNode3867 :
    Dead 4 [9,14,8,13,16,9,1,12,17] = true :=
  dead_succ_of_cover 3 [9,14,8,13,16,9,1,12,17] [[4,17,3,16,17,14,0,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode3813 rfl)

private theorem checkedNode3868 :
    Dead 4 [9,14,17,4,16,9,1,3,8] = true :=
  dead_succ_of_cover 3 [9,14,17,4,16,9,1,3,8] [[4,17,8,2,8,4,10,11,3]]
    (by decide +kernel) (dead_all_cons checkedNode3817 rfl)

private theorem checkedNode3869 :
    Dead 2 [2,8,14,0,14,1,15,5,4] = true :=
  dead_succ_of_cover 1 [2,8,14,0,14,1,15,5,4] [[1,4,7,0,7,0,17,12,1]]
    (by decide +kernel) (dead_all_cons checkedNode3819 rfl)

private theorem checkedNode3870 :
    Dead 3 [4,17,8,2,8,4,10,11,8] = true :=
  dead_succ_of_cover 2 [4,17,8,2,8,4,10,11,8] [[2,8,14,0,14,1,15,5,4]]
    (by decide +kernel) (dead_all_cons checkedNode3869 rfl)

private theorem checkedNode3871 :
    Dead 4 [9,14,17,4,16,9,1,3,17] = true :=
  dead_succ_of_cover 3 [9,14,17,4,16,9,1,3,17] [[4,17,8,2,8,4,10,11,8]]
    (by decide +kernel) (dead_all_cons checkedNode3870 rfl)

private theorem checkedNode3872 :
    Dead 4 [9,14,17,4,16,9,1,12,8] = true :=
  dead_succ_of_cover 3 [9,14,17,4,16,9,1,12,8] [[4,17,8,2,8,4,10,15,13]]
    (by decide +kernel) (dead_all_cons checkedNode3825 rfl)

private theorem checkedNode3873 :
    Dead 1 [1,4,7,0,7,0,17,13,4] = true :=
  dead_succ_of_cover 0 [1,4,7,0,7,0,17,13,4] []
    (by decide +kernel) rfl

private theorem checkedNode3874 :
    Dead 1 [1,4,7,0,7,0,17,13,9] = true :=
  dead_succ_of_cover 0 [1,4,7,0,7,0,17,13,9] []
    (by decide +kernel) rfl

private theorem checkedNode3875 :
    Dead 2 [2,8,14,0,14,1,15,7,9] = true :=
  dead_succ_of_cover 1 [2,8,14,0,14,1,15,7,9] [[1,4,7,0,7,0,17,13,4],[1,4,7,0,7,0,17,13,9]]
    (by decide +kernel) (dead_all_cons checkedNode3873 (dead_all_cons checkedNode3874 rfl))

private theorem checkedNode3876 :
    Dead 3 [4,17,8,2,8,4,10,15,18] = true :=
  dead_succ_of_cover 2 [4,17,8,2,8,4,10,15,18] [[2,8,14,0,14,1,15,7,9]]
    (by decide +kernel) (dead_all_cons checkedNode3875 rfl)

private theorem checkedNode3877 :
    Dead 4 [9,14,17,4,16,9,1,12,17] = true :=
  dead_succ_of_cover 3 [9,14,17,4,16,9,1,12,17] [[4,17,8,2,8,4,10,15,18]]
    (by decide +kernel) (dead_all_cons checkedNode3876 rfl)

private theorem checkedNode3878 :
    Dead 3 [4,17,8,6,18,9,0,1,14] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,9,0,1,14] []
    (by decide +kernel) rfl

private theorem checkedNode3879 :
    Dead 4 [9,14,17,13,16,9,1,3,8] = true :=
  dead_succ_of_cover 3 [9,14,17,13,16,9,1,3,8] [[4,17,8,6,18,4,0,11,13],[4,17,8,6,18,9,0,1,14]]
    (by decide +kernel) (dead_all_cons checkedNode3831 (dead_all_cons checkedNode3878 rfl))

private theorem checkedNode3880 :
    Dead 3 [4,17,8,6,18,4,0,11,18] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,4,0,11,18] []
    (by decide +kernel) rfl

private theorem checkedNode3881 :
    Dead 4 [9,14,17,13,16,9,1,3,17] = true :=
  dead_succ_of_cover 3 [9,14,17,13,16,9,1,3,17] [[4,17,8,6,18,4,0,11,18],[4,17,8,6,18,9,0,1,18]]
    (by decide +kernel) (dead_all_cons checkedNode3880 (dead_all_cons checkedNode3835 rfl))

private theorem checkedNode3882 :
    Dead 3 [4,17,8,6,18,9,0,6,4] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,9,0,6,4] []
    (by decide +kernel) rfl

private theorem checkedNode3883 :
    Dead 4 [9,14,17,13,16,9,1,12,8] = true :=
  dead_succ_of_cover 3 [9,14,17,13,16,9,1,12,8] [[4,17,8,6,18,4,0,16,3],[4,17,8,6,18,9,0,6,4]]
    (by decide +kernel) (dead_all_cons checkedNode3837 (dead_all_cons checkedNode3882 rfl))

private theorem checkedNode3884 :
    Dead 3 [4,17,8,6,18,4,0,16,8] = true :=
  dead_succ_of_cover 2 [4,17,8,6,18,4,0,16,8] []
    (by decide +kernel) rfl

private theorem checkedNode3885 :
    Dead 4 [9,14,17,13,16,9,1,12,17] = true :=
  dead_succ_of_cover 3 [9,14,17,13,16,9,1,12,17] [[4,17,8,6,18,4,0,16,8],[4,17,8,6,18,9,0,6,8]]
    (by decide +kernel) (dead_all_cons checkedNode3884 (dead_all_cons checkedNode3841 rfl))

private theorem checkedNode3886 :
    Dead 5 [10,4,13,12,11,6,11,4,11] = true :=
  dead_succ_of_cover 4 [10,4,13,12,11,6,11,4,11] [[5,2,6,16,5,3,5,12,5],[9,14,8,4,16,9,1,3,8],[9,14,8,4,16,9,1,3,17],[9,14,8,4,16,9,1,12,8],[9,14,8,4,16,9,1,12,17],[9,14,8,13,16,9,1,3,8],[9,14,8,13,16,9,1,3,17],[9,14,8,13,16,9,1,12,8],[9,14,8,13,16,9,1,12,17],[9,14,17,4,16,9,1,3,8],[9,14,17,4,16,9,1,3,17],[9,14,17,4,16,9,1,12,8],[9,14,17,4,16,9,1,12,17],[9,14,17,13,16,9,1,3,8],[9,14,17,13,16,9,1,3,17],[9,14,17,13,16,9,1,12,8],[9,14,17,13,16,9,1,12,17]]
    (by decide +kernel) (dead_all_cons checkedNode3846 (dead_all_cons checkedNode3849 (dead_all_cons checkedNode3852 (dead_all_cons checkedNode3856 (dead_all_cons checkedNode3858 (dead_all_cons checkedNode3862 (dead_all_cons checkedNode3863 (dead_all_cons checkedNode3866 (dead_all_cons checkedNode3867 (dead_all_cons checkedNode3868 (dead_all_cons checkedNode3871 (dead_all_cons checkedNode3872 (dead_all_cons checkedNode3877 (dead_all_cons checkedNode3879 (dead_all_cons checkedNode3881 (dead_all_cons checkedNode3883 (dead_all_cons checkedNode3885 rfl)))))))))))))))))

private def fourPart00 : List (List Nat) :=
  [[10,4,4,3,2,6,2,4,1],
   [10,4,4,3,2,6,2,4,2],
   [10,4,4,3,2,6,2,4,10],
   [10,4,4,3,2,6,2,4,11],
   [10,4,4,3,2,6,2,8,1],
   [10,4,4,3,2,6,2,8,2],
   [10,4,4,3,2,6,2,8,3],
   [10,4,4,3,2,6,2,8,10],
   [10,4,4,3,2,6,2,8,11],
   [10,4,4,3,2,6,2,8,12],
   [10,4,4,3,2,6,2,9,3],
   [10,4,4,3,2,6,2,9,4],
   [10,4,4,3,2,6,2,13,1],
   [10,4,4,3,2,6,2,13,2],
   [10,4,4,3,2,6,2,13,10],
   [10,4,4,3,2,6,2,13,11],
   [10,4,4,3,2,6,2,17,1],
   [10,4,4,3,2,6,2,17,2],
   [10,4,4,3,2,6,2,17,3],
   [10,4,4,3,2,6,2,17,10],
   [10,4,4,3,2,6,2,17,11],
   [10,4,4,3,2,6,2,17,12],
   [10,4,4,3,2,6,2,18,3],
   [10,4,4,3,2,6,2,18,4],
   [10,4,4,3,2,6,2,18,12],
   [10,4,4,3,2,6,2,18,13],
   [10,4,4,3,2,6,11,4,1],
   [10,4,4,3,2,6,11,4,2],
   [10,4,4,3,2,6,11,4,10],
   [10,4,4,3,2,6,11,4,11],
   [10,4,4,3,2,6,11,8,1],
   [10,4,4,3,2,6,11,8,2]]

private theorem checked_fourPart00 :
    fourPart00.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0003 (dead_all_cons checkedNode0006 (dead_all_cons checkedNode0010 (dead_all_cons checkedNode0011 (dead_all_cons checkedNode0015 (dead_all_cons checkedNode0018 (dead_all_cons checkedNode0019 (dead_all_cons checkedNode0023 (dead_all_cons checkedNode0024 (dead_all_cons checkedNode0026 (dead_all_cons checkedNode0033 (dead_all_cons checkedNode0035 (dead_all_cons checkedNode0040 (dead_all_cons checkedNode0044 (dead_all_cons checkedNode0048 (dead_all_cons checkedNode0049 (dead_all_cons checkedNode0053 (dead_all_cons checkedNode0057 (dead_all_cons checkedNode0058 (dead_all_cons checkedNode0062 (dead_all_cons checkedNode0063 (dead_all_cons checkedNode0065 (dead_all_cons checkedNode0069 (dead_all_cons checkedNode0071 (dead_all_cons checkedNode0075 (dead_all_cons checkedNode0076 (dead_all_cons checkedNode0080 (dead_all_cons checkedNode0081 (dead_all_cons checkedNode0085 (dead_all_cons checkedNode0088 (dead_all_cons checkedNode0092 (dead_all_cons checkedNode0093 rfl))))))))))))))))))))))))))))))))

private def fourPart01 : List (List Nat) :=
  [[10,4,4,3,2,6,11,8,3],
   [10,4,4,3,2,6,11,8,10],
   [10,4,4,3,2,6,11,8,11],
   [10,4,4,3,2,6,11,8,12],
   [10,4,4,3,2,6,11,13,1],
   [10,4,4,3,2,6,11,13,2],
   [10,4,4,3,2,6,11,13,10],
   [10,4,4,3,2,6,11,13,11],
   [10,4,4,3,2,6,11,17,1],
   [10,4,4,3,2,6,11,17,2],
   [10,4,4,3,2,6,11,17,3],
   [10,4,4,3,2,6,11,17,10],
   [10,4,4,3,2,6,11,17,11],
   [10,4,4,3,2,6,11,17,12],
   [10,4,4,3,2,6,11,18,3],
   [10,4,4,3,2,6,11,18,4],
   [10,4,4,3,2,6,11,18,12],
   [10,4,4,3,2,6,11,18,13],
   [10,4,4,3,2,15,11,4,10],
   [10,4,4,3,2,15,11,4,11],
   [10,4,4,3,2,15,11,8,3],
   [10,4,4,3,2,15,11,8,10],
   [10,4,4,3,2,15,11,8,11],
   [10,4,4,3,2,15,11,8,12],
   [10,4,4,3,11,6,2,4,1],
   [10,4,4,3,11,6,2,4,2],
   [10,4,4,3,11,6,2,4,10],
   [10,4,4,3,11,6,2,4,11],
   [10,4,4,3,11,6,2,8,1],
   [10,4,4,3,11,6,2,8,2],
   [10,4,4,3,11,6,2,8,3],
   [10,4,4,3,11,6,2,8,10]]

private theorem checked_fourPart01 :
    fourPart01.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0096 (dead_all_cons checkedNode0100 (dead_all_cons checkedNode0103 (dead_all_cons checkedNode0104 (dead_all_cons checkedNode0108 (dead_all_cons checkedNode0109 (dead_all_cons checkedNode0113 (dead_all_cons checkedNode0117 (dead_all_cons checkedNode0122 (dead_all_cons checkedNode0123 (dead_all_cons checkedNode0127 (dead_all_cons checkedNode0130 (dead_all_cons checkedNode0134 (dead_all_cons checkedNode0135 (dead_all_cons checkedNode0139 (dead_all_cons checkedNode0140 (dead_all_cons checkedNode0144 (dead_all_cons checkedNode0146 (dead_all_cons checkedNode0150 (dead_all_cons checkedNode0153 (dead_all_cons checkedNode0157 (dead_all_cons checkedNode0161 (dead_all_cons checkedNode0164 (dead_all_cons checkedNode0165 (dead_all_cons checkedNode0169 (dead_all_cons checkedNode0170 (dead_all_cons checkedNode0174 (dead_all_cons checkedNode0176 (dead_all_cons checkedNode0180 (dead_all_cons checkedNode0181 (dead_all_cons checkedNode0183 (dead_all_cons checkedNode0187 rfl))))))))))))))))))))))))))))))))

private def fourPart02 : List (List Nat) :=
  [[10,4,4,3,11,6,2,8,11],
   [10,4,4,3,11,6,2,8,12],
   [10,4,4,3,11,6,2,9,3],
   [10,4,4,3,11,6,2,9,4],
   [10,4,4,3,11,6,2,13,1],
   [10,4,4,3,11,6,2,13,2],
   [10,4,4,3,11,6,2,13,10],
   [10,4,4,3,11,6,2,13,11],
   [10,4,4,3,11,6,2,17,1],
   [10,4,4,3,11,6,2,17,2],
   [10,4,4,3,11,6,2,17,3],
   [10,4,4,3,11,6,2,17,10],
   [10,4,4,3,11,6,2,17,11],
   [10,4,4,3,11,6,2,17,12],
   [10,4,4,3,11,6,2,18,3],
   [10,4,4,3,11,6,2,18,4],
   [10,4,4,3,11,6,2,18,12],
   [10,4,4,3,11,6,2,18,13],
   [10,4,4,3,11,6,11,4,1],
   [10,4,4,3,11,6,11,4,2],
   [10,4,4,3,11,6,11,4,10],
   [10,4,4,3,11,6,11,4,11],
   [10,4,4,3,11,6,11,8,1],
   [10,4,4,3,11,6,11,8,2],
   [10,4,4,3,11,6,11,8,3],
   [10,4,4,3,11,6,11,8,10],
   [10,4,4,3,11,6,11,8,11],
   [10,4,4,3,11,6,11,8,12],
   [10,4,4,3,11,6,11,13,1],
   [10,4,4,3,11,6,11,13,2],
   [10,4,4,3,11,6,11,13,10],
   [10,4,4,3,11,6,11,13,11]]

private theorem checked_fourPart02 :
    fourPart02.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0189 (dead_all_cons checkedNode0190 (dead_all_cons checkedNode0194 (dead_all_cons checkedNode0195 (dead_all_cons checkedNode0199 (dead_all_cons checkedNode0200 (dead_all_cons checkedNode0204 (dead_all_cons checkedNode0206 (dead_all_cons checkedNode0210 (dead_all_cons checkedNode0211 (dead_all_cons checkedNode0213 (dead_all_cons checkedNode0217 (dead_all_cons checkedNode0219 (dead_all_cons checkedNode0220 (dead_all_cons checkedNode0224 (dead_all_cons checkedNode0225 (dead_all_cons checkedNode0229 (dead_all_cons checkedNode0233 (dead_all_cons checkedNode0237 (dead_all_cons checkedNode0240 (dead_all_cons checkedNode0244 (dead_all_cons checkedNode0245 (dead_all_cons checkedNode0249 (dead_all_cons checkedNode0252 (dead_all_cons checkedNode0253 (dead_all_cons checkedNode0257 (dead_all_cons checkedNode0258 (dead_all_cons checkedNode0260 (dead_all_cons checkedNode0264 (dead_all_cons checkedNode0268 (dead_all_cons checkedNode0272 (dead_all_cons checkedNode0273 rfl))))))))))))))))))))))))))))))))

private def fourPart03 : List (List Nat) :=
  [[10,4,4,3,11,6,11,17,1],
   [10,4,4,3,11,6,11,17,2],
   [10,4,4,3,11,6,11,17,3],
   [10,4,4,3,11,6,11,17,10],
   [10,4,4,3,11,6,11,17,11],
   [10,4,4,3,11,6,11,17,12],
   [10,4,4,3,11,6,11,18,3],
   [10,4,4,3,11,6,11,18,4],
   [10,4,4,3,11,6,11,18,12],
   [10,4,4,3,11,6,11,18,13],
   [10,4,4,3,11,15,2,4,1],
   [10,4,4,3,11,15,2,4,2],
   [10,4,4,3,11,15,2,4,10],
   [10,4,4,3,11,15,2,4,11],
   [10,4,4,3,11,15,2,8,10],
   [10,4,4,3,11,15,2,8,11],
   [10,4,4,3,11,15,2,8,12],
   [10,4,4,3,11,15,2,9,3],
   [10,4,4,3,11,15,2,9,4],
   [10,4,4,3,11,15,2,13,1],
   [10,4,4,3,11,15,2,13,2],
   [10,4,4,3,11,15,2,13,10],
   [10,4,4,3,11,15,2,13,11],
   [10,4,4,3,11,15,2,17,1],
   [10,4,4,3,11,15,2,17,2],
   [10,4,4,3,11,15,2,17,3],
   [10,4,4,3,11,15,2,17,10],
   [10,4,4,3,11,15,2,17,11],
   [10,4,4,3,11,15,2,17,12],
   [10,4,4,3,11,15,11,4,10],
   [10,4,4,3,11,15,11,4,11],
   [10,4,4,3,11,15,11,8,2]]

private theorem checked_fourPart03 :
    fourPart03.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0278 (dead_all_cons checkedNode0282 (dead_all_cons checkedNode0283 (dead_all_cons checkedNode0287 (dead_all_cons checkedNode0288 (dead_all_cons checkedNode0290 (dead_all_cons checkedNode0294 (dead_all_cons checkedNode0296 (dead_all_cons checkedNode0300 (dead_all_cons checkedNode0301 (dead_all_cons checkedNode0305 (dead_all_cons checkedNode0306 (dead_all_cons checkedNode0310 (dead_all_cons checkedNode0312 (dead_all_cons checkedNode0316 (dead_all_cons checkedNode0318 (dead_all_cons checkedNode0319 (dead_all_cons checkedNode0326 (dead_all_cons checkedNode0329 (dead_all_cons checkedNode0333 (dead_all_cons checkedNode0334 (dead_all_cons checkedNode0338 (dead_all_cons checkedNode0340 (dead_all_cons checkedNode0344 (dead_all_cons checkedNode0345 (dead_all_cons checkedNode0347 (dead_all_cons checkedNode0351 (dead_all_cons checkedNode0353 (dead_all_cons checkedNode0354 (dead_all_cons checkedNode0358 (dead_all_cons checkedNode0359 (dead_all_cons checkedNode0363 rfl))))))))))))))))))))))))))))))))

private def fourPart04 : List (List Nat) :=
  [[10,4,4,3,11,15,11,8,3],
   [10,4,4,3,11,15,11,8,10],
   [10,4,4,3,11,15,11,8,11],
   [10,4,4,3,11,15,11,8,12],
   [10,4,4,3,11,15,11,13,1],
   [10,4,4,3,11,15,11,13,2],
   [10,4,4,3,11,15,11,13,10],
   [10,4,4,3,11,15,11,13,11],
   [10,4,4,3,11,15,11,17,1],
   [10,4,4,3,11,15,11,17,2],
   [10,4,4,3,11,15,11,17,3],
   [10,4,4,3,11,15,11,17,10],
   [10,4,4,3,11,15,11,17,11],
   [10,4,4,3,11,15,11,17,12],
   [10,4,4,3,11,15,11,18,3],
   [10,4,4,3,11,15,11,18,4],
   [10,4,4,3,11,15,11,18,12],
   [10,4,4,3,11,15,11,18,13],
   [10,4,4,12,2,6,2,4,1],
   [10,4,4,12,2,6,2,4,2],
   [10,4,4,12,2,6,2,4,10],
   [10,4,4,12,2,6,2,4,11],
   [10,4,4,12,2,6,2,8,1],
   [10,4,4,12,2,6,2,8,2],
   [10,4,4,12,2,6,2,8,3],
   [10,4,4,12,2,6,2,8,10],
   [10,4,4,12,2,6,2,8,11],
   [10,4,4,12,2,6,2,8,12],
   [10,4,4,12,2,6,2,9,3],
   [10,4,4,12,2,6,2,9,4],
   [10,4,4,12,2,6,2,13,1],
   [10,4,4,12,2,6,2,13,2]]

private theorem checked_fourPart04 :
    fourPart04.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0364 (dead_all_cons checkedNode0368 (dead_all_cons checkedNode0369 (dead_all_cons checkedNode0371 (dead_all_cons checkedNode0375 (dead_all_cons checkedNode0379 (dead_all_cons checkedNode0383 (dead_all_cons checkedNode0384 (dead_all_cons checkedNode0388 (dead_all_cons checkedNode0392 (dead_all_cons checkedNode0393 (dead_all_cons checkedNode0397 (dead_all_cons checkedNode0398 (dead_all_cons checkedNode0400 (dead_all_cons checkedNode0406 (dead_all_cons checkedNode0410 (dead_all_cons checkedNode0416 (dead_all_cons checkedNode0417 (dead_all_cons checkedNode0422 (dead_all_cons checkedNode0426 (dead_all_cons checkedNode0430 (dead_all_cons checkedNode0431 (dead_all_cons checkedNode0435 (dead_all_cons checkedNode0439 (dead_all_cons checkedNode0440 (dead_all_cons checkedNode0444 (dead_all_cons checkedNode0445 (dead_all_cons checkedNode0447 (dead_all_cons checkedNode0451 (dead_all_cons checkedNode0453 (dead_all_cons checkedNode0457 (dead_all_cons checkedNode0460 rfl))))))))))))))))))))))))))))))))

private def fourPart05 : List (List Nat) :=
  [[10,4,4,12,2,6,2,13,10],
   [10,4,4,12,2,6,2,13,11],
   [10,4,4,12,2,6,2,17,1],
   [10,4,4,12,2,6,2,17,2],
   [10,4,4,12,2,6,2,17,3],
   [10,4,4,12,2,6,2,17,10],
   [10,4,4,12,2,6,2,17,11],
   [10,4,4,12,2,6,2,17,12],
   [10,4,4,12,2,6,2,18,3],
   [10,4,4,12,2,6,2,18,4],
   [10,4,4,12,2,6,2,18,12],
   [10,4,4,12,2,6,2,18,13],
   [10,4,4,12,2,6,11,4,1],
   [10,4,4,12,2,6,11,4,2],
   [10,4,4,12,2,6,11,8,1],
   [10,4,4,12,2,6,11,13,1],
   [10,4,4,12,2,6,11,13,2],
   [10,4,4,12,2,6,11,17,1],
   [10,4,4,12,2,6,11,17,2],
   [10,4,4,12,2,6,11,17,3],
   [10,4,4,12,2,6,11,17,10],
   [10,4,4,12,2,6,11,17,11],
   [10,4,4,12,2,6,11,17,12],
   [10,4,4,12,2,15,2,4,1],
   [10,4,4,12,2,15,2,4,2],
   [10,4,4,12,2,15,2,4,10],
   [10,4,4,12,2,15,2,4,11],
   [10,4,4,12,2,15,2,8,1],
   [10,4,4,12,2,15,2,8,2],
   [10,4,4,12,2,15,2,8,3],
   [10,4,4,12,2,15,2,8,10],
   [10,4,4,12,2,15,2,8,11]]

private theorem checked_fourPart05 :
    fourPart05.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0464 (dead_all_cons checkedNode0465 (dead_all_cons checkedNode0469 (dead_all_cons checkedNode0472 (dead_all_cons checkedNode0473 (dead_all_cons checkedNode0477 (dead_all_cons checkedNode0478 (dead_all_cons checkedNode0480 (dead_all_cons checkedNode0484 (dead_all_cons checkedNode0486 (dead_all_cons checkedNode0490 (dead_all_cons checkedNode0491 (dead_all_cons checkedNode0495 (dead_all_cons checkedNode0496 (dead_all_cons checkedNode0501 (dead_all_cons checkedNode0505 (dead_all_cons checkedNode0506 (dead_all_cons checkedNode0510 (dead_all_cons checkedNode0511 (dead_all_cons checkedNode0514 (dead_all_cons checkedNode0518 (dead_all_cons checkedNode0521 (dead_all_cons checkedNode0522 (dead_all_cons checkedNode0526 (dead_all_cons checkedNode0530 (dead_all_cons checkedNode0534 (dead_all_cons checkedNode0535 (dead_all_cons checkedNode0539 (dead_all_cons checkedNode0543 (dead_all_cons checkedNode0544 (dead_all_cons checkedNode0548 (dead_all_cons checkedNode0549 rfl))))))))))))))))))))))))))))))))

private def fourPart06 : List (List Nat) :=
  [[10,4,4,12,2,15,2,8,12],
   [10,4,4,12,2,15,2,9,3],
   [10,4,4,12,2,15,2,9,4],
   [10,4,4,12,2,15,2,13,1],
   [10,4,4,12,2,15,2,13,2],
   [10,4,4,12,2,15,2,13,10],
   [10,4,4,12,2,15,2,13,11],
   [10,4,4,12,2,15,2,17,1],
   [10,4,4,12,2,15,2,17,2],
   [10,4,4,12,2,15,2,17,3],
   [10,4,4,12,2,15,2,17,10],
   [10,4,4,12,2,15,2,17,11],
   [10,4,4,12,2,15,2,17,12],
   [10,4,4,12,2,15,2,18,3],
   [10,4,4,12,2,15,2,18,4],
   [10,4,4,12,2,15,2,18,12],
   [10,4,4,12,2,15,2,18,13],
   [10,4,4,12,2,15,11,4,1],
   [10,4,4,12,2,15,11,4,2],
   [10,4,4,12,2,15,11,4,10],
   [10,4,4,12,2,15,11,4,11],
   [10,4,4,12,2,15,11,8,1],
   [10,4,4,12,2,15,11,8,2],
   [10,4,4,12,2,15,11,8,3],
   [10,4,4,12,2,15,11,8,10],
   [10,4,4,12,2,15,11,8,11],
   [10,4,4,12,2,15,11,8,12],
   [10,4,4,12,2,15,11,13,1],
   [10,4,4,12,2,15,11,13,2],
   [10,4,4,12,2,15,11,13,10],
   [10,4,4,12,2,15,11,13,11],
   [10,4,4,12,2,15,11,17,1]]

private theorem checked_fourPart06 :
    fourPart06.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0551 (dead_all_cons checkedNode0558 (dead_all_cons checkedNode0560 (dead_all_cons checkedNode0564 (dead_all_cons checkedNode0567 (dead_all_cons checkedNode0571 (dead_all_cons checkedNode0572 (dead_all_cons checkedNode0576 (dead_all_cons checkedNode0579 (dead_all_cons checkedNode0580 (dead_all_cons checkedNode0584 (dead_all_cons checkedNode0585 (dead_all_cons checkedNode0587 (dead_all_cons checkedNode0591 (dead_all_cons checkedNode0593 (dead_all_cons checkedNode0597 (dead_all_cons checkedNode0598 (dead_all_cons checkedNode0602 (dead_all_cons checkedNode0603 (dead_all_cons checkedNode0607 (dead_all_cons checkedNode0611 (dead_all_cons checkedNode0615 (dead_all_cons checkedNode0616 (dead_all_cons checkedNode0620 (dead_all_cons checkedNode0623 (dead_all_cons checkedNode0627 (dead_all_cons checkedNode0628 (dead_all_cons checkedNode0633 (dead_all_cons checkedNode0634 (dead_all_cons checkedNode0638 (dead_all_cons checkedNode0641 (dead_all_cons checkedNode0645 rfl))))))))))))))))))))))))))))))))

private def fourPart07 : List (List Nat) :=
  [[10,4,4,12,2,15,11,17,2],
   [10,4,4,12,2,15,11,17,3],
   [10,4,4,12,2,15,11,17,10],
   [10,4,4,12,2,15,11,17,11],
   [10,4,4,12,2,15,11,17,12],
   [10,4,4,12,2,15,11,18,3],
   [10,4,4,12,2,15,11,18,4],
   [10,4,4,12,2,15,11,18,12],
   [10,4,4,12,2,15,11,18,13],
   [10,4,4,12,11,6,2,13,1],
   [10,4,4,12,11,6,2,13,2],
   [10,4,4,12,11,6,2,13,10],
   [10,4,4,12,11,6,2,13,11],
   [10,4,4,12,11,6,11,8,2],
   [10,4,4,12,11,6,11,8,3],
   [10,4,4,12,11,6,11,8,10],
   [10,4,4,12,11,6,11,8,11],
   [10,4,4,12,11,6,11,8,12],
   [10,4,4,12,11,6,11,17,1],
   [10,4,4,12,11,6,11,17,2],
   [10,4,4,12,11,6,11,17,3],
   [10,4,4,12,11,6,11,17,10],
   [10,4,4,12,11,6,11,17,11],
   [10,4,4,12,11,6,11,17,12],
   [10,4,4,12,11,6,11,18,3],
   [10,4,4,12,11,6,11,18,4],
   [10,4,4,12,11,6,11,18,12],
   [10,4,4,12,11,6,11,18,13],
   [10,4,4,12,11,15,2,8,1],
   [10,4,4,12,11,15,2,8,2],
   [10,4,4,12,11,15,2,8,3],
   [10,4,4,12,11,15,2,8,10]]

private theorem checked_fourPart07 :
    fourPart07.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0646 (dead_all_cons checkedNode0649 (dead_all_cons checkedNode0653 (dead_all_cons checkedNode0656 (dead_all_cons checkedNode0657 (dead_all_cons checkedNode0661 (dead_all_cons checkedNode0662 (dead_all_cons checkedNode0666 (dead_all_cons checkedNode0668 (dead_all_cons checkedNode0672 (dead_all_cons checkedNode0673 (dead_all_cons checkedNode0677 (dead_all_cons checkedNode0679 (dead_all_cons checkedNode0683 (dead_all_cons checkedNode0684 (dead_all_cons checkedNode0688 (dead_all_cons checkedNode0689 (dead_all_cons checkedNode0691 (dead_all_cons checkedNode0695 (dead_all_cons checkedNode0698 (dead_all_cons checkedNode0699 (dead_all_cons checkedNode0703 (dead_all_cons checkedNode0704 (dead_all_cons checkedNode0706 (dead_all_cons checkedNode0710 (dead_all_cons checkedNode0712 (dead_all_cons checkedNode0716 (dead_all_cons checkedNode0717 (dead_all_cons checkedNode0721 (dead_all_cons checkedNode0722 (dead_all_cons checkedNode0724 (dead_all_cons checkedNode0728 rfl))))))))))))))))))))))))))))))))

private def fourPart08 : List (List Nat) :=
  [[10,4,4,12,11,15,2,8,11],
   [10,4,4,12,11,15,2,8,12],
   [10,4,4,12,11,15,2,9,3],
   [10,4,4,12,11,15,2,9,4],
   [10,4,4,12,11,15,11,8,1],
   [10,4,4,12,11,15,11,13,1],
   [10,4,4,12,11,15,11,13,2],
   [10,4,4,12,11,15,11,17,1],
   [10,4,4,12,11,15,11,17,2],
   [10,4,4,12,11,15,11,17,3],
   [10,4,4,12,11,15,11,17,10],
   [10,4,4,12,11,15,11,17,11],
   [10,4,4,12,11,15,11,17,12],
   [10,4,4,12,11,15,11,18,3],
   [10,4,4,12,11,15,11,18,4],
   [10,4,4,12,11,15,11,18,12],
   [10,4,4,12,11,15,11,18,13],
   [10,4,13,3,2,6,2,4,1],
   [10,4,13,3,2,6,2,4,2],
   [10,4,13,3,2,6,2,4,10],
   [10,4,13,3,2,6,2,4,11],
   [10,4,13,3,2,6,2,8,1],
   [10,4,13,3,2,6,2,8,2],
   [10,4,13,3,2,6,2,8,3],
   [10,4,13,3,2,6,2,8,10],
   [10,4,13,3,2,6,2,8,11],
   [10,4,13,3,2,6,2,8,12],
   [10,4,13,3,2,6,2,9,3],
   [10,4,13,3,2,6,2,9,4],
   [10,4,13,3,2,6,2,13,1],
   [10,4,13,3,2,6,2,13,2],
   [10,4,13,3,2,6,2,13,10]]

private theorem checked_fourPart08 :
    fourPart08.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0730 (dead_all_cons checkedNode0731 (dead_all_cons checkedNode0735 (dead_all_cons checkedNode0736 (dead_all_cons checkedNode0740 (dead_all_cons checkedNode0745 (dead_all_cons checkedNode0748 (dead_all_cons checkedNode0752 (dead_all_cons checkedNode0755 (dead_all_cons checkedNode0756 (dead_all_cons checkedNode0760 (dead_all_cons checkedNode0761 (dead_all_cons checkedNode0763 (dead_all_cons checkedNode0767 (dead_all_cons checkedNode0769 (dead_all_cons checkedNode0773 (dead_all_cons checkedNode0774 (dead_all_cons checkedNode0778 (dead_all_cons checkedNode0779 (dead_all_cons checkedNode0783 (dead_all_cons checkedNode0786 (dead_all_cons checkedNode0790 (dead_all_cons checkedNode0791 (dead_all_cons checkedNode0794 (dead_all_cons checkedNode0798 (dead_all_cons checkedNode0801 (dead_all_cons checkedNode0802 (dead_all_cons checkedNode0806 (dead_all_cons checkedNode0807 (dead_all_cons checkedNode0811 (dead_all_cons checkedNode0812 (dead_all_cons checkedNode0816 rfl))))))))))))))))))))))))))))))))

private def fourPart09 : List (List Nat) :=
  [[10,4,13,3,2,6,2,13,11],
   [10,4,13,3,2,6,2,17,1],
   [10,4,13,3,2,6,2,17,2],
   [10,4,13,3,2,6,2,17,3],
   [10,4,13,3,2,6,2,17,10],
   [10,4,13,3,2,6,2,17,11],
   [10,4,13,3,2,6,2,17,12],
   [10,4,13,3,2,6,2,18,3],
   [10,4,13,3,2,6,2,18,4],
   [10,4,13,3,2,6,2,18,12],
   [10,4,13,3,2,6,2,18,13],
   [10,4,13,3,2,6,11,4,1],
   [10,4,13,3,2,6,11,4,2],
   [10,4,13,3,2,6,11,4,10],
   [10,4,13,3,2,6,11,4,11],
   [10,4,13,3,2,6,11,8,1],
   [10,4,13,3,2,6,11,8,2],
   [10,4,13,3,2,6,11,8,3],
   [10,4,13,3,2,6,11,8,10],
   [10,4,13,3,2,6,11,8,11],
   [10,4,13,3,2,6,11,8,12],
   [10,4,13,3,2,6,11,13,1],
   [10,4,13,3,2,6,11,13,2],
   [10,4,13,3,2,6,11,13,10],
   [10,4,13,3,2,6,11,13,11],
   [10,4,13,3,2,6,11,17,1],
   [10,4,13,3,2,6,11,17,2],
   [10,4,13,3,2,6,11,17,3],
   [10,4,13,3,2,6,11,17,10],
   [10,4,13,3,2,6,11,17,11],
   [10,4,13,3,2,6,11,17,12],
   [10,4,13,3,2,6,11,18,3]]

private theorem checked_fourPart09 :
    fourPart09.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0820 (dead_all_cons checkedNode0825 (dead_all_cons checkedNode0826 (dead_all_cons checkedNode0830 (dead_all_cons checkedNode0833 (dead_all_cons checkedNode0837 (dead_all_cons checkedNode0838 (dead_all_cons checkedNode0842 (dead_all_cons checkedNode0843 (dead_all_cons checkedNode0847 (dead_all_cons checkedNode0849 (dead_all_cons checkedNode0853 (dead_all_cons checkedNode0855 (dead_all_cons checkedNode0859 (dead_all_cons checkedNode0860 (dead_all_cons checkedNode0864 (dead_all_cons checkedNode0866 (dead_all_cons checkedNode0867 (dead_all_cons checkedNode0871 (dead_all_cons checkedNode0872 (dead_all_cons checkedNode0875 (dead_all_cons checkedNode0879 (dead_all_cons checkedNode0881 (dead_all_cons checkedNode0885 (dead_all_cons checkedNode0886 (dead_all_cons checkedNode0890 (dead_all_cons checkedNode0892 (dead_all_cons checkedNode0893 (dead_all_cons checkedNode0897 (dead_all_cons checkedNode0898 (dead_all_cons checkedNode0902 (dead_all_cons checkedNode0906 rfl))))))))))))))))))))))))))))))))

private def fourPart10 : List (List Nat) :=
  [[10,4,13,3,2,6,11,18,4],
   [10,4,13,3,2,6,11,18,12],
   [10,4,13,3,2,6,11,18,13],
   [10,4,13,3,2,15,11,4,1],
   [10,4,13,3,2,15,11,4,2],
   [10,4,13,3,2,15,11,4,10],
   [10,4,13,3,2,15,11,4,11],
   [10,4,13,3,2,15,11,8,1],
   [10,4,13,3,2,15,11,8,2],
   [10,4,13,3,2,15,11,8,3],
   [10,4,13,3,2,15,11,8,10],
   [10,4,13,3,2,15,11,8,11],
   [10,4,13,3,2,15,11,8,12],
   [10,4,13,3,2,15,11,13,1],
   [10,4,13,3,2,15,11,13,2],
   [10,4,13,3,2,15,11,13,10],
   [10,4,13,3,2,15,11,13,11],
   [10,4,13,3,2,15,11,17,1],
   [10,4,13,3,2,15,11,17,2],
   [10,4,13,3,2,15,11,17,3],
   [10,4,13,3,2,15,11,17,10],
   [10,4,13,3,2,15,11,17,11],
   [10,4,13,3,2,15,11,17,12],
   [10,4,13,3,2,15,11,18,3],
   [10,4,13,3,2,15,11,18,4],
   [10,4,13,3,2,15,11,18,12],
   [10,4,13,3,2,15,11,18,13],
   [10,4,13,3,11,6,2,8,1],
   [10,4,13,3,11,6,2,8,2],
   [10,4,13,3,11,6,2,8,3],
   [10,4,13,3,11,6,2,8,10],
   [10,4,13,3,11,6,2,8,11]]

private theorem checked_fourPart10 :
    fourPart10.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0909 (dead_all_cons checkedNode0913 (dead_all_cons checkedNode0914 (dead_all_cons checkedNode0918 (dead_all_cons checkedNode0920 (dead_all_cons checkedNode0924 (dead_all_cons checkedNode0925 (dead_all_cons checkedNode0929 (dead_all_cons checkedNode0931 (dead_all_cons checkedNode0932 (dead_all_cons checkedNode0936 (dead_all_cons checkedNode0937 (dead_all_cons checkedNode0940 (dead_all_cons checkedNode0944 (dead_all_cons checkedNode0946 (dead_all_cons checkedNode0950 (dead_all_cons checkedNode0951 (dead_all_cons checkedNode0955 (dead_all_cons checkedNode0957 (dead_all_cons checkedNode0958 (dead_all_cons checkedNode0962 (dead_all_cons checkedNode0963 (dead_all_cons checkedNode0967 (dead_all_cons checkedNode0971 (dead_all_cons checkedNode0974 (dead_all_cons checkedNode0978 (dead_all_cons checkedNode0979 (dead_all_cons checkedNode0983 (dead_all_cons checkedNode0986 (dead_all_cons checkedNode0987 (dead_all_cons checkedNode0991 (dead_all_cons checkedNode0992 rfl))))))))))))))))))))))))))))))))

private def fourPart11 : List (List Nat) :=
  [[10,4,13,3,11,6,2,8,12],
   [10,4,13,3,11,6,2,9,3],
   [10,4,13,3,11,6,2,9,4],
   [10,4,13,3,11,6,2,17,2],
   [10,4,13,3,11,6,2,17,3],
   [10,4,13,3,11,6,2,17,10],
   [10,4,13,3,11,6,2,17,11],
   [10,4,13,3,11,6,2,17,12],
   [10,4,13,3,11,6,2,18,3],
   [10,4,13,3,11,6,2,18,4],
   [10,4,13,3,11,6,2,18,12],
   [10,4,13,3,11,6,2,18,13],
   [10,4,13,3,11,6,11,4,1],
   [10,4,13,3,11,6,11,4,2],
   [10,4,13,3,11,6,11,4,10],
   [10,4,13,3,11,6,11,4,11],
   [10,4,13,3,11,6,11,13,10],
   [10,4,13,3,11,6,11,13,11],
   [10,4,13,3,11,15,2,4,10],
   [10,4,13,3,11,15,2,4,11],
   [10,4,13,3,11,15,2,17,1],
   [10,4,13,3,11,15,2,17,2],
   [10,4,13,3,11,15,2,17,3],
   [10,4,13,3,11,15,2,17,10],
   [10,4,13,3,11,15,2,17,11],
   [10,4,13,3,11,15,2,17,12],
   [10,4,13,3,11,15,2,18,3],
   [10,4,13,3,11,15,2,18,4],
   [10,4,13,3,11,15,2,18,12],
   [10,4,13,3,11,15,2,18,13],
   [10,4,13,3,11,15,11,4,10],
   [10,4,13,3,11,15,11,4,11]]

private theorem checked_fourPart11 :
    fourPart11.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode0994 (dead_all_cons checkedNode1001 (dead_all_cons checkedNode1003 (dead_all_cons checkedNode1007 (dead_all_cons checkedNode1008 (dead_all_cons checkedNode1012 (dead_all_cons checkedNode1013 (dead_all_cons checkedNode1015 (dead_all_cons checkedNode1019 (dead_all_cons checkedNode1021 (dead_all_cons checkedNode1025 (dead_all_cons checkedNode1026 (dead_all_cons checkedNode1030 (dead_all_cons checkedNode1031 (dead_all_cons checkedNode1035 (dead_all_cons checkedNode1038 (dead_all_cons checkedNode1042 (dead_all_cons checkedNode1046 (dead_all_cons checkedNode1050 (dead_all_cons checkedNode1051 (dead_all_cons checkedNode1055 (dead_all_cons checkedNode1059 (dead_all_cons checkedNode1060 (dead_all_cons checkedNode1064 (dead_all_cons checkedNode1065 (dead_all_cons checkedNode1067 (dead_all_cons checkedNode1073 (dead_all_cons checkedNode1077 (dead_all_cons checkedNode1083 (dead_all_cons checkedNode1084 (dead_all_cons checkedNode1088 (dead_all_cons checkedNode1091 rfl))))))))))))))))))))))))))))))))

private def fourPart12 : List (List Nat) :=
  [[10,4,13,3,11,15,11,8,10],
   [10,4,13,3,11,15,11,8,11],
   [10,4,13,3,11,15,11,8,12],
   [10,4,13,3,11,15,11,13,1],
   [10,4,13,3,11,15,11,13,2],
   [10,4,13,3,11,15,11,13,10],
   [10,4,13,3,11,15,11,13,11],
   [10,4,13,12,11,6,2,8,2],
   [10,4,13,12,11,6,2,8,3],
   [10,4,13,12,11,6,2,8,10],
   [10,4,13,12,11,6,2,8,11],
   [10,4,13,12,11,6,2,8,12],
   [10,4,13,12,11,6,2,9,3],
   [10,4,13,12,11,6,2,9,4],
   [10,4,13,12,11,6,2,17,1],
   [10,4,13,12,11,6,2,17,2],
   [10,4,13,12,11,6,2,17,3],
   [10,4,13,12,11,6,2,17,10],
   [10,4,13,12,11,6,2,17,11],
   [10,4,13,12,11,6,2,17,12],
   [10,4,13,12,11,6,2,18,3],
   [10,4,13,12,11,6,2,18,4],
   [10,4,13,12,11,6,2,18,12],
   [10,4,13,12,11,6,2,18,13],
   [10,4,13,12,11,6,11,13,1],
   [10,4,13,12,11,6,11,13,2],
   [10,4,13,12,11,6,11,13,10],
   [10,4,13,12,11,6,11,13,11],
   [10,4,13,12,11,15,2,8,1],
   [10,4,13,12,11,15,2,8,2],
   [10,4,13,12,11,15,2,8,3],
   [10,4,13,12,11,15,2,8,10]]

private theorem checked_fourPart12 :
    fourPart12.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1095 (dead_all_cons checkedNode1098 (dead_all_cons checkedNode1099 (dead_all_cons checkedNode1103 (dead_all_cons checkedNode1104 (dead_all_cons checkedNode1108 (dead_all_cons checkedNode1112 (dead_all_cons checkedNode1116 (dead_all_cons checkedNode1117 (dead_all_cons checkedNode1121 (dead_all_cons checkedNode1122 (dead_all_cons checkedNode1124 (dead_all_cons checkedNode1128 (dead_all_cons checkedNode1130 (dead_all_cons checkedNode1134 (dead_all_cons checkedNode1137 (dead_all_cons checkedNode1138 (dead_all_cons checkedNode1142 (dead_all_cons checkedNode1143 (dead_all_cons checkedNode1145 (dead_all_cons checkedNode1149 (dead_all_cons checkedNode1151 (dead_all_cons checkedNode1155 (dead_all_cons checkedNode1156 (dead_all_cons checkedNode1160 (dead_all_cons checkedNode1161 (dead_all_cons checkedNode1165 (dead_all_cons checkedNode1168 (dead_all_cons checkedNode1172 (dead_all_cons checkedNode1176 (dead_all_cons checkedNode1177 (dead_all_cons checkedNode1181 rfl))))))))))))))))))))))))))))))))

private def fourPart13 : List (List Nat) :=
  [[10,4,13,12,11,15,2,8,11],
   [10,4,13,12,11,15,2,8,12],
   [10,4,13,12,11,15,2,9,3],
   [10,4,13,12,11,15,2,9,4],
   [10,4,13,12,11,15,2,13,1],
   [10,4,13,12,11,15,2,13,2],
   [10,4,13,12,11,15,2,13,10],
   [10,4,13,12,11,15,2,13,11],
   [10,4,13,12,11,15,2,17,1],
   [10,4,13,12,11,15,2,17,2],
   [10,4,13,12,11,15,2,17,3],
   [10,4,13,12,11,15,2,17,10],
   [10,4,13,12,11,15,2,17,11],
   [10,4,13,12,11,15,2,17,12],
   [10,4,13,12,11,15,2,18,3],
   [10,4,13,12,11,15,2,18,4],
   [10,4,13,12,11,15,2,18,12],
   [10,4,13,12,11,15,2,18,13],
   [10,4,13,12,11,15,11,8,1],
   [10,4,13,12,11,15,11,8,2],
   [10,4,13,12,11,15,11,8,3],
   [10,4,13,12,11,15,11,13,10],
   [10,4,13,12,11,15,11,13,11],
   [10,13,4,3,2,6,11,4,10],
   [10,13,4,3,2,6,11,4,11],
   [10,13,4,3,2,6,11,8,3],
   [10,13,4,3,2,6,11,8,10],
   [10,13,4,3,2,6,11,8,11],
   [10,13,4,3,2,6,11,8,12],
   [10,13,4,3,2,15,2,4,1],
   [10,13,4,3,2,15,2,4,2],
   [10,13,4,3,2,15,2,4,10]]

private theorem checked_fourPart13 :
    fourPart13.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1182 (dead_all_cons checkedNode1184 (dead_all_cons checkedNode1190 (dead_all_cons checkedNode1192 (dead_all_cons checkedNode1197 (dead_all_cons checkedNode1200 (dead_all_cons checkedNode1204 (dead_all_cons checkedNode1205 (dead_all_cons checkedNode1209 (dead_all_cons checkedNode1212 (dead_all_cons checkedNode1213 (dead_all_cons checkedNode1217 (dead_all_cons checkedNode1218 (dead_all_cons checkedNode1220 (dead_all_cons checkedNode1224 (dead_all_cons checkedNode1226 (dead_all_cons checkedNode1230 (dead_all_cons checkedNode1231 (dead_all_cons checkedNode1235 (dead_all_cons checkedNode1236 (dead_all_cons checkedNode1240 (dead_all_cons checkedNode1244 (dead_all_cons checkedNode1247 (dead_all_cons checkedNode1251 (dead_all_cons checkedNode1254 (dead_all_cons checkedNode1258 (dead_all_cons checkedNode1262 (dead_all_cons checkedNode1265 (dead_all_cons checkedNode1266 (dead_all_cons checkedNode1270 (dead_all_cons checkedNode1273 (dead_all_cons checkedNode1277 rfl))))))))))))))))))))))))))))))))

private def fourPart14 : List (List Nat) :=
  [[10,13,4,3,2,15,2,4,11],
   [10,13,4,3,2,15,2,8,1],
   [10,13,4,3,2,15,2,8,2],
   [10,13,4,3,2,15,2,8,3],
   [10,13,4,3,2,15,2,8,10],
   [10,13,4,3,2,15,2,8,11],
   [10,13,4,3,2,15,2,8,12],
   [10,13,4,3,2,15,2,9,3],
   [10,13,4,3,2,15,2,9,4],
   [10,13,4,3,2,15,2,13,2],
   [10,13,4,3,2,15,2,13,10],
   [10,13,4,3,2,15,2,13,11],
   [10,13,4,3,2,15,2,17,2],
   [10,13,4,3,2,15,2,17,3],
   [10,13,4,3,2,15,2,17,10],
   [10,13,4,3,2,15,2,17,11],
   [10,13,4,3,2,15,2,17,12],
   [10,13,4,3,2,15,2,18,3],
   [10,13,4,3,2,15,2,18,4],
   [10,13,4,3,2,15,2,18,12],
   [10,13,4,3,2,15,2,18,13],
   [10,13,4,3,2,15,11,4,1],
   [10,13,4,3,2,15,11,4,2],
   [10,13,4,3,2,15,11,4,10],
   [10,13,4,3,2,15,11,4,11],
   [10,13,4,3,2,15,11,8,1],
   [10,13,4,3,2,15,11,8,2],
   [10,13,4,3,2,15,11,8,3],
   [10,13,4,3,2,15,11,8,10],
   [10,13,4,3,2,15,11,8,11],
   [10,13,4,3,2,15,11,8,12],
   [10,13,4,3,2,15,11,13,10]]

private theorem checked_fourPart14 :
    fourPart14.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1278 (dead_all_cons checkedNode1282 (dead_all_cons checkedNode1285 (dead_all_cons checkedNode1286 (dead_all_cons checkedNode1290 (dead_all_cons checkedNode1291 (dead_all_cons checkedNode1293 (dead_all_cons checkedNode1302 (dead_all_cons checkedNode1304 (dead_all_cons checkedNode1308 (dead_all_cons checkedNode1312 (dead_all_cons checkedNode1313 (dead_all_cons checkedNode1317 (dead_all_cons checkedNode1318 (dead_all_cons checkedNode1322 (dead_all_cons checkedNode1323 (dead_all_cons checkedNode1325 (dead_all_cons checkedNode1329 (dead_all_cons checkedNode1331 (dead_all_cons checkedNode1335 (dead_all_cons checkedNode1336 (dead_all_cons checkedNode1340 (dead_all_cons checkedNode1341 (dead_all_cons checkedNode1345 (dead_all_cons checkedNode1348 (dead_all_cons checkedNode1352 (dead_all_cons checkedNode1353 (dead_all_cons checkedNode1356 (dead_all_cons checkedNode1360 (dead_all_cons checkedNode1363 (dead_all_cons checkedNode1364 (dead_all_cons checkedNode1368 rfl))))))))))))))))))))))))))))))))

private def fourPart15 : List (List Nat) :=
  [[10,13,4,3,2,15,11,13,11],
   [10,13,4,3,11,6,2,8,10],
   [10,13,4,3,11,6,2,8,11],
   [10,13,4,3,11,6,2,8,12],
   [10,13,4,3,11,6,2,9,3],
   [10,13,4,3,11,6,2,9,4],
   [10,13,4,3,11,6,2,17,1],
   [10,13,4,3,11,6,2,17,2],
   [10,13,4,3,11,6,2,17,3],
   [10,13,4,3,11,6,2,17,10],
   [10,13,4,3,11,6,2,17,11],
   [10,13,4,3,11,6,2,17,12],
   [10,13,4,3,11,6,11,4,10],
   [10,13,4,3,11,6,11,4,11],
   [10,13,4,3,11,6,11,17,1],
   [10,13,4,3,11,6,11,17,2],
   [10,13,4,3,11,6,11,17,3],
   [10,13,4,3,11,6,11,17,10],
   [10,13,4,3,11,6,11,17,11],
   [10,13,4,3,11,6,11,17,12],
   [10,13,4,3,11,6,11,18,3],
   [10,13,4,3,11,6,11,18,4],
   [10,13,4,3,11,6,11,18,12],
   [10,13,4,3,11,6,11,18,13],
   [10,13,4,3,11,15,2,4,1],
   [10,13,4,3,11,15,2,4,2],
   [10,13,4,3,11,15,2,4,10],
   [10,13,4,3,11,15,2,4,11],
   [10,13,4,3,11,15,2,8,1],
   [10,13,4,3,11,15,2,8,2],
   [10,13,4,3,11,15,2,8,3],
   [10,13,4,3,11,15,2,8,10]]

private theorem checked_fourPart15 :
    fourPart15.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1372 (dead_all_cons checkedNode1376 (dead_all_cons checkedNode1378 (dead_all_cons checkedNode1379 (dead_all_cons checkedNode1386 (dead_all_cons checkedNode1389 (dead_all_cons checkedNode1393 (dead_all_cons checkedNode1394 (dead_all_cons checkedNode1396 (dead_all_cons checkedNode1400 (dead_all_cons checkedNode1402 (dead_all_cons checkedNode1403 (dead_all_cons checkedNode1407 (dead_all_cons checkedNode1408 (dead_all_cons checkedNode1412 (dead_all_cons checkedNode1416 (dead_all_cons checkedNode1417 (dead_all_cons checkedNode1421 (dead_all_cons checkedNode1422 (dead_all_cons checkedNode1424 (dead_all_cons checkedNode1430 (dead_all_cons checkedNode1434 (dead_all_cons checkedNode1440 (dead_all_cons checkedNode1441 (dead_all_cons checkedNode1445 (dead_all_cons checkedNode1446 (dead_all_cons checkedNode1450 (dead_all_cons checkedNode1452 (dead_all_cons checkedNode1456 (dead_all_cons checkedNode1457 (dead_all_cons checkedNode1459 (dead_all_cons checkedNode1463 rfl))))))))))))))))))))))))))))))))

private def fourPart16 : List (List Nat) :=
  [[10,13,4,3,11,15,2,8,11],
   [10,13,4,3,11,15,2,8,12],
   [10,13,4,3,11,15,2,9,3],
   [10,13,4,3,11,15,2,9,4],
   [10,13,4,3,11,15,2,13,1],
   [10,13,4,3,11,15,2,13,2],
   [10,13,4,3,11,15,2,13,10],
   [10,13,4,3,11,15,2,13,11],
   [10,13,4,3,11,15,2,17,1],
   [10,13,4,3,11,15,2,17,2],
   [10,13,4,3,11,15,2,17,3],
   [10,13,4,3,11,15,2,17,10],
   [10,13,4,3,11,15,2,17,11],
   [10,13,4,3,11,15,2,17,12],
   [10,13,4,3,11,15,11,4,1],
   [10,13,4,3,11,15,11,4,2],
   [10,13,4,3,11,15,11,4,10],
   [10,13,4,3,11,15,11,4,11],
   [10,13,4,3,11,15,11,8,1],
   [10,13,4,3,11,15,11,8,2],
   [10,13,4,3,11,15,11,8,3],
   [10,13,4,3,11,15,11,8,10],
   [10,13,4,3,11,15,11,8,11],
   [10,13,4,3,11,15,11,8,12],
   [10,13,4,3,11,15,11,13,2],
   [10,13,4,3,11,15,11,13,10],
   [10,13,4,3,11,15,11,13,11],
   [10,13,4,3,11,15,11,17,2],
   [10,13,4,3,11,15,11,17,3],
   [10,13,4,3,11,15,11,17,10],
   [10,13,4,3,11,15,11,17,11],
   [10,13,4,3,11,15,11,17,12]]

private theorem checked_fourPart16 :
    fourPart16.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1465 (dead_all_cons checkedNode1466 (dead_all_cons checkedNode1470 (dead_all_cons checkedNode1471 (dead_all_cons checkedNode1475 (dead_all_cons checkedNode1476 (dead_all_cons checkedNode1480 (dead_all_cons checkedNode1482 (dead_all_cons checkedNode1486 (dead_all_cons checkedNode1487 (dead_all_cons checkedNode1489 (dead_all_cons checkedNode1494 (dead_all_cons checkedNode1496 (dead_all_cons checkedNode1497 (dead_all_cons checkedNode1501 (dead_all_cons checkedNode1504 (dead_all_cons checkedNode1508 (dead_all_cons checkedNode1509 (dead_all_cons checkedNode1513 (dead_all_cons checkedNode1516 (dead_all_cons checkedNode1517 (dead_all_cons checkedNode1521 (dead_all_cons checkedNode1522 (dead_all_cons checkedNode1524 (dead_all_cons checkedNode1528 (dead_all_cons checkedNode1532 (dead_all_cons checkedNode1533 (dead_all_cons checkedNode1537 (dead_all_cons checkedNode1538 (dead_all_cons checkedNode1542 (dead_all_cons checkedNode1543 (dead_all_cons checkedNode1545 rfl))))))))))))))))))))))))))))))))

private def fourPart17 : List (List Nat) :=
  [[10,13,4,3,11,15,11,18,3],
   [10,13,4,3,11,15,11,18,4],
   [10,13,4,3,11,15,11,18,12],
   [10,13,4,3,11,15,11,18,13],
   [10,13,4,12,2,15,2,4,2],
   [10,13,4,12,2,15,2,4,10],
   [10,13,4,12,2,15,2,4,11],
   [10,13,4,12,2,15,2,8,2],
   [10,13,4,12,2,15,2,8,3],
   [10,13,4,12,2,15,2,8,10],
   [10,13,4,12,2,15,2,8,11],
   [10,13,4,12,2,15,2,8,12],
   [10,13,4,12,2,15,2,9,3],
   [10,13,4,12,2,15,2,9,4],
   [10,13,4,12,2,15,2,13,1],
   [10,13,4,12,2,15,2,13,2],
   [10,13,4,12,2,15,2,13,10],
   [10,13,4,12,2,15,2,13,11],
   [10,13,4,12,2,15,2,17,1],
   [10,13,4,12,2,15,2,17,2],
   [10,13,4,12,2,15,2,17,3],
   [10,13,4,12,2,15,2,17,10],
   [10,13,4,12,2,15,2,17,11],
   [10,13,4,12,2,15,2,17,12],
   [10,13,4,12,2,15,2,18,3],
   [10,13,4,12,2,15,2,18,4],
   [10,13,4,12,2,15,2,18,12],
   [10,13,4,12,2,15,2,18,13],
   [10,13,4,12,2,15,11,4,10],
   [10,13,4,12,2,15,11,4,11],
   [10,13,4,12,2,15,11,8,3],
   [10,13,4,12,2,15,11,8,10]]

private theorem checked_fourPart17 :
    fourPart17.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1549 (dead_all_cons checkedNode1551 (dead_all_cons checkedNode1555 (dead_all_cons checkedNode1556 (dead_all_cons checkedNode1560 (dead_all_cons checkedNode1564 (dead_all_cons checkedNode1565 (dead_all_cons checkedNode1569 (dead_all_cons checkedNode1570 (dead_all_cons checkedNode1574 (dead_all_cons checkedNode1575 (dead_all_cons checkedNode1577 (dead_all_cons checkedNode1581 (dead_all_cons checkedNode1583 (dead_all_cons checkedNode1587 (dead_all_cons checkedNode1590 (dead_all_cons checkedNode1594 (dead_all_cons checkedNode1595 (dead_all_cons checkedNode1599 (dead_all_cons checkedNode1602 (dead_all_cons checkedNode1603 (dead_all_cons checkedNode1607 (dead_all_cons checkedNode1608 (dead_all_cons checkedNode1610 (dead_all_cons checkedNode1616 (dead_all_cons checkedNode1619 (dead_all_cons checkedNode1625 (dead_all_cons checkedNode1626 (dead_all_cons checkedNode1630 (dead_all_cons checkedNode1634 (dead_all_cons checkedNode1638 (dead_all_cons checkedNode1641 rfl))))))))))))))))))))))))))))))))

private def fourPart18 : List (List Nat) :=
  [[10,13,4,12,2,15,11,8,11],
   [10,13,4,12,2,15,11,8,12],
   [10,13,4,12,2,15,11,13,1],
   [10,13,4,12,2,15,11,13,2],
   [10,13,4,12,2,15,11,13,10],
   [10,13,4,12,2,15,11,13,11],
   [10,13,4,12,11,6,2,8,1],
   [10,13,4,12,11,6,2,8,2],
   [10,13,4,12,11,6,2,8,3],
   [10,13,4,12,11,6,2,8,10],
   [10,13,4,12,11,6,2,8,11],
   [10,13,4,12,11,6,2,8,12],
   [10,13,4,12,11,6,2,9,3],
   [10,13,4,12,11,6,2,9,4],
   [10,13,4,12,11,6,11,8,1],
   [10,13,4,12,11,6,11,8,2],
   [10,13,4,12,11,6,11,8,3],
   [10,13,4,12,11,6,11,8,10],
   [10,13,4,12,11,6,11,8,11],
   [10,13,4,12,11,6,11,8,12],
   [10,13,4,12,11,6,11,13,1],
   [10,13,4,12,11,6,11,13,2],
   [10,13,4,12,11,6,11,13,10],
   [10,13,4,12,11,6,11,13,11],
   [10,13,4,12,11,6,11,17,1],
   [10,13,4,12,11,6,11,17,2],
   [10,13,4,12,11,6,11,17,3],
   [10,13,4,12,11,6,11,17,10],
   [10,13,4,12,11,6,11,17,11],
   [10,13,4,12,11,6,11,17,12],
   [10,13,4,12,11,6,11,18,3],
   [10,13,4,12,11,6,11,18,4]]

private theorem checked_fourPart18 :
    fourPart18.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1645 (dead_all_cons checkedNode1646 (dead_all_cons checkedNode1650 (dead_all_cons checkedNode1651 (dead_all_cons checkedNode1655 (dead_all_cons checkedNode1658 (dead_all_cons checkedNode1662 (dead_all_cons checkedNode1663 (dead_all_cons checkedNode1665 (dead_all_cons checkedNode1669 (dead_all_cons checkedNode1671 (dead_all_cons checkedNode1672 (dead_all_cons checkedNode1676 (dead_all_cons checkedNode1677 (dead_all_cons checkedNode1681 (dead_all_cons checkedNode1685 (dead_all_cons checkedNode1686 (dead_all_cons checkedNode1690 (dead_all_cons checkedNode1691 (dead_all_cons checkedNode1693 (dead_all_cons checkedNode1698 (dead_all_cons checkedNode1701 (dead_all_cons checkedNode1705 (dead_all_cons checkedNode1706 (dead_all_cons checkedNode1710 (dead_all_cons checkedNode1713 (dead_all_cons checkedNode1714 (dead_all_cons checkedNode1718 (dead_all_cons checkedNode1719 (dead_all_cons checkedNode1721 (dead_all_cons checkedNode1725 (dead_all_cons checkedNode1727 rfl))))))))))))))))))))))))))))))))

private def fourPart19 : List (List Nat) :=
  [[10,13,4,12,11,6,11,18,12],
   [10,13,4,12,11,6,11,18,13],
   [10,13,4,12,11,15,2,4,1],
   [10,13,4,12,11,15,2,4,2],
   [10,13,4,12,11,15,2,4,10],
   [10,13,4,12,11,15,2,4,11],
   [10,13,4,12,11,15,2,8,1],
   [10,13,4,12,11,15,2,8,2],
   [10,13,4,12,11,15,2,8,3],
   [10,13,4,12,11,15,2,8,10],
   [10,13,4,12,11,15,2,8,11],
   [10,13,4,12,11,15,2,8,12],
   [10,13,4,12,11,15,2,9,3],
   [10,13,4,12,11,15,2,9,4],
   [10,13,4,12,11,15,2,13,1],
   [10,13,4,12,11,15,2,13,2],
   [10,13,4,12,11,15,2,13,10],
   [10,13,4,12,11,15,2,13,11],
   [10,13,4,12,11,15,11,4,2],
   [10,13,4,12,11,15,11,4,10],
   [10,13,4,12,11,15,11,4,11],
   [10,13,4,12,11,15,11,8,2],
   [10,13,4,12,11,15,11,8,3],
   [10,13,4,12,11,15,11,8,10],
   [10,13,4,12,11,15,11,8,11],
   [10,13,4,12,11,15,11,8,12],
   [10,13,4,12,11,15,11,13,1],
   [10,13,4,12,11,15,11,13,2],
   [10,13,4,12,11,15,11,13,10],
   [10,13,4,12,11,15,11,13,11],
   [10,13,13,3,2,6,11,4,1],
   [10,13,13,3,2,6,11,4,2]]

private theorem checked_fourPart19 :
    fourPart19.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1731 (dead_all_cons checkedNode1732 (dead_all_cons checkedNode1736 (dead_all_cons checkedNode1737 (dead_all_cons checkedNode1741 (dead_all_cons checkedNode1743 (dead_all_cons checkedNode1747 (dead_all_cons checkedNode1748 (dead_all_cons checkedNode1750 (dead_all_cons checkedNode1754 (dead_all_cons checkedNode1756 (dead_all_cons checkedNode1757 (dead_all_cons checkedNode1764 (dead_all_cons checkedNode1768 (dead_all_cons checkedNode1772 (dead_all_cons checkedNode1773 (dead_all_cons checkedNode1777 (dead_all_cons checkedNode1779 (dead_all_cons checkedNode1783 (dead_all_cons checkedNode1787 (dead_all_cons checkedNode1788 (dead_all_cons checkedNode1792 (dead_all_cons checkedNode1793 (dead_all_cons checkedNode1797 (dead_all_cons checkedNode1798 (dead_all_cons checkedNode1800 (dead_all_cons checkedNode1804 (dead_all_cons checkedNode1807 (dead_all_cons checkedNode1811 (dead_all_cons checkedNode1812 (dead_all_cons checkedNode1817 (dead_all_cons checkedNode1819 rfl))))))))))))))))))))))))))))))))

private def fourPart20 : List (List Nat) :=
  [[10,13,13,3,2,6,11,4,10],
   [10,13,13,3,2,6,11,4,11],
   [10,13,13,3,2,6,11,8,1],
   [10,13,13,3,2,6,11,8,2],
   [10,13,13,3,2,6,11,8,3],
   [10,13,13,3,2,6,11,8,10],
   [10,13,13,3,2,6,11,8,11],
   [10,13,13,3,2,6,11,8,12],
   [10,13,13,3,2,6,11,13,1],
   [10,13,13,3,2,6,11,13,2],
   [10,13,13,3,2,6,11,13,10],
   [10,13,13,3,2,6,11,13,11],
   [10,13,13,3,2,6,11,17,1],
   [10,13,13,3,2,6,11,17,2],
   [10,13,13,3,2,6,11,17,3],
   [10,13,13,3,2,6,11,17,10],
   [10,13,13,3,2,6,11,17,11],
   [10,13,13,3,2,6,11,17,12],
   [10,13,13,3,2,6,11,18,3],
   [10,13,13,3,2,6,11,18,4],
   [10,13,13,3,2,6,11,18,12],
   [10,13,13,3,2,6,11,18,13],
   [10,13,13,3,2,15,2,8,1],
   [10,13,13,3,2,15,2,8,2],
   [10,13,13,3,2,15,2,8,3],
   [10,13,13,3,2,15,2,8,10],
   [10,13,13,3,2,15,2,8,11],
   [10,13,13,3,2,15,2,8,12],
   [10,13,13,3,2,15,2,9,3],
   [10,13,13,3,2,15,2,9,4],
   [10,13,13,3,2,15,11,4,1],
   [10,13,13,3,2,15,11,4,2]]

private theorem checked_fourPart20 :
    fourPart20.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1824 (dead_all_cons checkedNode1825 (dead_all_cons checkedNode1830 (dead_all_cons checkedNode1832 (dead_all_cons checkedNode1833 (dead_all_cons checkedNode1838 (dead_all_cons checkedNode1839 (dead_all_cons checkedNode1842 (dead_all_cons checkedNode1847 (dead_all_cons checkedNode1849 (dead_all_cons checkedNode1854 (dead_all_cons checkedNode1855 (dead_all_cons checkedNode1860 (dead_all_cons checkedNode1862 (dead_all_cons checkedNode1863 (dead_all_cons checkedNode1868 (dead_all_cons checkedNode1869 (dead_all_cons checkedNode1874 (dead_all_cons checkedNode1879 (dead_all_cons checkedNode1882 (dead_all_cons checkedNode1887 (dead_all_cons checkedNode1888 (dead_all_cons checkedNode1893 (dead_all_cons checkedNode1894 (dead_all_cons checkedNode1897 (dead_all_cons checkedNode1902 (dead_all_cons checkedNode1905 (dead_all_cons checkedNode1906 (dead_all_cons checkedNode1911 (dead_all_cons checkedNode1912 (dead_all_cons checkedNode1917 (dead_all_cons checkedNode1919 rfl))))))))))))))))))))))))))))))))

private def fourPart21 : List (List Nat) :=
  [[10,13,13,3,2,15,11,4,10],
   [10,13,13,3,2,15,11,4,11],
   [10,13,13,3,2,15,11,13,1],
   [10,13,13,3,2,15,11,13,2],
   [10,13,13,3,2,15,11,13,10],
   [10,13,13,3,2,15,11,13,11],
   [10,13,13,3,11,6,2,4,10],
   [10,13,13,3,11,6,2,4,11],
   [10,13,13,3,11,6,2,8,2],
   [10,13,13,3,11,6,2,8,3],
   [10,13,13,3,11,6,2,8,10],
   [10,13,13,3,11,6,2,8,11],
   [10,13,13,3,11,6,2,8,12],
   [10,13,13,3,11,6,2,9,3],
   [10,13,13,3,11,6,2,9,4],
   [10,13,13,3,11,6,2,13,1],
   [10,13,13,3,11,6,2,13,2],
   [10,13,13,3,11,6,2,13,10],
   [10,13,13,3,11,6,2,13,11],
   [10,13,13,3,11,6,2,17,1],
   [10,13,13,3,11,6,2,17,2],
   [10,13,13,3,11,6,2,17,3],
   [10,13,13,3,11,6,2,17,10],
   [10,13,13,3,11,6,2,17,11],
   [10,13,13,3,11,6,2,17,12],
   [10,13,13,3,11,6,2,18,3],
   [10,13,13,3,11,6,2,18,4],
   [10,13,13,3,11,6,2,18,12],
   [10,13,13,3,11,6,2,18,13],
   [10,13,13,3,11,6,11,4,10],
   [10,13,13,3,11,6,11,4,11],
   [10,13,13,3,11,6,11,8,10]]

private theorem checked_fourPart21 :
    fourPart21.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode1924 (dead_all_cons checkedNode1925 (dead_all_cons checkedNode1929 (dead_all_cons checkedNode1931 (dead_all_cons checkedNode1936 (dead_all_cons checkedNode1937 (dead_all_cons checkedNode1941 (dead_all_cons checkedNode1942 (dead_all_cons checkedNode1946 (dead_all_cons checkedNode1947 (dead_all_cons checkedNode1951 (dead_all_cons checkedNode1952 (dead_all_cons checkedNode1954 (dead_all_cons checkedNode1958 (dead_all_cons checkedNode1960 (dead_all_cons checkedNode1964 (dead_all_cons checkedNode1968 (dead_all_cons checkedNode1972 (dead_all_cons checkedNode1973 (dead_all_cons checkedNode1977 (dead_all_cons checkedNode1981 (dead_all_cons checkedNode1982 (dead_all_cons checkedNode1986 (dead_all_cons checkedNode1987 (dead_all_cons checkedNode1989 (dead_all_cons checkedNode1995 (dead_all_cons checkedNode1999 (dead_all_cons checkedNode2005 (dead_all_cons checkedNode2006 (dead_all_cons checkedNode2010 (dead_all_cons checkedNode2013 (dead_all_cons checkedNode2017 rfl))))))))))))))))))))))))))))))))

private def fourPart22 : List (List Nat) :=
  [[10,13,13,3,11,6,11,8,11],
   [10,13,13,3,11,6,11,8,12],
   [10,13,13,3,11,6,11,13,1],
   [10,13,13,3,11,6,11,13,2],
   [10,13,13,3,11,6,11,13,10],
   [10,13,13,3,11,6,11,13,11],
   [10,13,13,3,11,15,2,4,1],
   [10,13,13,3,11,15,2,4,2],
   [10,13,13,3,11,15,2,4,10],
   [10,13,13,3,11,15,2,4,11],
   [10,13,13,3,11,15,2,8,1],
   [10,13,13,3,11,15,2,8,2],
   [10,13,13,3,11,15,2,8,3],
   [10,13,13,3,11,15,2,8,10],
   [10,13,13,3,11,15,2,8,11],
   [10,13,13,3,11,15,2,8,12],
   [10,13,13,3,11,15,2,9,3],
   [10,13,13,3,11,15,2,9,4],
   [10,13,13,3,11,15,2,13,2],
   [10,13,13,3,11,15,2,13,10],
   [10,13,13,3,11,15,2,13,11],
   [10,13,13,3,11,15,2,17,2],
   [10,13,13,3,11,15,2,17,3],
   [10,13,13,3,11,15,2,17,10],
   [10,13,13,3,11,15,2,17,11],
   [10,13,13,3,11,15,2,17,12],
   [10,13,13,3,11,15,2,18,3],
   [10,13,13,3,11,15,2,18,4],
   [10,13,13,3,11,15,2,18,12],
   [10,13,13,3,11,15,2,18,13],
   [10,13,13,3,11,15,11,4,1],
   [10,13,13,3,11,15,11,4,2]]

private theorem checked_fourPart22 :
    fourPart22.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode2020 (dead_all_cons checkedNode2021 (dead_all_cons checkedNode2025 (dead_all_cons checkedNode2026 (dead_all_cons checkedNode2030 (dead_all_cons checkedNode2034 (dead_all_cons checkedNode2038 (dead_all_cons checkedNode2041 (dead_all_cons checkedNode2045 (dead_all_cons checkedNode2046 (dead_all_cons checkedNode2050 (dead_all_cons checkedNode2053 (dead_all_cons checkedNode2054 (dead_all_cons checkedNode2058 (dead_all_cons checkedNode2059 (dead_all_cons checkedNode2061 (dead_all_cons checkedNode2071 (dead_all_cons checkedNode2073 (dead_all_cons checkedNode2077 (dead_all_cons checkedNode2081 (dead_all_cons checkedNode2082 (dead_all_cons checkedNode2086 (dead_all_cons checkedNode2087 (dead_all_cons checkedNode2091 (dead_all_cons checkedNode2092 (dead_all_cons checkedNode2094 (dead_all_cons checkedNode2098 (dead_all_cons checkedNode2100 (dead_all_cons checkedNode2104 (dead_all_cons checkedNode2105 (dead_all_cons checkedNode2109 (dead_all_cons checkedNode2110 rfl))))))))))))))))))))))))))))))))

private def fourPart23 : List (List Nat) :=
  [[10,13,13,3,11,15,11,4,10],
   [10,13,13,3,11,15,11,4,11],
   [10,13,13,3,11,15,11,8,1],
   [10,13,13,3,11,15,11,8,2],
   [10,13,13,3,11,15,11,8,3],
   [10,13,13,3,11,15,11,8,10],
   [10,13,13,3,11,15,11,8,11],
   [10,13,13,3,11,15,11,8,12],
   [10,13,13,3,11,15,11,13,10],
   [10,13,13,3,11,15,11,13,11],
   [10,13,13,12,2,6,2,4,1],
   [10,13,13,12,2,6,2,4,2],
   [10,13,13,12,2,6,2,4,10],
   [10,13,13,12,2,6,2,4,11],
   [10,13,13,12,2,6,2,8,1],
   [10,13,13,12,2,6,2,8,2],
   [10,13,13,12,2,6,2,8,3],
   [10,13,13,12,2,6,2,8,10],
   [10,13,13,12,2,6,2,8,11],
   [10,13,13,12,2,6,2,8,12],
   [10,13,13,12,2,6,2,9,3],
   [10,13,13,12,2,6,2,9,4],
   [10,13,13,12,2,6,2,13,1],
   [10,13,13,12,2,6,2,13,2],
   [10,13,13,12,2,6,2,13,10],
   [10,13,13,12,2,6,2,13,11],
   [10,13,13,12,2,6,2,17,1],
   [10,13,13,12,2,6,2,17,2],
   [10,13,13,12,2,6,2,17,3],
   [10,13,13,12,2,6,2,17,10],
   [10,13,13,12,2,6,2,17,11],
   [10,13,13,12,2,6,2,17,12]]

private theorem checked_fourPart23 :
    fourPart23.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode2114 (dead_all_cons checkedNode2117 (dead_all_cons checkedNode2121 (dead_all_cons checkedNode2122 (dead_all_cons checkedNode2125 (dead_all_cons checkedNode2129 (dead_all_cons checkedNode2132 (dead_all_cons checkedNode2133 (dead_all_cons checkedNode2137 (dead_all_cons checkedNode2141 (dead_all_cons checkedNode2145 (dead_all_cons checkedNode2146 (dead_all_cons checkedNode2150 (dead_all_cons checkedNode2154 (dead_all_cons checkedNode2158 (dead_all_cons checkedNode2159 (dead_all_cons checkedNode2163 (dead_all_cons checkedNode2166 (dead_all_cons checkedNode2170 (dead_all_cons checkedNode2171 (dead_all_cons checkedNode2175 (dead_all_cons checkedNode2176 (dead_all_cons checkedNode2181 (dead_all_cons checkedNode2182 (dead_all_cons checkedNode2186 (dead_all_cons checkedNode2189 (dead_all_cons checkedNode2193 (dead_all_cons checkedNode2194 (dead_all_cons checkedNode2197 (dead_all_cons checkedNode2201 (dead_all_cons checkedNode2204 (dead_all_cons checkedNode2205 rfl))))))))))))))))))))))))))))))))

private def fourPart24 : List (List Nat) :=
  [[10,13,13,12,2,6,2,18,3],
   [10,13,13,12,2,6,2,18,4],
   [10,13,13,12,2,6,2,18,12],
   [10,13,13,12,2,6,2,18,13],
   [10,13,13,12,2,6,11,8,1],
   [10,13,13,12,2,6,11,8,2],
   [10,13,13,12,2,6,11,8,3],
   [10,13,13,12,2,6,11,8,10],
   [10,13,13,12,2,6,11,8,11],
   [10,13,13,12,2,6,11,8,12],
   [10,13,13,12,2,6,11,13,1],
   [10,13,13,12,2,6,11,13,2],
   [10,13,13,12,2,6,11,13,10],
   [10,13,13,12,2,6,11,13,11],
   [10,13,13,12,2,6,11,17,1],
   [10,13,13,12,2,6,11,17,2],
   [10,13,13,12,2,6,11,17,3],
   [10,13,13,12,2,6,11,17,10],
   [10,13,13,12,2,6,11,17,11],
   [10,13,13,12,2,6,11,17,12],
   [10,13,13,12,2,6,11,18,3],
   [10,13,13,12,2,6,11,18,4],
   [10,13,13,12,2,6,11,18,12],
   [10,13,13,12,2,6,11,18,13],
   [10,13,13,12,11,6,2,4,1],
   [10,13,13,12,11,6,2,4,2],
   [10,13,13,12,11,6,2,4,10],
   [10,13,13,12,11,6,2,4,11],
   [10,13,13,12,11,6,2,8,1],
   [10,13,13,12,11,6,2,8,2],
   [10,13,13,12,11,6,2,8,3],
   [10,13,13,12,11,6,2,8,10]]

private theorem checked_fourPart24 :
    fourPart24.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode2209 (dead_all_cons checkedNode2210 (dead_all_cons checkedNode2214 (dead_all_cons checkedNode2216 (dead_all_cons checkedNode2220 (dead_all_cons checkedNode2222 (dead_all_cons checkedNode2223 (dead_all_cons checkedNode2227 (dead_all_cons checkedNode2228 (dead_all_cons checkedNode2232 (dead_all_cons checkedNode2236 (dead_all_cons checkedNode2238 (dead_all_cons checkedNode2242 (dead_all_cons checkedNode2243 (dead_all_cons checkedNode2247 (dead_all_cons checkedNode2249 (dead_all_cons checkedNode2250 (dead_all_cons checkedNode2254 (dead_all_cons checkedNode2255 (dead_all_cons checkedNode2258 (dead_all_cons checkedNode2262 (dead_all_cons checkedNode2266 (dead_all_cons checkedNode2270 (dead_all_cons checkedNode2271 (dead_all_cons checkedNode2275 (dead_all_cons checkedNode2279 (dead_all_cons checkedNode2283 (dead_all_cons checkedNode2284 (dead_all_cons checkedNode2288 (dead_all_cons checkedNode2292 (dead_all_cons checkedNode2293 (dead_all_cons checkedNode2297 rfl))))))))))))))))))))))))))))))))

private def fourPart25 : List (List Nat) :=
  [[10,13,13,12,11,6,2,8,11],
   [10,13,13,12,11,6,2,8,12],
   [10,13,13,12,11,6,2,9,3],
   [10,13,13,12,11,6,2,9,4],
   [10,13,13,12,11,6,2,13,1],
   [10,13,13,12,11,6,2,13,2],
   [10,13,13,12,11,6,2,13,10],
   [10,13,13,12,11,6,2,13,11],
   [10,13,13,12,11,6,2,17,1],
   [10,13,13,12,11,6,2,17,2],
   [10,13,13,12,11,6,2,17,3],
   [10,13,13,12,11,6,2,17,10],
   [10,13,13,12,11,6,2,17,11],
   [10,13,13,12,11,6,2,17,12],
   [10,13,13,12,11,6,2,18,3],
   [10,13,13,12,11,6,2,18,4],
   [10,13,13,12,11,6,2,18,12],
   [10,13,13,12,11,6,2,18,13],
   [10,13,13,12,11,6,11,4,1],
   [10,13,13,12,11,6,11,4,2],
   [10,13,13,12,11,6,11,4,10],
   [10,13,13,12,11,6,11,4,11],
   [10,13,13,12,11,6,11,8,1],
   [10,13,13,12,11,6,11,8,2],
   [10,13,13,12,11,6,11,8,3],
   [10,13,13,12,11,6,11,8,10],
   [10,13,13,12,11,6,11,8,11],
   [10,13,13,12,11,6,11,8,12],
   [10,13,13,12,11,6,11,13,1],
   [10,13,13,12,11,6,11,13,2],
   [10,13,13,12,11,6,11,13,10],
   [10,13,13,12,11,6,11,13,11]]

private theorem checked_fourPart25 :
    fourPart25.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode2298 (dead_all_cons checkedNode2300 (dead_all_cons checkedNode2306 (dead_all_cons checkedNode2308 (dead_all_cons checkedNode2313 (dead_all_cons checkedNode2316 (dead_all_cons checkedNode2320 (dead_all_cons checkedNode2321 (dead_all_cons checkedNode2325 (dead_all_cons checkedNode2328 (dead_all_cons checkedNode2329 (dead_all_cons checkedNode2333 (dead_all_cons checkedNode2334 (dead_all_cons checkedNode2336 (dead_all_cons checkedNode2340 (dead_all_cons checkedNode2342 (dead_all_cons checkedNode2346 (dead_all_cons checkedNode2347 (dead_all_cons checkedNode2351 (dead_all_cons checkedNode2352 (dead_all_cons checkedNode2356 (dead_all_cons checkedNode2360 (dead_all_cons checkedNode2364 (dead_all_cons checkedNode2365 (dead_all_cons checkedNode2369 (dead_all_cons checkedNode2372 (dead_all_cons checkedNode2376 (dead_all_cons checkedNode2377 (dead_all_cons checkedNode2381 (dead_all_cons checkedNode2382 (dead_all_cons checkedNode2386 (dead_all_cons checkedNode2389 rfl))))))))))))))))))))))))))))))))

private def fourPart26 : List (List Nat) :=
  [[10,13,13,12,11,15,2,4,2],
   [10,13,13,12,11,15,2,4,10],
   [10,13,13,12,11,15,2,4,11],
   [10,13,13,12,11,15,2,8,2],
   [10,13,13,12,11,15,2,8,3],
   [10,13,13,12,11,15,2,8,10],
   [10,13,13,12,11,15,2,8,11],
   [10,13,13,12,11,15,2,8,12],
   [10,13,13,12,11,15,2,9,3],
   [10,13,13,12,11,15,2,9,4],
   [10,13,13,12,11,15,2,13,1],
   [10,13,13,12,11,15,2,13,2],
   [10,13,13,12,11,15,2,13,10],
   [10,13,13,12,11,15,2,13,11],
   [10,13,13,12,11,15,2,17,1],
   [10,13,13,12,11,15,2,17,2],
   [10,13,13,12,11,15,2,17,3],
   [10,13,13,12,11,15,2,17,10],
   [10,13,13,12,11,15,2,17,11],
   [10,13,13,12,11,15,2,17,12],
   [10,13,13,12,11,15,2,18,3],
   [10,13,13,12,11,15,2,18,4],
   [10,13,13,12,11,15,2,18,12],
   [10,13,13,12,11,15,2,18,13],
   [10,13,13,12,11,15,11,4,10],
   [10,13,13,12,11,15,11,4,11],
   [10,13,13,12,11,15,11,8,3],
   [10,13,13,12,11,15,11,8,10],
   [10,13,13,12,11,15,11,8,11],
   [10,13,13,12,11,15,11,8,12],
   [10,13,13,12,11,15,11,13,1],
   [10,13,13,12,11,15,11,13,2]]

private theorem checked_fourPart26 :
    fourPart26.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode2393 (dead_all_cons checkedNode2397 (dead_all_cons checkedNode2398 (dead_all_cons checkedNode2402 (dead_all_cons checkedNode2403 (dead_all_cons checkedNode2407 (dead_all_cons checkedNode2408 (dead_all_cons checkedNode2410 (dead_all_cons checkedNode2414 (dead_all_cons checkedNode2416 (dead_all_cons checkedNode2420 (dead_all_cons checkedNode2423 (dead_all_cons checkedNode2427 (dead_all_cons checkedNode2428 (dead_all_cons checkedNode2432 (dead_all_cons checkedNode2435 (dead_all_cons checkedNode2436 (dead_all_cons checkedNode2440 (dead_all_cons checkedNode2441 (dead_all_cons checkedNode2443 (dead_all_cons checkedNode2450 (dead_all_cons checkedNode2454 (dead_all_cons checkedNode2461 (dead_all_cons checkedNode2462 (dead_all_cons checkedNode2466 (dead_all_cons checkedNode2470 (dead_all_cons checkedNode2474 (dead_all_cons checkedNode2477 (dead_all_cons checkedNode2481 (dead_all_cons checkedNode2482 (dead_all_cons checkedNode2486 (dead_all_cons checkedNode2487 rfl))))))))))))))))))))))))))))))))

private def fourPart27 : List (List Nat) :=
  [[10,13,13,12,11,15,11,13,10],
   [10,13,13,12,11,15,11,13,11]]

private theorem checked_fourPart27 :
    fourPart27.all (Dead 4)=true := by
  exact (dead_all_cons checkedNode2491 (dead_all_cons checkedNode2494 rfl))

def fourStepBadWords : List (List Nat) :=
  fourPart00 ++
  fourPart01 ++
  fourPart02 ++
  fourPart03 ++
  fourPart04 ++
  fourPart05 ++
  fourPart06 ++
  fourPart07 ++
  fourPart08 ++
  fourPart09 ++
  fourPart10 ++
  fourPart11 ++
  fourPart12 ++
  fourPart13 ++
  fourPart14 ++
  fourPart15 ++
  fourPart16 ++
  fourPart17 ++
  fourPart18 ++
  fourPart19 ++
  fourPart20 ++
  fourPart21 ++
  fourPart22 ++
  fourPart23 ++
  fourPart24 ++
  fourPart25 ++
  fourPart26 ++
  fourPart27

def fiveStepBadWords : List (List Nat) :=
  [[10,4,4,12,2,6,11,4,10],
   [10,4,4,12,2,6,11,4,11],
   [10,4,4,12,2,6,11,8,2],
   [10,4,4,12,2,6,11,8,3],
   [10,4,4,12,2,6,11,8,10],
   [10,4,4,12,2,6,11,8,11],
   [10,4,4,12,2,6,11,8,12],
   [10,4,4,12,2,6,11,13,10],
   [10,4,4,12,2,6,11,13,11],
   [10,4,4,12,11,15,11,8,2],
   [10,4,4,12,11,15,11,8,3],
   [10,4,4,12,11,15,11,8,10],
   [10,4,4,12,11,15,11,8,11],
   [10,4,4,12,11,15,11,8,12],
   [10,4,4,12,11,15,11,13,10],
   [10,4,4,12,11,15,11,13,11],
   [10,4,13,12,11,6,11,4,10],
   [10,4,13,12,11,6,11,4,11]]

private theorem checked_fiveStep :
    fiveStepBadWords.all (Dead 5)=true := by
  exact (dead_all_cons checkedNode2514 (dead_all_cons checkedNode2525 (dead_all_cons checkedNode2586 (dead_all_cons checkedNode2645 (dead_all_cons checkedNode2758 (dead_all_cons checkedNode2801 (dead_all_cons checkedNode2849 (dead_all_cons checkedNode2978 (dead_all_cons checkedNode3033 (dead_all_cons checkedNode3115 (dead_all_cons checkedNode3198 (dead_all_cons checkedNode3360 (dead_all_cons checkedNode3415 (dead_all_cons checkedNode3490 (dead_all_cons checkedNode3684 (dead_all_cons checkedNode3756 (dead_all_cons checkedNode3843 (dead_all_cons checkedNode3886 rfl))))))))))))))))))

def additionalBadWords : List (List Nat) :=
  fourStepBadWords ++ fiveStepBadWords

private theorem four_step_dead (w : List Nat) (hw : w∈fourStepBadWords) :
    Dead 4 w=true := by
  simp only [fourStepBadWords,List.mem_append] at hw
  rcases hw with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27
  · exact (List.all_eq_true.mp checked_fourPart00) w h0
  · exact (List.all_eq_true.mp checked_fourPart01) w h1
  · exact (List.all_eq_true.mp checked_fourPart02) w h2
  · exact (List.all_eq_true.mp checked_fourPart03) w h3
  · exact (List.all_eq_true.mp checked_fourPart04) w h4
  · exact (List.all_eq_true.mp checked_fourPart05) w h5
  · exact (List.all_eq_true.mp checked_fourPart06) w h6
  · exact (List.all_eq_true.mp checked_fourPart07) w h7
  · exact (List.all_eq_true.mp checked_fourPart08) w h8
  · exact (List.all_eq_true.mp checked_fourPart09) w h9
  · exact (List.all_eq_true.mp checked_fourPart10) w h10
  · exact (List.all_eq_true.mp checked_fourPart11) w h11
  · exact (List.all_eq_true.mp checked_fourPart12) w h12
  · exact (List.all_eq_true.mp checked_fourPart13) w h13
  · exact (List.all_eq_true.mp checked_fourPart14) w h14
  · exact (List.all_eq_true.mp checked_fourPart15) w h15
  · exact (List.all_eq_true.mp checked_fourPart16) w h16
  · exact (List.all_eq_true.mp checked_fourPart17) w h17
  · exact (List.all_eq_true.mp checked_fourPart18) w h18
  · exact (List.all_eq_true.mp checked_fourPart19) w h19
  · exact (List.all_eq_true.mp checked_fourPart20) w h20
  · exact (List.all_eq_true.mp checked_fourPart21) w h21
  · exact (List.all_eq_true.mp checked_fourPart22) w h22
  · exact (List.all_eq_true.mp checked_fourPart23) w h23
  · exact (List.all_eq_true.mp checked_fourPart24) w h24
  · exact (List.all_eq_true.mp checked_fourPart25) w h25
  · exact (List.all_eq_true.mp checked_fourPart26) w h26
  · exact (List.all_eq_true.mp checked_fourPart27) w h27

theorem actual_additional_bad_nine_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 5≤t) (hL : 14≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hbad : wordPrefix (columnSum d L) 9∈additionalBadWords) : False := by
  simp only [additionalBadWords,List.mem_append] at hbad
  rcases hbad with h4 | h5
  · exact actual_dead_nine_impossible 4 t L d (by omega) (by omega)
      hd (four_step_dead _ h4)
  · exact actual_dead_nine_impossible 5 t L d ht hL hd
      ((List.all_eq_true.mp checked_fiveStep) _ h5)

theorem oldest_width_lower (t K : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 (t-13)) d K) : 27≤K := by
  obtain ⟨e,W,he,hlo,_hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-13)
  have hWK : W=K :=
    (SevenColumnKernel.PalindromeBridge.canonical_unique he hd).1
  omega

theorem late_oldest_additional_bad_nine_impossible
    (t K : Nat) (d : Nat → Nat)
    (ht : 108≤t) (hd : Canonical (orbit 196 (t-13)) d K)
    (hbad : wordPrefix (columnSum d K) 9∈additionalBadWords) : False := by
  have hK := oldest_width_lower t K d ht hd
  exact actual_additional_bad_nine_impossible (t-13) K d
    (by omega) (by omega) hd hbad

#print axioms actual_dead_nine_impossible
#print axioms actual_additional_bad_nine_impossible
#print axioms late_oldest_additional_bad_nine_impossible

end Actual196BSecondNongrowingDeeperInverse
