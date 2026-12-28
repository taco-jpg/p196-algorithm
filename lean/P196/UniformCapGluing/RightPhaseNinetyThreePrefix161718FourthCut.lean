import P196.UniformCapGluing.RightPrefixWindow
import P196.UniformCapPrefixGraph.ExistingRankCertificateApplied

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.
The seven specified fourth coefficients of actual original93[16,17,18]
are impossible with independent row widths at least four.
The literal lists are selected from a retained diagnostic graph. Every
cover is checked from the accepted rawPrefix definition and the existing
complete two-cell rank certificate; the graph producer is not a premise.
Original98 retains its one-cell target crop: four source coefficients
supply three target coefficients. Empty omitted tails remain permitted.
No new classification, cap existence, actual196 entry, or P196 resolution.
-/
namespace N76RightPhaseNinetyThreePrefix161718FourthCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightPrefixWindow
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

private def ShortPrefixEdge (H m : Bool) (u : Nat)
    (A B : List Nat) : Prop :=
  ∃ beta : Nat, beta≤1 ∧
    rawPrefix H false u A 0 beta =
      List.replicate (if m then 1 else 0) ((u+u/10)%10+(u+u/10)%10) ++
        [(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10] ++ B

private theorem accepted_short_prefix_edge
    (f : CapFrame) (H m : Bool) (u : Nat) (A B T Z : List Nat)
    (hlen : A.length=B.length+(if m then 1 else 0))
    (hh : f.highIn≤1)
    (hH : f.highLeft0.length=if H then 1 else 0)
    (hM : f.targetLeft.length=if m then 1 else 0)
    (hcap : Accept (rightFrame f (u/10) ((u+u/10)%10)
      ((u+u/10)%10+(u+u/10)%10))
      ([u,u]++A++T)
      ([(u+u/10)%10+(u+u/10)%10,(u+u/10)%10+(u+u/10)%10]++B++Z)) :
    ShortPrefixEdge H m u A B := by
  let beta := exitCarry T.reverse f.highIn
  have htail : bounded T.reverse := by
    intro k hk
    exact hcap.1 k (by simp [List.mem_reverse.mp hk])
  have hbeta : beta≤1 := exit_bound T.reverse f.highIn hh htail
  refine ⟨beta,hbeta,?_⟩
  have hp := take_window_prefix
    (rightFrame f (u/10) ((u+u/10)%10) ((u+u/10)%10+(u+u/10)%10))
    ([u,u]++A) T
  have ht := congrArg (fun W : List Nat => W.take ([u,u]++A).length)
    hcap.2.2.1
  dsimp only at ht
  rw [hp] at ht
  cases m with
  | false =>
      simpa [rawPrefix,prefixFrame,rightFrame,hH,hM,beta,
        List.append_assoc,List.take_append,hlen] using ht
  | true =>
      simpa [rawPrefix,prefixFrame,rightFrame,hH,hM,beta,
        List.append_assoc,List.take_append,hlen,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht

private theorem right228_short_prefix_edge
    (R : Nat → List Nat) (rotation n : Nat)
    (h : Right228 R rotation)
    (hw : ∀ t : Fin 228,n≤(R t).length) (hn : 1≤n)
    (t : Fin 228) :
    ShortPrefixEdge (Six.high t) (Six.moving t) (sixValue rotation t.val)
      ((R t).take n)
      ((R (nextPhase t)).take (n-(if Six.moving t then 1 else 0))) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let d := (u+u/10)%10
  let s : Nat := if Six.moving t then 1 else 0
  let A := (R t).take n
  let B := (R tn).take (n-s)
  let T := (R t).drop n
  let Z := (R tn).drop (n-s)
  have hs : s≤1 := by
    dsimp only [s]
    split <;> decide
  have hsle : s≤n := Nat.le_trans hs hn
  have hb : n-s≤(R tn).length :=
    Nat.le_trans (Nat.sub_le n s) (hw tn)
  have hlen : A.length=B.length+s := by
    dsimp only [A,B]
    rw [List.length_take,List.length_take,
      Nat.min_eq_left (hw t),Nat.min_eq_left hb]
    exact (Nat.sub_add_cancel hsle).symm
  have hA : R t=A++T := (List.take_append_drop n (R t)).symm
  have hZ : R tn=B++Z := (List.take_append_drop (n-s) (R tn)).symm
  have edge := h t.val t.isLt
  change Accept (rightFrame f (u/10) d (sixValue rotation tn.val))
    ([u,u]++R t) ([sixValue rotation tn.val,sixValue rotation tn.val]++R tn)
      at edge
  have next : sixValue rotation tn.val=d+d := six_next228 rotation t.val
  rw [next,hA,hZ] at edge
  have geometry := original_prefix_geometry t
  exact accepted_short_prefix_edge f (Six.high t) (Six.moving t) u A B T Z
    hlen (table_shape _ (Nat.mod_lt _ (by decide))).highIn
    geometry.1 geometry.2 (by simpa only [List.append_assoc] using edge)

private theorem take_pair (W : List Nat) (n : Nat) (hn : 2≤n) :
    (W.take n).headD 0=W.headD 0 ∧
    (W.take n).tail.headD 0=W.tail.headD 0 := by
  cases n with
  | zero => omega
  | succ n =>
      cases n with
      | zero => omega
      | succ n =>
          cases W with
          | nil => exact ⟨rfl,rfl⟩
          | cons a W =>
              cases W with
              | nil => exact ⟨rfl,rfl⟩
              | cons b T => exact ⟨rfl,rfl⟩

private theorem actual_take_rank_zero
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw3 : ∀ t : Fin 228,3≤(R t).length)
    (t : Fin 228) (n : Nat) (hn : 2≤n) :
    Six.rank (0 : Fin 2) t (((R t).take n).headD 0)
      (((R t).take n).tail.headD 0)=0 := by
  have zero := ExistingRankCertificate.right228_rank_zero
    (0 : Fin 2) R h hw3 t
  obtain ⟨first,second⟩ := take_pair (R t) n hn
  simpa only [first,second] using zero

private theorem take_four (V : List Nat) (hv : 4≤V.length) :
    V.take 4=[coeff V 0,coeff V 1,coeff V 2,coeff V 3] := by
  match V with
  | a::b::c::d::T => rfl
  | [] => simp at hv
  | [_] => simp at hv
  | [_,_] => simp at hv
  | [_,_,_] => simp at hv

private def states93 : List (List Nat) :=
  [[16,17,18,10],[16,17,18,11],[16,17,18,12],[16,17,18,13],[16,17,18,15],[16,17,18,16],[16,17,18,17]]

private def states94 : List (List Nat) :=
  [[14,16,18,1],[14,16,18,2],[14,16,18,3],[14,16,18,4],[14,16,18,5],[14,16,18,6],[14,16,18,7],[14,16,18,8],[14,16,18,11],[14,16,18,12],[14,16,18,13],[14,16,18,14],[14,16,18,15],[14,16,18,16]]

private def states95 : List (List Nat) :=
  [[10,12,16,10],[10,12,16,11],[10,12,16,12],[10,12,16,13],[10,12,16,14],[10,12,16,15],[10,12,16,16],[10,12,16,17]]

private def states96 : List (List Nat) :=
  [[2,6,14,1],[2,6,14,2],[2,6,14,3],[2,6,14,4],[2,6,14,5],[2,6,14,6],[2,6,14,7],[2,6,14,8],[2,6,14,9],[2,6,14,10],[2,6,14,11],[2,6,14,12],[2,6,14,13],[2,6,14,14],[2,6,14,15],[2,6,14,16]]

private def states97 : List (List Nat) :=
  [[4,8,11,6],[4,8,11,7],[4,8,11,8],[4,8,11,9],[4,8,11,10],[4,8,11,11],[4,8,11,12],[4,8,11,13],[4,8,11,4],[4,8,11,5]]

private def states98 : List (List Nat) :=
  [[8,17,2,11],[8,17,2,12],[8,17,2,13],[8,17,2,14],[8,17,2,15],[8,17,2,16],[8,17,2,17],[8,17,2,18],[8,17,2,9],[8,17,3,0],[8,17,3,1],[8,17,3,2],[8,17,3,3],[8,17,3,4],[8,17,3,5],[8,17,3,6],[8,17,3,7],[8,17,3,8],[8,17,2,10]]

private def states99 : List (List Nat) :=
  [[16,11,3],[16,11,4],[16,11,5],[16,11,6],[16,11,7],[16,11,8],[16,11,9],[16,11,10],[16,11,11]]

private def states100 : List (List Nat) :=
  [[14,4,0],[14,4,1],[14,4,2],[14,4,3],[14,4,4]]

private def states101 : List (List Nat) :=
  [[10,9,4],[10,9,5],[10,9,6],[10,9,7],[10,9,8]]

private def states102 : List (List Nat) :=
  []

private def stepCover (t : Fin 228) (H m : Bool) (u : Nat)
    (S T : List (List Nat)) : Bool :=
  S.all (fun A => ([0,1] : List Nat).all (fun beta =>
    let W := rawPrefix H false u A 0 beta
    let shift : Nat := (if m then 1 else 0)+2
    let B := W.drop shift
    decide (W.take shift =
        List.replicate shift ((u+u/10)%10+(u+u/10)%10) →
      Six.rank (0 : Fin 2) (nextPhase t) (B.headD 0) (B.tail.headD 0)=0 →
      B∈T)))

private theorem stepCover_mem (t : Fin 228) (H m : Bool) (u : Nat)
    (S T : List (List Nat)) (A B : List Nat)
    (hc : stepCover t H m u S T=true) (ha : A∈S)
    (he : ShortPrefixEdge H m u A B)
    (hz : Six.rank (0 : Fin 2) (nextPhase t) (B.headD 0) (B.tail.headD 0)=0) :
    B∈T := by
  obtain ⟨beta,hbeta,hr⟩ := he
  have hbeta_mem : beta∈([0,1] : List Nat) := by
    simp only [List.mem_cons,List.mem_singleton]
    omega
  have hcA := List.all_eq_true.mp hc A ha
  have hcBeta := List.all_eq_true.mp hcA beta hbeta_mem
  have himp :
      (rawPrefix H false u A 0 beta).take ((if m then 1 else 0)+2) =
        List.replicate ((if m then 1 else 0)+2)
          ((u+u/10)%10+(u+u/10)%10) →
      Six.rank (0 : Fin 2) (nextPhase t)
        (((rawPrefix H false u A 0 beta).drop ((if m then 1 else 0)+2)).headD 0)
        (((rawPrefix H false u A 0 beta).drop
          ((if m then 1 else 0)+2)).tail.headD 0)=0 →
      (rawPrefix H false u A 0 beta).drop ((if m then 1 else 0)+2)∈T :=
    of_decide_eq_true hcBeta
  have ht :
      (rawPrefix H false u A 0 beta).take ((if m then 1 else 0)+2) =
        List.replicate ((if m then 1 else 0)+2)
          ((u+u/10)%10+(u+u/10)%10) := by
    rw [hr]
    cases m <;> rfl
  have hd :
      (rawPrefix H false u A 0 beta).drop ((if m then 1 else 0)+2)=B := by
    rw [hr]
    cases m <;> rfl
  rw [hd] at himp
  exact himp ht hz

private theorem start_mem (d : Nat)
    (hd : (10≤d ∧ d≤13) ∨ (15≤d ∧ d≤17)) :
    [16,17,18,d]∈states93 := by
  have hdCases : d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨ d=15 ∨ d=16 ∨ d=17 := by
    omega
  rcases hdCases with hd | hd | hd | hd | hd | hd | hd <;>
    subst d <;> decide

private theorem cover93 :
    stepCover (93 : Fin 228) false false 16 states93 states94=true := by
  decide +kernel

private theorem cover94 :
    stepCover (94 : Fin 228) true false 14 states94 states95=true := by
  decide +kernel

private theorem cover95 :
    stepCover (95 : Fin 228) false false 10 states95 states96=true := by
  decide +kernel

private theorem cover96 :
    stepCover (96 : Fin 228) true false 2 states96 states97=true := by
  decide +kernel

private theorem cover97 :
    stepCover (97 : Fin 228) false false 4 states97 states98=true := by
  decide +kernel

private theorem cover98 :
    stepCover (98 : Fin 228) true true 8 states98 states99=true := by
  decide +kernel

private theorem cover99 :
    stepCover (99 : Fin 228) false false 16 states99 states100=true := by
  decide +kernel

private theorem cover100 :
    stepCover (100 : Fin 228) true false 14 states100 states101=true := by
  decide +kernel

private theorem cover101 :
    stepCover (101 : Fin 228) false false 10 states101 states102=true := by
  decide +kernel

theorem right228_phase93_prefix161718_fourth_forbidden_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw4 : ∀ t : Fin 228,4≤(R t).length)
    (a93 : coeff (R 93) 0=16) (b93 : coeff (R 93) 1=17)
    (c93 : coeff (R 93) 2=18)
    (d93 : (10≤coeff (R 93) 3 ∧ coeff (R 93) 3≤13) ∨
      (15≤coeff (R 93) 3 ∧ coeff (R 93) 3≤17)) : False := by
  have hw3 (t : Fin 228) : 3≤(R t).length :=
    Nat.le_trans (by decide : 3≤4) (hw4 t)
  let P4 : Fin 228 → List Nat := fun t => (R t).take 4
  let P3 : Fin 228 → List Nat := fun t => (R t).take 3
  have row93 : P4 93=[16,17,18,coeff (R 93) 3] := by
    change (R 93).take 4=[16,17,18,coeff (R 93) 3]
    rw [take_four (R 93) (hw4 (93 : Fin 228)),a93,b93,c93]
  have mem93 : P4 93∈states93 := by
    rw [row93]
    exact start_mem (coeff (R 93) 3) d93

  have edge93 := right228_short_prefix_edge R 0 4 h hw4
    (by decide) (93 : Fin 228)
  change ShortPrefixEdge false false 16 (P4 93) (P4 94) at edge93
  have zero94 := actual_take_rank_zero R h hw3 (94 : Fin 228)
    4 (by decide)
  have mem94 := stepCover_mem (93 : Fin 228) false false 16
    states93 states94 (P4 93) (P4 94)
    cover93 mem93 edge93 zero94

  have edge94 := right228_short_prefix_edge R 0 4 h hw4
    (by decide) (94 : Fin 228)
  change ShortPrefixEdge true false 14 (P4 94) (P4 95) at edge94
  have zero95 := actual_take_rank_zero R h hw3 (95 : Fin 228)
    4 (by decide)
  have mem95 := stepCover_mem (94 : Fin 228) true false 14
    states94 states95 (P4 94) (P4 95)
    cover94 mem94 edge94 zero95

  have edge95 := right228_short_prefix_edge R 0 4 h hw4
    (by decide) (95 : Fin 228)
  change ShortPrefixEdge false false 10 (P4 95) (P4 96) at edge95
  have zero96 := actual_take_rank_zero R h hw3 (96 : Fin 228)
    4 (by decide)
  have mem96 := stepCover_mem (95 : Fin 228) false false 10
    states95 states96 (P4 95) (P4 96)
    cover95 mem95 edge95 zero96

  have edge96 := right228_short_prefix_edge R 0 4 h hw4
    (by decide) (96 : Fin 228)
  change ShortPrefixEdge true false 2 (P4 96) (P4 97) at edge96
  have zero97 := actual_take_rank_zero R h hw3 (97 : Fin 228)
    4 (by decide)
  have mem97 := stepCover_mem (96 : Fin 228) true false 2
    states96 states97 (P4 96) (P4 97)
    cover96 mem96 edge96 zero97

  have edge97 := right228_short_prefix_edge R 0 4 h hw4
    (by decide) (97 : Fin 228)
  change ShortPrefixEdge false false 4 (P4 97) (P4 98) at edge97
  have zero98 := actual_take_rank_zero R h hw3 (98 : Fin 228)
    4 (by decide)
  have mem98 := stepCover_mem (97 : Fin 228) false false 4
    states97 states98 (P4 97) (P4 98)
    cover97 mem97 edge97 zero98

  have edge98 := right228_short_prefix_edge R 0 4 h hw4
    (by decide) (98 : Fin 228)
  change ShortPrefixEdge true true 8 (P4 98) (P3 99) at edge98
  have zero99 := actual_take_rank_zero R h hw3 (99 : Fin 228)
    3 (by decide)
  have mem99 := stepCover_mem (98 : Fin 228) true true 8
    states98 states99 (P4 98) (P3 99)
    cover98 mem98 edge98 zero99

  have edge99 := right228_short_prefix_edge R 0 3 h hw3
    (by decide) (99 : Fin 228)
  change ShortPrefixEdge false false 16 (P3 99) (P3 100) at edge99
  have zero100 := actual_take_rank_zero R h hw3 (100 : Fin 228)
    3 (by decide)
  have mem100 := stepCover_mem (99 : Fin 228) false false 16
    states99 states100 (P3 99) (P3 100)
    cover99 mem99 edge99 zero100

  have edge100 := right228_short_prefix_edge R 0 3 h hw3
    (by decide) (100 : Fin 228)
  change ShortPrefixEdge true false 14 (P3 100) (P3 101) at edge100
  have zero101 := actual_take_rank_zero R h hw3 (101 : Fin 228)
    3 (by decide)
  have mem101 := stepCover_mem (100 : Fin 228) true false 14
    states100 states101 (P3 100) (P3 101)
    cover100 mem100 edge100 zero101

  have edge101 := right228_short_prefix_edge R 0 3 h hw3
    (by decide) (101 : Fin 228)
  change ShortPrefixEdge false false 10 (P3 101) (P3 102) at edge101
  have zero102 := actual_take_rank_zero R h hw3 (102 : Fin 228)
    3 (by decide)
  have mem102 := stepCover_mem (101 : Fin 228) false false 10
    states101 states102 (P3 101) (P3 102)
    cover101 mem101 edge101 zero102

  simp only [states102,List.not_mem_nil] at mem102

end N76RightPhaseNinetyThreePrefix161718FourthCut

#print axioms N76RightPhaseNinetyThreePrefix161718FourthCut.right228_phase93_prefix161718_fourth_forbidden_impossible
