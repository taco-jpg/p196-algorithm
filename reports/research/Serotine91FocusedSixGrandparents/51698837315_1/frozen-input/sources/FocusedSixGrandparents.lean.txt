import P196.Direct196Nongrowth.FocusedSixIncomingPrefixes
import P196.Direct196Nongrowth.NeighborSixGrandparentCuts

/-! Two-step incoming ancestry for the five focused ordinary prefixes.
Both imported new modules require original strict acceptance before verification.
No ordinary cycle or P196 verdict. Private width/representation transport adapts
the frozen ElevenCuts helpers at e101 and is not claimed as new mathematics. -/
namespace P196.Direct196Nongrowth.FocusedSixGrandparents
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def grandparentCases : List (Word × Word × List Word) := [([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]]),([1,7,15,11,4,5],[10,6,9,2,2,3],[[9,16,11,9,11,10]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[[9,16,11,9,11,11]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[[9,16,11,9,11,12]])]

abbrev Allowed (q : Word) (options : List Word) : Prop :=
  q ∈ NeighborSixGrandparentCuts.cutRoots ∨ q ∈ options

theorem checked_grandparent_rows :
    grandparentCases.all (fun item => (SevenColumn.prefixPredecessors item.2.1).all
      (fun q => decide (Allowed q item.2.2))) = true := by
  decide

private theorem row_sound (p s q : Word) (options : List Word)
    (hp : (p,s,options) ∈ grandparentCases)
    (hq : q ∈ SevenColumn.prefixPredecessors s) : Allowed q options := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked_grandparent_rows)
      (p,s,options) hp)) q hq)

private theorem case_shape (p s : Word) (options : List Word)
    (hp : (p,s,options) ∈ grandparentCases) :
    (p,s) ∈ FocusedSixIncomingPrefixes.focusedPairs ∧
    s ≠ s.reverse ∧ s[0]! = 10 ∧
    options.all (fun q => decide (q[0]! = 9)) = true ∧
    p[0]! = 1 ∧ p[1]! = 7 ∧ p[2]! = 15 ∧ p[3]! ≤ 17 := by
  have checked : grandparentCases.all (fun item => decide
      ((item.1,item.2.1) ∈ FocusedSixIncomingPrefixes.focusedPairs ∧
        item.2.1 ≠ item.2.1.reverse ∧ item.2.1[0]! = 10 ∧
        item.2.2.all (fun q => decide (q[0]! = 9)) = true ∧
        item.1[0]! = 1 ∧ item.1[1]! = 7 ∧ item.1[2]! = 15 ∧
        item.1[3]! ≤ 17)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,s,options) hp)

private theorem nonpal_width_seven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 6 ≤ L)
    (hne : wordPrefix q 6 ≠ (wordPrefix q 6).reverse) : 7 ≤ L := by
  by_cases hwide : 7 ≤ L
  · exact hwide
  · have hsix : L = 6 := by omega
    have hs0 := ha.2.2.2.1 0 (by omega)
    have hs1 := ha.2.2.2.1 1 (by omega)
    have hs2 := ha.2.2.2.1 2 (by omega)
    have he0 : q 0 = q 5 := by simpa only [hsix] using hs0
    have he1 : q 1 = q 4 := by simpa only [hsix] using hs1
    have he2 : q 2 = q 3 := by simpa only [hsix] using hs2
    apply False.elim
    apply hne
    change [q 0,q 1,q 2,q 3,q 4,q 5] = [q 5,q 4,q 3,q 2,q 1,q 0]
    rw [he0,he1,he2]

private theorem predecessor_representation
    (n : Nat) (a e : Nat → Nat) (V W : Nat)
    (ha : Canonical n a V) (he : Canonical (step n) e W) (hW : 7 ≤ W) :
    6 ≤ V ∧ nextWidth (columnSum a V) V = W ∧
      wordPrefix (nextColumns (columnSum a V) V) 6 =
        wordPrefix (columnSum e W) 6 ∧
      wordPrefix (columnSum a V) 6 ∈
        SevenColumn.prefixPredecessors (wordPrefix (columnSum e W) 6) := by
  let q : Nat → Nat := columnSum a V
  have hadm : Admissible V q := NormalizationBridge.canonical_admissible n a V ha
  obtain ⟨f,hf,hrep⟩ := representation_next n a q V ha (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f e (nextWidth q V) W hf he
  have hV6 : 6 ≤ V := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hagree (i : Nat) (hi : i < W) :
      nextColumns q V i = columnSum e W i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hprefix :
      wordPrefix (nextColumns q V) 6 = wordPrefix (columnSum e W) 6 := by
    change [nextColumns q V 0,nextColumns q V 1,nextColumns q V 2,
        nextColumns q V 3,nextColumns q V 4,nextColumns q V 5] =
      [columnSum e W 0,columnSum e W 1,columnSum e W 2,
        columnSum e W 3,columnSum e W 4,columnSum e W 5]
    rw [hagree 0 (by omega),hagree 1 (by omega),hagree 2 (by omega),
      hagree 3 (by omega),hagree 4 (by omega),hagree 5 (by omega)]
  have hmem : wordPrefix q 6 ∈
      SevenColumn.prefixPredecessors (wordPrefix (columnSum e W) 6) := by
    rw [← hprefix]
    exact actual_mem_prefixPredecessors q V 6 hadm (by decide) hV6
  exact ⟨hV6,hw,hprefix,hmem⟩

private theorem nine_to_ten_growth (q : Nat → Nat) (V : Nat)
    (ha : Admissible V q) (h9 : q 0 = 9)
    (hout : nextColumns q V 0 = 10) : carry q V = 1 := by
  have hb := carry_bounded q V ha.2.2.1 V (Nat.le_refl V)
  have hzero : carry q 0 = 0 := rfl
  have hone : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [h9,hzero]
    decide
  by_cases hz : carry q V = 0
  · have hrel := next_column_no_overflow q V 0 ha.1 ha.2.2.2.1 hz
    simp only [Nat.sub_zero,Nat.zero_add,hone,hzero,h9,hout,hz] at hrel
    omega
  · omega

/-- Both predecessor witnesses belong to the same ordinary orbit. -/
theorem numeric_after_six
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (a e d : Nat → Nat) (V W L : Nat)
    (ha : Canonical (orbit n (t-2)) a V)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (options : List Word) (hp : (p,s,options) ∈ grandparentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    6 ≤ V ∧ 6 ≤ W ∧
      wordPrefix (columnSum e W) 6 = s ∧
      wordPrefix (columnSum a V) 6 ∈ options ∧
      W = V+1 ∧ L = W+1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 := by
  obtain ⟨hpair,hsne,hs0,hoptions,hp0,hp1,hp2,hp3⟩ :=
    case_shape p s options hp
  obtain ⟨hW6,hsource⟩ := FocusedSixIncomingPrefixes.numeric_after_six
    n t hn ht e d W L he hd hL p s hpair hcurrent
  have hadmE : Admissible W (columnSum e W) :=
    NormalizationBridge.canonical_admissible (orbit n (t-1)) e W he
  have hne : wordPrefix (columnSum e W) 6 ≠
      (wordPrefix (columnSum e W) 6).reverse := by
    simpa only [hsource] using hsne
  have hW7 := nonpal_width_seven (columnSum e W) W hadmE hW6 hne
  have hshift : t-2+1 = t-1 := by omega
  have hstep : step (orbit n (t-2)) = orbit n (t-1) := by
    change orbit n (t-2+1) = orbit n (t-1)
    rw [hshift]
  have heStep : Canonical (step (orbit n (t-2))) e W := by
    rw [hstep]
    exact he
  obtain ⟨hV6,hw,hprefix,hmem⟩ := predecessor_representation
    (orbit n (t-2)) a e V W ha heStep hW7
  rw [hsource] at hmem
  have hcut := NeighborSixGrandparentCuts.numeric_after_four_no_cut_prefix
    n (t-2) hn (by omega) a V ha hV6
  have hallowed := row_sound p s (wordPrefix (columnSum a V) 6) options hp hmem
  have hgrand : wordPrefix (columnSum a V) 6 ∈ options := by
    rcases hallowed with hbad | hgood
    · exact False.elim (hcut hbad)
    · exact hgood
  have hq0 : columnSum a V 0 = 9 := by
    have h := of_decide_eq_true ((List.all_eq_true.mp hoptions)
      (wordPrefix (columnSum a V) 6) hgrand)
    exact h
  have he0 := congrArg (fun w : Word => w[0]!) hsource
  change columnSum e W 0 = s[0]! at he0
  have hout := congrArg (fun w : Word => w[0]!) hprefix
  change nextColumns (columnSum a V) V 0 = columnSum e W 0 at hout
  have hg0 := nine_to_ten_growth (columnSum a V) V
    (NormalizationBridge.canonical_admissible (orbit n (t-2)) a V ha)
    hq0 (hout.trans (he0.trans hs0))
  have hWV : W = V+1 := by
    simpa [nextWidth,hg0] using hw.symm
  have hc0 := congrArg (fun w : Word => w[0]!) hcurrent
  have hc1 := congrArg (fun w : Word => w[1]!) hcurrent
  have hc2 := congrArg (fun w : Word => w[2]!) hcurrent
  have hc3 := congrArg (fun w : Word => w[3]!) hcurrent
  change columnSum d L 0 = p[0]! at hc0
  change columnSum d L 1 = p[1]! at hc1
  change columnSum d L 2 = p[2]! at hc2
  change columnSum d L 3 = p[3]! at hc3
  have incoming := Prefix1715SamePredecessor.numeric_after_five
    n t hn (by omega) e d W L he hd (by omega)
    (hc0.trans hp0) (hc1.trans hp1) (hc2.trans hp2) (by omega)
  exact ⟨hV6,hW6,hsource,hgrand,hWV,incoming.2.1,hg0,incoming.2.2.1⟩

/-- Existential witnesses remain the actual rows at t-2 and t-1. -/
theorem numeric_after_six_exists
    (n t : Nat) (hn : 0 < n) (ht : 6 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (options : List Word) (hp : (p,s,options) ∈ grandparentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (a e : Nat → Nat) (V W : Nat),
      Canonical (orbit n (t-2)) a V ∧ Canonical (orbit n (t-1)) e W ∧
      6 ≤ V ∧ 6 ≤ W ∧
      wordPrefix (columnSum e W) 6 = s ∧
      wordPrefix (columnSum a V) 6 ∈ options ∧
      W = V+1 ∧ L = W+1 ∧
      carry (columnSum a V) V = 1 ∧ carry (columnSum e W) W = 1 := by
  obtain ⟨a,V,ha⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  obtain ⟨e,W,he⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨a,e,V,W,ha,he,numeric_after_six n t hn ht a e d V W L ha he hd hL
    p s options hp hcurrent⟩

#print axioms checked_grandparent_rows
#print axioms numeric_after_six
#print axioms numeric_after_six_exists
end P196.Direct196Nongrowth.FocusedSixGrandparents
