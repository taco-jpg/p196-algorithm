import P196.VerticalStack.PrebadgeFixedGeometry

namespace Fusion196.VerticalStack.PrebadgeMacroCorrelation
open Agent107.FoldedTransducer Agent107.FoldedDFA

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/- The finite checks below concern only the two displayed port words.
The numeric transition implementation is connected to the original
Transition/Terminal relation by the unchanged imported support proofs. -/

def containsView (a : CausalView) : List CausalView → Bool
  | [] => false
  | b :: bs => decide (a = b) || containsView a bs

theorem containsView_exact (a : CausalView) (xs : List CausalView) :
    containsView a xs = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [containsView]
  | cons b bs ih => simp [containsView, ih]

#check containsView_exact

def dedupViews : List CausalView → List CausalView
  | [] => []
  | a :: xs =>
    let ys := dedupViews xs
    if containsView a ys then ys else a :: ys

theorem mem_dedupViews (a : CausalView) (xs : List CausalView) :
    a ∈ dedupViews xs ↔ a ∈ xs := by
  induction xs generalizing a with
  | nil => simp [dedupViews]
  | cons b bs ih =>
    simp only [dedupViews]
    split
    · rename_i h
      have hb : b ∈ bs := (ih b).mp ((containsView_exact b _).mp h)
      rw [ih a, List.mem_cons]
      constructor
      · exact Or.inr
      · intro ha
        rcases ha with rfl | ha
        · exact hb
        · exact ha
    · simp only [List.mem_cons, ih]

#check mem_dedupViews

def runViews (k : Nat) : List Nat → List CausalView → List CausalView
  | [], vs => vs
  | p :: ps, vs => runViews k ps (dedupViews (vs.flatMap (numericCausalNext k p)))

theorem runViews_congr (k : Nat) (ps : List Nat) {xs ys : List CausalView}
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    ∀ b, b ∈ runViews k ps xs ↔ b ∈ runViews k ps ys := by
  induction ps generalizing xs ys with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro b
    simp only [mem_dedupViews, List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hb⟩
      exact ⟨a,(h a).mp ha,hb⟩
    · rintro ⟨a,ha,hb⟩
      exact ⟨a,(h a).mpr ha,hb⟩

#check runViews_congr

theorem numericCausalRun_congr (k : Nat) (ps : List Nat) {xs ys : List CausalView}
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) :
    ∀ b, b ∈ numericCausalRun k ps xs ↔ b ∈ numericCausalRun k ps ys := by
  induction ps generalizing xs ys with
  | nil => exact h
  | cons p ps ih =>
    apply ih
    intro b
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,hb⟩
      exact ⟨a,(h a).mp ha,hb⟩
    · rintro ⟨a,ha,hb⟩
      exact ⟨a,(h a).mpr ha,hb⟩

#check numericCausalRun_congr

theorem runViews_membership (k : Nat) (ps : List Nat) (xs : List CausalView)
    (b : CausalView) :
    b ∈ runViews k ps xs ↔ b ∈ numericCausalRun k ps xs := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    change b ∈ runViews k ps (dedupViews (xs.flatMap (numericCausalNext k p))) ↔
      b ∈ numericCausalRun k ps (xs.flatMap (numericCausalNext k p))
    exact (ih _).trans (numericCausalRun_congr k ps (fun a => mem_dedupViews a _) b)

#check runViews_membership

theorem runViews_append (k : Nat) (ps qs : List Nat) (xs : List CausalView) :
    runViews k (ps ++ qs) xs = runViews k qs (runViews k ps xs) := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih => exact ih _

#check runViews_append

theorem runViews_singleton_exact {k : Nat} {ps : List Nat} {a b : CausalView}
    (hp : ∀ p ∈ ps, p < 44) (ha : CausalViewBound k a) :
    b ∈ runViews k ps [a] ↔ CausalTrace k (ps.map portCode) a b := by
  rw [runViews_membership]
  constructor
  · intro hb
    obtain ⟨z,hz,ht⟩ := numeric_causal_run_sound hp
      (by intro x hx; have he : x = a := List.mem_singleton.mp hx; simpa only [he] using ha) hb
    have he : z = a := List.mem_singleton.mp hz
    exact he ▸ ht
  · intro ht
    exact numeric_causal_run_complete (causal_trace_numeric_complete hp ht) [a] (by simp)

#check runViews_singleton_exact

def sameViews (xs ys : List CausalView) : Bool :=
  xs.all (fun a => containsView a ys) && ys.all (fun a => containsView a xs)

theorem sameViews_exact (xs ys : List CausalView) :
    sameViews xs ys = true ↔ ∀ a, a ∈ xs ↔ a ∈ ys := by
  constructor
  · intro h
    simp only [sameViews, Bool.and_eq_true] at h
    obtain ⟨hxy,hyx⟩ := h
    intro a
    exact ⟨fun ha => (containsView_exact a ys).mp ((List.all_eq_true.mp hxy) a ha),
      fun ha => (containsView_exact a xs).mp ((List.all_eq_true.mp hyx) a ha)⟩
  · intro h
    simp only [sameViews, Bool.and_eq_true]
    constructor
    · apply List.all_eq_true.mpr
      intro a ha
      exact (containsView_exact a ys).mpr ((h a).mp ha)
    · apply List.all_eq_true.mpr
      intro a ha
      exact (containsView_exact a xs).mpr ((h a).mpr ha)

#check sameViews_exact

def digitWords : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (List.range 19).flatMap fun a => (digitWords n).map (a :: ·)

theorem digitWords_complete (n : Nat) (xs : List Nat) :
    xs ∈ digitWords n ↔ xs.length = n ∧ DigitBound xs := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [digitWords, DigitBound]
    | cons a xs => simp [digitWords]
  | succ n ih =>
    constructor
    · intro hm
      simp only [digitWords, List.mem_flatMap, List.mem_map] at hm
      obtain ⟨a,ha,ys,hy,rfl⟩ := hm
      obtain ⟨hl,hb⟩ := (ih ys).mp hy
      have ha' := List.mem_range.mp ha
      refine ⟨by simp [hl],?_⟩
      intro b hb'
      rcases List.mem_cons.mp hb' with rfl | hb'
      · omega
      · exact hb b hb'
    · intro h
      cases xs with
      | nil => simp at h
      | cons a xs =>
        obtain ⟨hl,hb⟩ := h
        have ha : a < 19 := by have := hb a (by simp); omega
        have ht : DigitBound xs := fun b hm => hb b (by simp [hm])
        apply List.mem_flatMap.mpr
        refine ⟨a,List.mem_range.mpr ha,?_⟩
        apply List.mem_map.mpr
        exact ⟨xs,(ih xs).mpr ⟨by simp only [List.length_cons] at hl; omega,ht⟩,rfl⟩

#check digitWords_complete

def boundedCenters : List (Option Nat) :=
  none :: (List.range 10).map (fun i => some (2 * i))

theorem boundedCenters_complete (c : Option Nat) :
    c ∈ boundedCenters ↔ CenterBound c := by
  cases c with
  | none => simp [boundedCenters, CenterBound]
  | some a =>
    constructor
    · intro hm
      simp only [boundedCenters, List.mem_cons, List.mem_map] at hm
      rcases hm with he | ⟨i,hi,he⟩
      · cases he
      · have hi' := List.mem_range.mp hi
        have he' : 2 * i = a := Option.some.inj he
        simp only [CenterBound]
        omega
    · intro ha
      apply List.mem_cons.mpr
      right
      apply List.mem_map.mpr
      simp only [CenterBound] at ha
      refine ⟨a / 2,List.mem_range.mpr (by omega),?_⟩
      congr 1
      omega

#check boundedCenters_complete

def boundedViews (k : Nat) : List CausalView :=
  ((List.range (k + 1)).flatMap fun n =>
    (digitWords n).flatMap fun xs =>
      boundedCenters.map (fun c => CausalView.full xs c)) ++
    (digitWords k).map CausalView.truncated

theorem boundedViews_complete {k : Nat} {v : CausalView}
    (hv : CausalViewBound k v) : v ∈ boundedViews k := by
  cases v with
  | full xs c =>
    obtain ⟨hl,hb,hc⟩ := hv
    apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨xs.length,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨xs,(digitWords_complete _ _).mpr ⟨rfl,hb⟩,?_⟩
    exact List.mem_map.mpr ⟨c,(boundedCenters_complete c).mpr hc,rfl⟩
  | truncated xs =>
    obtain ⟨hl,hb⟩ := hv
    apply List.mem_append.mpr
    right
    exact List.mem_map.mpr ⟨xs,(digitWords_complete k xs).mpr ⟨hl,hb⟩,rfl⟩

#check boundedViews_complete

def prefixCovered (groups : List (List CausalView)) (k : Nat) (v : CausalView) : Bool :=
  groups.any (fun xs => sameViews (runViews k commonPrefix [v]) xs)

theorem prefixCovered_exact {groups : List (List CausalView)} {k : Nat} {v : CausalView}
    (h : prefixCovered groups k v = true) :
    ∃ xs ∈ groups, ∀ a, a ∈ runViews k commonPrefix [v] ↔ a ∈ xs := by
  obtain ⟨xs,hx,he⟩ := List.any_eq_true.mp h
  exact ⟨xs,hx,(sameViews_exact _ _).mp he⟩

#check prefixCovered_exact

def suffixAgrees (k : Nat) (xs : List CausalView) : Bool :=
  sameViews (runViews k leftRest xs) (runViews k rightRest xs)

theorem causal_relation_of_coverage {groups : List (List CausalView)} {k : Nat}
    (hc : (boundedViews k).all (prefixCovered groups k) = true)
    (hs : groups.all (suffixAgrees k) = true)
    {v : CausalView} (hv : CausalViewBound k v) (z : CausalView) :
    CausalTrace k leftPorts v z ↔ CausalTrace k rightPorts v z := by
  have hp : ∀ p ∈ leftCodes, p < 44 := by
    intro p hp
    simp only [leftCodes,leftRest,commonPrefix,leftStem,commonContext,
      List.mem_append,List.mem_cons,List.mem_singleton] at hp
    omega
  have hq : ∀ p ∈ rightCodes, p < 44 := by
    intro p hp
    simp only [rightCodes,rightRest,commonPrefix,rightStem,commonContext,
      List.mem_append,List.mem_cons,List.mem_singleton] at hp
    omega
  obtain ⟨xs,hxs,he⟩ := prefixCovered_exact
    ((List.all_eq_true.mp hc) v (boundedViews_complete hv))
  have hh := (sameViews_exact _ _).mp ((List.all_eq_true.mp hs) xs hxs)
  have hl := runViews_congr k leftRest he z
  have hr := runViews_congr k rightRest he z
  have hz : z ∈ runViews k leftCodes [v] ↔ z ∈ runViews k rightCodes [v] := by
    rw [leftCodes,rightCodes,runViews_append,runViews_append]
    exact hl.trans ((hh z).trans hr.symm)
  exact (runViews_singleton_exact hp hv).symm.trans (hz.trans (runViews_singleton_exact hq hv))

#check causal_relation_of_coverage

theorem runViews_chain (k : Nat) (ps qs : List Nat) (xs ys zs : List CausalView)
    (h1 : ∀ b, b ∈ runViews k ps xs ↔ b ∈ ys)
    (h2 : ∀ b, b ∈ runViews k qs ys ↔ b ∈ zs) :
    ∀ b, b ∈ runViews k (ps ++ qs) xs ↔ b ∈ zs := by
  intro b
  rw [runViews_append]
  exact (runViews_congr k qs h1 b).trans (h2 b)

#check runViews_chain

def prefixGroup_0_0 : List CausalView := [(.truncated [])]

def finalGroup_0_0 : List CausalView := [(.truncated [])]

def prefixGroup_0_1 : List CausalView := []

def finalGroup_0_1 : List CausalView := []

def prefixGroups_0 : List (List CausalView) := [prefixGroup_0_0,prefixGroup_0_1]

private def inputChunk_0_0 : List CausalView := [(.full [] none),(.full [] (some 0)),(.full [] (some 2)),(.full [] (some 4)),(.full [] (some 6)),(.full [] (some 8)),(.full [] (some 10)),(.full [] (some 12)),(.full [] (some 14)),(.full [] (some 16)),(.full [] (some 18)),(.truncated [])]

private theorem prefix_check_0_0 :
    inputChunk_0_0.all (prefixCovered prefixGroups_0 0) = true := by decide

#check prefix_check_0_0

private theorem input_split_0 : boundedViews 0 =
    inputChunk_0_0 := by decide

#check input_split_0

theorem prefix_coverage_0 :
    (boundedViews 0).all (prefixCovered prefixGroups_0 0) = true := by
  rw [input_split_0]
  simp only [List.all_append,prefix_check_0_0,Bool.and_true,Bool.true_and]

#check prefix_coverage_0

def prefixGroup_1_0 : List CausalView := [(.truncated [9]),(.truncated [10]),(.truncated [11]),(.truncated [12]),(.truncated [13]),(.truncated [14]),(.truncated [15]),(.truncated [16]),(.truncated [17]),(.truncated [18])]

def finalGroup_1_0 : List CausalView := [(.truncated [9]),(.truncated [15]),(.truncated [16]),(.truncated [17]),(.truncated [18])]

def prefixGroup_1_1 : List CausalView := []

def finalGroup_1_1 : List CausalView := []

def prefixGroups_1 : List (List CausalView) := [prefixGroup_1_0,prefixGroup_1_1]

private def inputChunk_1_0 : List CausalView := [(.full [] none),(.full [] (some 0)),(.full [] (some 2)),(.full [] (some 4)),(.full [] (some 6)),(.full [] (some 8)),(.full [] (some 10)),(.full [] (some 12)),(.full [] (some 14)),(.full [] (some 16)),(.full [] (some 18)),(.full [0] none),(.full [0] (some 0)),(.full [0] (some 2)),(.full [0] (some 4)),(.full [0] (some 6)),(.full [0] (some 8)),(.full [0] (some 10)),(.full [0] (some 12)),(.full [0] (some 14)),(.full [0] (some 16)),(.full [0] (some 18)),(.full [1] none),(.full [1] (some 0)),(.full [1] (some 2)),(.full [1] (some 4)),(.full [1] (some 6)),(.full [1] (some 8)),(.full [1] (some 10)),(.full [1] (some 12)),(.full [1] (some 14)),(.full [1] (some 16)),(.full [1] (some 18)),(.full [2] none),(.full [2] (some 0)),(.full [2] (some 2)),(.full [2] (some 4)),(.full [2] (some 6)),(.full [2] (some 8)),(.full [2] (some 10)),(.full [2] (some 12)),(.full [2] (some 14)),(.full [2] (some 16)),(.full [2] (some 18)),(.full [3] none),(.full [3] (some 0)),(.full [3] (some 2)),(.full [3] (some 4)),(.full [3] (some 6)),(.full [3] (some 8)),(.full [3] (some 10)),(.full [3] (some 12)),(.full [3] (some 14)),(.full [3] (some 16)),(.full [3] (some 18)),(.full [4] none),(.full [4] (some 0)),(.full [4] (some 2)),(.full [4] (some 4)),(.full [4] (some 6)),(.full [4] (some 8)),(.full [4] (some 10)),(.full [4] (some 12)),(.full [4] (some 14))]

private theorem prefix_check_1_0 :
    inputChunk_1_0.all (prefixCovered prefixGroups_1 1) = true := by decide

#check prefix_check_1_0

private def inputChunk_1_1 : List CausalView := [(.full [4] (some 16)),(.full [4] (some 18)),(.full [5] none),(.full [5] (some 0)),(.full [5] (some 2)),(.full [5] (some 4)),(.full [5] (some 6)),(.full [5] (some 8)),(.full [5] (some 10)),(.full [5] (some 12)),(.full [5] (some 14)),(.full [5] (some 16)),(.full [5] (some 18)),(.full [6] none),(.full [6] (some 0)),(.full [6] (some 2)),(.full [6] (some 4)),(.full [6] (some 6)),(.full [6] (some 8)),(.full [6] (some 10)),(.full [6] (some 12)),(.full [6] (some 14)),(.full [6] (some 16)),(.full [6] (some 18)),(.full [7] none),(.full [7] (some 0)),(.full [7] (some 2)),(.full [7] (some 4)),(.full [7] (some 6)),(.full [7] (some 8)),(.full [7] (some 10)),(.full [7] (some 12)),(.full [7] (some 14)),(.full [7] (some 16)),(.full [7] (some 18)),(.full [8] none),(.full [8] (some 0)),(.full [8] (some 2)),(.full [8] (some 4)),(.full [8] (some 6)),(.full [8] (some 8)),(.full [8] (some 10)),(.full [8] (some 12)),(.full [8] (some 14)),(.full [8] (some 16)),(.full [8] (some 18)),(.full [9] none),(.full [9] (some 0)),(.full [9] (some 2)),(.full [9] (some 4)),(.full [9] (some 6)),(.full [9] (some 8)),(.full [9] (some 10)),(.full [9] (some 12)),(.full [9] (some 14)),(.full [9] (some 16)),(.full [9] (some 18)),(.full [10] none),(.full [10] (some 0)),(.full [10] (some 2)),(.full [10] (some 4)),(.full [10] (some 6)),(.full [10] (some 8)),(.full [10] (some 10))]

private theorem prefix_check_1_1 :
    inputChunk_1_1.all (prefixCovered prefixGroups_1 1) = true := by decide

#check prefix_check_1_1

private def inputChunk_1_2 : List CausalView := [(.full [10] (some 12)),(.full [10] (some 14)),(.full [10] (some 16)),(.full [10] (some 18)),(.full [11] none),(.full [11] (some 0)),(.full [11] (some 2)),(.full [11] (some 4)),(.full [11] (some 6)),(.full [11] (some 8)),(.full [11] (some 10)),(.full [11] (some 12)),(.full [11] (some 14)),(.full [11] (some 16)),(.full [11] (some 18)),(.full [12] none),(.full [12] (some 0)),(.full [12] (some 2)),(.full [12] (some 4)),(.full [12] (some 6)),(.full [12] (some 8)),(.full [12] (some 10)),(.full [12] (some 12)),(.full [12] (some 14)),(.full [12] (some 16)),(.full [12] (some 18)),(.full [13] none),(.full [13] (some 0)),(.full [13] (some 2)),(.full [13] (some 4)),(.full [13] (some 6)),(.full [13] (some 8)),(.full [13] (some 10)),(.full [13] (some 12)),(.full [13] (some 14)),(.full [13] (some 16)),(.full [13] (some 18)),(.full [14] none),(.full [14] (some 0)),(.full [14] (some 2)),(.full [14] (some 4)),(.full [14] (some 6)),(.full [14] (some 8)),(.full [14] (some 10)),(.full [14] (some 12)),(.full [14] (some 14)),(.full [14] (some 16)),(.full [14] (some 18)),(.full [15] none),(.full [15] (some 0)),(.full [15] (some 2)),(.full [15] (some 4)),(.full [15] (some 6)),(.full [15] (some 8)),(.full [15] (some 10)),(.full [15] (some 12)),(.full [15] (some 14)),(.full [15] (some 16)),(.full [15] (some 18)),(.full [16] none),(.full [16] (some 0)),(.full [16] (some 2)),(.full [16] (some 4)),(.full [16] (some 6))]

private theorem prefix_check_1_2 :
    inputChunk_1_2.all (prefixCovered prefixGroups_1 1) = true := by decide

#check prefix_check_1_2

private def inputChunk_1_3 : List CausalView := [(.full [16] (some 8)),(.full [16] (some 10)),(.full [16] (some 12)),(.full [16] (some 14)),(.full [16] (some 16)),(.full [16] (some 18)),(.full [17] none),(.full [17] (some 0)),(.full [17] (some 2)),(.full [17] (some 4)),(.full [17] (some 6)),(.full [17] (some 8)),(.full [17] (some 10)),(.full [17] (some 12)),(.full [17] (some 14)),(.full [17] (some 16)),(.full [17] (some 18)),(.full [18] none),(.full [18] (some 0)),(.full [18] (some 2)),(.full [18] (some 4)),(.full [18] (some 6)),(.full [18] (some 8)),(.full [18] (some 10)),(.full [18] (some 12)),(.full [18] (some 14)),(.full [18] (some 16)),(.full [18] (some 18)),(.truncated [0]),(.truncated [1]),(.truncated [2]),(.truncated [3]),(.truncated [4]),(.truncated [5]),(.truncated [6]),(.truncated [7]),(.truncated [8]),(.truncated [9]),(.truncated [10]),(.truncated [11]),(.truncated [12]),(.truncated [13]),(.truncated [14]),(.truncated [15]),(.truncated [16]),(.truncated [17]),(.truncated [18])]

private theorem prefix_check_1_3 :
    inputChunk_1_3.all (prefixCovered prefixGroups_1 1) = true := by decide

#check prefix_check_1_3

private theorem input_split_1 : boundedViews 1 =
    inputChunk_1_0 ++
    inputChunk_1_1 ++
    inputChunk_1_2 ++
    inputChunk_1_3 := by decide

#check input_split_1

theorem prefix_coverage_1 :
    (boundedViews 1).all (prefixCovered prefixGroups_1 1) = true := by
  rw [input_split_1]
  simp only [List.all_append,prefix_check_1_0,prefix_check_1_1,prefix_check_1_2,prefix_check_1_3,Bool.and_true,Bool.true_and]

#check prefix_coverage_1

def prefixGroup_2_0 : List CausalView := [(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11])]

def finalGroup_2_0 : List CausalView := [(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [17,6]),(.truncated [17,7]),(.truncated [17,8]),(.truncated [17,9]),(.truncated [17,10]),(.truncated [17,11]),(.truncated [17,12]),(.truncated [17,13]),(.truncated [17,14]),(.truncated [17,15]),(.truncated [17,16]),(.truncated [17,17]),(.truncated [17,18]),(.truncated [18,0]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,9])]

def prefixGroup_2_1 : List CausalView := []

def finalGroup_2_1 : List CausalView := []

def prefixGroup_2_2 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,9]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [11,18]),(.truncated [12,9])]

def finalGroup_2_2 : List CausalView := [(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [17,6]),(.truncated [17,7]),(.truncated [17,8]),(.truncated [17,9]),(.truncated [17,10]),(.truncated [17,11]),(.truncated [17,12]),(.truncated [17,13]),(.truncated [17,14]),(.truncated [17,15]),(.truncated [17,16]),(.truncated [17,17]),(.truncated [17,18]),(.truncated [18,0]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,9])]

def prefixGroup_2_3 : List CausalView := [(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11])]

def finalGroup_2_3 : List CausalView := [(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [17,6]),(.truncated [17,7]),(.truncated [17,8]),(.truncated [17,9]),(.truncated [17,10]),(.truncated [17,11]),(.truncated [17,12]),(.truncated [17,13]),(.truncated [17,14]),(.truncated [17,15]),(.truncated [17,16]),(.truncated [17,17]),(.truncated [17,18]),(.truncated [18,0]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,9])]

def prefixGroups_2 : List (List CausalView) := [prefixGroup_2_0,prefixGroup_2_1,prefixGroup_2_2,prefixGroup_2_3]

end Fusion196.VerticalStack.PrebadgeMacroCorrelation
