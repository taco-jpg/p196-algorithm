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

theorem runViews_membership (k : Nat) (ps : List Nat) (xs : List CausalView)
    (b : CausalView) :
    b ∈ runViews k ps xs ↔ b ∈ numericCausalRun k ps xs := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    change b ∈ runViews k ps (dedupViews (xs.flatMap (numericCausalNext k p))) ↔
      b ∈ numericCausalRun k ps (xs.flatMap (numericCausalNext k p))
    exact (ih _).trans (numericCausalRun_congr k ps (fun a => mem_dedupViews a _) b)

theorem runViews_append (k : Nat) (ps qs : List Nat) (xs : List CausalView) :
    runViews k (ps ++ qs) xs = runViews k qs (runViews k ps xs) := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih => exact ih _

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

def prefixCovered (groups : List (List CausalView)) (k : Nat) (v : CausalView) : Bool :=
  groups.any (fun xs => sameViews (runViews k commonPrefix [v]) xs)

theorem prefixCovered_exact {groups : List (List CausalView)} {k : Nat} {v : CausalView}
    (h : prefixCovered groups k v = true) :
    ∃ xs ∈ groups, ∀ a, a ∈ runViews k commonPrefix [v] ↔ a ∈ xs := by
  obtain ⟨xs,hx,he⟩ := List.any_eq_true.mp h
  exact ⟨xs,hx,(sameViews_exact _ _).mp he⟩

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

theorem runViews_chain (k : Nat) (ps qs : List Nat) (xs ys zs : List CausalView)
    (h1 : ∀ b, b ∈ runViews k ps xs ↔ b ∈ ys)
    (h2 : ∀ b, b ∈ runViews k qs ys ↔ b ∈ zs) :
    ∀ b, b ∈ runViews k (ps ++ qs) xs ↔ b ∈ zs := by
  intro b
  rw [runViews_append]
  exact (runViews_congr k qs h1 b).trans (h2 b)

def prefixGroup_0_0 : List CausalView := [(.truncated [])]

def finalGroup_0_0 : List CausalView := [(.truncated [])]

def prefixGroup_0_1 : List CausalView := []

def finalGroup_0_1 : List CausalView := []

def prefixGroups_0 : List (List CausalView) := [prefixGroup_0_0,prefixGroup_0_1]

private def inputChunk_0_0 : List CausalView := [(.full [] none),(.full [] (some 0)),(.full [] (some 2)),(.full [] (some 4)),(.full [] (some 6)),(.full [] (some 8)),(.full [] (some 10)),(.full [] (some 12)),(.full [] (some 14)),(.full [] (some 16)),(.full [] (some 18)),(.truncated [])]

private theorem prefix_check_0_0 :
    inputChunk_0_0.all (prefixCovered prefixGroups_0 0) = true := by decide

private theorem input_split_0 : boundedViews 0 =
    inputChunk_0_0 := by decide

theorem prefix_coverage_0 :
    (boundedViews 0).all (prefixCovered prefixGroups_0 0) = true := by
  rw [input_split_0]
  simp only [List.all_append,prefix_check_0_0,Bool.and_true,Bool.true_and]

def prefixGroup_1_0 : List CausalView := [(.truncated [9]),(.truncated [10]),(.truncated [11]),(.truncated [12]),(.truncated [13]),(.truncated [14]),(.truncated [15]),(.truncated [16]),(.truncated [17]),(.truncated [18])]

def finalGroup_1_0 : List CausalView := [(.truncated [9]),(.truncated [15]),(.truncated [16]),(.truncated [17]),(.truncated [18])]

def prefixGroup_1_1 : List CausalView := []

def finalGroup_1_1 : List CausalView := []

def prefixGroups_1 : List (List CausalView) := [prefixGroup_1_0,prefixGroup_1_1]

private def inputChunk_1_0 : List CausalView := [(.full [] none),(.full [] (some 0)),(.full [] (some 2)),(.full [] (some 4)),(.full [] (some 6)),(.full [] (some 8)),(.full [] (some 10)),(.full [] (some 12)),(.full [] (some 14)),(.full [] (some 16)),(.full [] (some 18)),(.full [0] none),(.full [0] (some 0)),(.full [0] (some 2)),(.full [0] (some 4)),(.full [0] (some 6)),(.full [0] (some 8)),(.full [0] (some 10)),(.full [0] (some 12)),(.full [0] (some 14)),(.full [0] (some 16)),(.full [0] (some 18)),(.full [1] none),(.full [1] (some 0)),(.full [1] (some 2)),(.full [1] (some 4)),(.full [1] (some 6)),(.full [1] (some 8)),(.full [1] (some 10)),(.full [1] (some 12)),(.full [1] (some 14)),(.full [1] (some 16)),(.full [1] (some 18)),(.full [2] none),(.full [2] (some 0)),(.full [2] (some 2)),(.full [2] (some 4)),(.full [2] (some 6)),(.full [2] (some 8)),(.full [2] (some 10)),(.full [2] (some 12)),(.full [2] (some 14)),(.full [2] (some 16)),(.full [2] (some 18)),(.full [3] none),(.full [3] (some 0)),(.full [3] (some 2)),(.full [3] (some 4)),(.full [3] (some 6)),(.full [3] (some 8)),(.full [3] (some 10)),(.full [3] (some 12)),(.full [3] (some 14)),(.full [3] (some 16)),(.full [3] (some 18)),(.full [4] none),(.full [4] (some 0)),(.full [4] (some 2)),(.full [4] (some 4)),(.full [4] (some 6)),(.full [4] (some 8)),(.full [4] (some 10)),(.full [4] (some 12)),(.full [4] (some 14))]

private theorem prefix_check_1_0 :
    inputChunk_1_0.all (prefixCovered prefixGroups_1 1) = true := by decide

private def inputChunk_1_1 : List CausalView := [(.full [4] (some 16)),(.full [4] (some 18)),(.full [5] none),(.full [5] (some 0)),(.full [5] (some 2)),(.full [5] (some 4)),(.full [5] (some 6)),(.full [5] (some 8)),(.full [5] (some 10)),(.full [5] (some 12)),(.full [5] (some 14)),(.full [5] (some 16)),(.full [5] (some 18)),(.full [6] none),(.full [6] (some 0)),(.full [6] (some 2)),(.full [6] (some 4)),(.full [6] (some 6)),(.full [6] (some 8)),(.full [6] (some 10)),(.full [6] (some 12)),(.full [6] (some 14)),(.full [6] (some 16)),(.full [6] (some 18)),(.full [7] none),(.full [7] (some 0)),(.full [7] (some 2)),(.full [7] (some 4)),(.full [7] (some 6)),(.full [7] (some 8)),(.full [7] (some 10)),(.full [7] (some 12)),(.full [7] (some 14)),(.full [7] (some 16)),(.full [7] (some 18)),(.full [8] none),(.full [8] (some 0)),(.full [8] (some 2)),(.full [8] (some 4)),(.full [8] (some 6)),(.full [8] (some 8)),(.full [8] (some 10)),(.full [8] (some 12)),(.full [8] (some 14)),(.full [8] (some 16)),(.full [8] (some 18)),(.full [9] none),(.full [9] (some 0)),(.full [9] (some 2)),(.full [9] (some 4)),(.full [9] (some 6)),(.full [9] (some 8)),(.full [9] (some 10)),(.full [9] (some 12)),(.full [9] (some 14)),(.full [9] (some 16)),(.full [9] (some 18)),(.full [10] none),(.full [10] (some 0)),(.full [10] (some 2)),(.full [10] (some 4)),(.full [10] (some 6)),(.full [10] (some 8)),(.full [10] (some 10))]

private theorem prefix_check_1_1 :
    inputChunk_1_1.all (prefixCovered prefixGroups_1 1) = true := by decide

private def inputChunk_1_2 : List CausalView := [(.full [10] (some 12)),(.full [10] (some 14)),(.full [10] (some 16)),(.full [10] (some 18)),(.full [11] none),(.full [11] (some 0)),(.full [11] (some 2)),(.full [11] (some 4)),(.full [11] (some 6)),(.full [11] (some 8)),(.full [11] (some 10)),(.full [11] (some 12)),(.full [11] (some 14)),(.full [11] (some 16)),(.full [11] (some 18)),(.full [12] none),(.full [12] (some 0)),(.full [12] (some 2)),(.full [12] (some 4)),(.full [12] (some 6)),(.full [12] (some 8)),(.full [12] (some 10)),(.full [12] (some 12)),(.full [12] (some 14)),(.full [12] (some 16)),(.full [12] (some 18)),(.full [13] none),(.full [13] (some 0)),(.full [13] (some 2)),(.full [13] (some 4)),(.full [13] (some 6)),(.full [13] (some 8)),(.full [13] (some 10)),(.full [13] (some 12)),(.full [13] (some 14)),(.full [13] (some 16)),(.full [13] (some 18)),(.full [14] none),(.full [14] (some 0)),(.full [14] (some 2)),(.full [14] (some 4)),(.full [14] (some 6)),(.full [14] (some 8)),(.full [14] (some 10)),(.full [14] (some 12)),(.full [14] (some 14)),(.full [14] (some 16)),(.full [14] (some 18)),(.full [15] none),(.full [15] (some 0)),(.full [15] (some 2)),(.full [15] (some 4)),(.full [15] (some 6)),(.full [15] (some 8)),(.full [15] (some 10)),(.full [15] (some 12)),(.full [15] (some 14)),(.full [15] (some 16)),(.full [15] (some 18)),(.full [16] none),(.full [16] (some 0)),(.full [16] (some 2)),(.full [16] (some 4)),(.full [16] (some 6))]

private theorem prefix_check_1_2 :
    inputChunk_1_2.all (prefixCovered prefixGroups_1 1) = true := by decide

private def inputChunk_1_3 : List CausalView := [(.full [16] (some 8)),(.full [16] (some 10)),(.full [16] (some 12)),(.full [16] (some 14)),(.full [16] (some 16)),(.full [16] (some 18)),(.full [17] none),(.full [17] (some 0)),(.full [17] (some 2)),(.full [17] (some 4)),(.full [17] (some 6)),(.full [17] (some 8)),(.full [17] (some 10)),(.full [17] (some 12)),(.full [17] (some 14)),(.full [17] (some 16)),(.full [17] (some 18)),(.full [18] none),(.full [18] (some 0)),(.full [18] (some 2)),(.full [18] (some 4)),(.full [18] (some 6)),(.full [18] (some 8)),(.full [18] (some 10)),(.full [18] (some 12)),(.full [18] (some 14)),(.full [18] (some 16)),(.full [18] (some 18)),(.truncated [0]),(.truncated [1]),(.truncated [2]),(.truncated [3]),(.truncated [4]),(.truncated [5]),(.truncated [6]),(.truncated [7]),(.truncated [8]),(.truncated [9]),(.truncated [10]),(.truncated [11]),(.truncated [12]),(.truncated [13]),(.truncated [14]),(.truncated [15]),(.truncated [16]),(.truncated [17]),(.truncated [18])]

private theorem prefix_check_1_3 :
    inputChunk_1_3.all (prefixCovered prefixGroups_1 1) = true := by decide

private theorem input_split_1 : boundedViews 1 =
    inputChunk_1_0 ++
    inputChunk_1_1 ++
    inputChunk_1_2 ++
    inputChunk_1_3 := by decide

theorem prefix_coverage_1 :
    (boundedViews 1).all (prefixCovered prefixGroups_1 1) = true := by
  rw [input_split_1]
  simp only [List.all_append,prefix_check_1_0,prefix_check_1_1,prefix_check_1_2,prefix_check_1_3,Bool.and_true,Bool.true_and]

def prefixGroup_2_0 : List CausalView := [(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11])]

def finalGroup_2_0 : List CausalView := [(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [17,6]),(.truncated [17,7]),(.truncated [17,8]),(.truncated [17,9]),(.truncated [17,10]),(.truncated [17,11]),(.truncated [17,12]),(.truncated [17,13]),(.truncated [17,14]),(.truncated [17,15]),(.truncated [17,16]),(.truncated [17,17]),(.truncated [17,18]),(.truncated [18,0]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,9])]

def prefixGroup_2_1 : List CausalView := []

def finalGroup_2_1 : List CausalView := []

def prefixGroup_2_2 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,9]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15]),(.truncated [11,16]),(.truncated [11,17]),(.truncated [11,18]),(.truncated [12,9])]

def finalGroup_2_2 : List CausalView := [(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [17,6]),(.truncated [17,7]),(.truncated [17,8]),(.truncated [17,9]),(.truncated [17,10]),(.truncated [17,11]),(.truncated [17,12]),(.truncated [17,13]),(.truncated [17,14]),(.truncated [17,15]),(.truncated [17,16]),(.truncated [17,17]),(.truncated [17,18]),(.truncated [18,0]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,9])]

def prefixGroup_2_3 : List CausalView := [(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11])]

def finalGroup_2_3 : List CausalView := [(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [17,6]),(.truncated [17,7]),(.truncated [17,8]),(.truncated [17,9]),(.truncated [17,10]),(.truncated [17,11]),(.truncated [17,12]),(.truncated [17,13]),(.truncated [17,14]),(.truncated [17,15]),(.truncated [17,16]),(.truncated [17,17]),(.truncated [17,18]),(.truncated [18,0]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,9])]

def prefixGroups_2 : List (List CausalView) := [prefixGroup_2_0,prefixGroup_2_1,prefixGroup_2_2,prefixGroup_2_3]

private def inputChunk_2_0 : List CausalView := [(.full [] none),(.full [] (some 0)),(.full [] (some 2)),(.full [] (some 4)),(.full [] (some 6)),(.full [] (some 8)),(.full [] (some 10)),(.full [] (some 12)),(.full [] (some 14)),(.full [] (some 16)),(.full [] (some 18)),(.full [0] none),(.full [0] (some 0)),(.full [0] (some 2)),(.full [0] (some 4)),(.full [0] (some 6)),(.full [0] (some 8)),(.full [0] (some 10)),(.full [0] (some 12)),(.full [0] (some 14)),(.full [0] (some 16)),(.full [0] (some 18)),(.full [1] none),(.full [1] (some 0)),(.full [1] (some 2)),(.full [1] (some 4)),(.full [1] (some 6)),(.full [1] (some 8)),(.full [1] (some 10)),(.full [1] (some 12)),(.full [1] (some 14)),(.full [1] (some 16)),(.full [1] (some 18)),(.full [2] none),(.full [2] (some 0)),(.full [2] (some 2)),(.full [2] (some 4)),(.full [2] (some 6)),(.full [2] (some 8)),(.full [2] (some 10)),(.full [2] (some 12)),(.full [2] (some 14)),(.full [2] (some 16)),(.full [2] (some 18)),(.full [3] none),(.full [3] (some 0)),(.full [3] (some 2)),(.full [3] (some 4)),(.full [3] (some 6)),(.full [3] (some 8)),(.full [3] (some 10)),(.full [3] (some 12)),(.full [3] (some 14)),(.full [3] (some 16)),(.full [3] (some 18)),(.full [4] none),(.full [4] (some 0)),(.full [4] (some 2)),(.full [4] (some 4)),(.full [4] (some 6)),(.full [4] (some 8)),(.full [4] (some 10)),(.full [4] (some 12)),(.full [4] (some 14))]

private theorem prefix_check_2_0 :
    inputChunk_2_0.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_1 : List CausalView := [(.full [4] (some 16)),(.full [4] (some 18)),(.full [5] none),(.full [5] (some 0)),(.full [5] (some 2)),(.full [5] (some 4)),(.full [5] (some 6)),(.full [5] (some 8)),(.full [5] (some 10)),(.full [5] (some 12)),(.full [5] (some 14)),(.full [5] (some 16)),(.full [5] (some 18)),(.full [6] none),(.full [6] (some 0)),(.full [6] (some 2)),(.full [6] (some 4)),(.full [6] (some 6)),(.full [6] (some 8)),(.full [6] (some 10)),(.full [6] (some 12)),(.full [6] (some 14)),(.full [6] (some 16)),(.full [6] (some 18)),(.full [7] none),(.full [7] (some 0)),(.full [7] (some 2)),(.full [7] (some 4)),(.full [7] (some 6)),(.full [7] (some 8)),(.full [7] (some 10)),(.full [7] (some 12)),(.full [7] (some 14)),(.full [7] (some 16)),(.full [7] (some 18)),(.full [8] none),(.full [8] (some 0)),(.full [8] (some 2)),(.full [8] (some 4)),(.full [8] (some 6)),(.full [8] (some 8)),(.full [8] (some 10)),(.full [8] (some 12)),(.full [8] (some 14)),(.full [8] (some 16)),(.full [8] (some 18)),(.full [9] none),(.full [9] (some 0)),(.full [9] (some 2)),(.full [9] (some 4)),(.full [9] (some 6)),(.full [9] (some 8)),(.full [9] (some 10)),(.full [9] (some 12)),(.full [9] (some 14)),(.full [9] (some 16)),(.full [9] (some 18)),(.full [10] none),(.full [10] (some 0)),(.full [10] (some 2)),(.full [10] (some 4)),(.full [10] (some 6)),(.full [10] (some 8)),(.full [10] (some 10))]

private theorem prefix_check_2_1 :
    inputChunk_2_1.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_2 : List CausalView := [(.full [10] (some 12)),(.full [10] (some 14)),(.full [10] (some 16)),(.full [10] (some 18)),(.full [11] none),(.full [11] (some 0)),(.full [11] (some 2)),(.full [11] (some 4)),(.full [11] (some 6)),(.full [11] (some 8)),(.full [11] (some 10)),(.full [11] (some 12)),(.full [11] (some 14)),(.full [11] (some 16)),(.full [11] (some 18)),(.full [12] none),(.full [12] (some 0)),(.full [12] (some 2)),(.full [12] (some 4)),(.full [12] (some 6)),(.full [12] (some 8)),(.full [12] (some 10)),(.full [12] (some 12)),(.full [12] (some 14)),(.full [12] (some 16)),(.full [12] (some 18)),(.full [13] none),(.full [13] (some 0)),(.full [13] (some 2)),(.full [13] (some 4)),(.full [13] (some 6)),(.full [13] (some 8)),(.full [13] (some 10)),(.full [13] (some 12)),(.full [13] (some 14)),(.full [13] (some 16)),(.full [13] (some 18)),(.full [14] none),(.full [14] (some 0)),(.full [14] (some 2)),(.full [14] (some 4)),(.full [14] (some 6)),(.full [14] (some 8)),(.full [14] (some 10)),(.full [14] (some 12)),(.full [14] (some 14)),(.full [14] (some 16)),(.full [14] (some 18)),(.full [15] none),(.full [15] (some 0)),(.full [15] (some 2)),(.full [15] (some 4)),(.full [15] (some 6)),(.full [15] (some 8)),(.full [15] (some 10)),(.full [15] (some 12)),(.full [15] (some 14)),(.full [15] (some 16)),(.full [15] (some 18)),(.full [16] none),(.full [16] (some 0)),(.full [16] (some 2)),(.full [16] (some 4)),(.full [16] (some 6))]

private theorem prefix_check_2_2 :
    inputChunk_2_2.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_3 : List CausalView := [(.full [16] (some 8)),(.full [16] (some 10)),(.full [16] (some 12)),(.full [16] (some 14)),(.full [16] (some 16)),(.full [16] (some 18)),(.full [17] none),(.full [17] (some 0)),(.full [17] (some 2)),(.full [17] (some 4)),(.full [17] (some 6)),(.full [17] (some 8)),(.full [17] (some 10)),(.full [17] (some 12)),(.full [17] (some 14)),(.full [17] (some 16)),(.full [17] (some 18)),(.full [18] none),(.full [18] (some 0)),(.full [18] (some 2)),(.full [18] (some 4)),(.full [18] (some 6)),(.full [18] (some 8)),(.full [18] (some 10)),(.full [18] (some 12)),(.full [18] (some 14)),(.full [18] (some 16)),(.full [18] (some 18)),(.full [0,0] none),(.full [0,0] (some 0)),(.full [0,0] (some 2)),(.full [0,0] (some 4)),(.full [0,0] (some 6)),(.full [0,0] (some 8)),(.full [0,0] (some 10)),(.full [0,0] (some 12)),(.full [0,0] (some 14)),(.full [0,0] (some 16)),(.full [0,0] (some 18)),(.full [0,1] none),(.full [0,1] (some 0)),(.full [0,1] (some 2)),(.full [0,1] (some 4)),(.full [0,1] (some 6)),(.full [0,1] (some 8)),(.full [0,1] (some 10)),(.full [0,1] (some 12)),(.full [0,1] (some 14)),(.full [0,1] (some 16)),(.full [0,1] (some 18)),(.full [0,2] none),(.full [0,2] (some 0)),(.full [0,2] (some 2)),(.full [0,2] (some 4)),(.full [0,2] (some 6)),(.full [0,2] (some 8)),(.full [0,2] (some 10)),(.full [0,2] (some 12)),(.full [0,2] (some 14)),(.full [0,2] (some 16)),(.full [0,2] (some 18)),(.full [0,3] none),(.full [0,3] (some 0)),(.full [0,3] (some 2))]

private theorem prefix_check_2_3 :
    inputChunk_2_3.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_4 : List CausalView := [(.full [0,3] (some 4)),(.full [0,3] (some 6)),(.full [0,3] (some 8)),(.full [0,3] (some 10)),(.full [0,3] (some 12)),(.full [0,3] (some 14)),(.full [0,3] (some 16)),(.full [0,3] (some 18)),(.full [0,4] none),(.full [0,4] (some 0)),(.full [0,4] (some 2)),(.full [0,4] (some 4)),(.full [0,4] (some 6)),(.full [0,4] (some 8)),(.full [0,4] (some 10)),(.full [0,4] (some 12)),(.full [0,4] (some 14)),(.full [0,4] (some 16)),(.full [0,4] (some 18)),(.full [0,5] none),(.full [0,5] (some 0)),(.full [0,5] (some 2)),(.full [0,5] (some 4)),(.full [0,5] (some 6)),(.full [0,5] (some 8)),(.full [0,5] (some 10)),(.full [0,5] (some 12)),(.full [0,5] (some 14)),(.full [0,5] (some 16)),(.full [0,5] (some 18)),(.full [0,6] none),(.full [0,6] (some 0)),(.full [0,6] (some 2)),(.full [0,6] (some 4)),(.full [0,6] (some 6)),(.full [0,6] (some 8)),(.full [0,6] (some 10)),(.full [0,6] (some 12)),(.full [0,6] (some 14)),(.full [0,6] (some 16)),(.full [0,6] (some 18)),(.full [0,7] none),(.full [0,7] (some 0)),(.full [0,7] (some 2)),(.full [0,7] (some 4)),(.full [0,7] (some 6)),(.full [0,7] (some 8)),(.full [0,7] (some 10)),(.full [0,7] (some 12)),(.full [0,7] (some 14)),(.full [0,7] (some 16)),(.full [0,7] (some 18)),(.full [0,8] none),(.full [0,8] (some 0)),(.full [0,8] (some 2)),(.full [0,8] (some 4)),(.full [0,8] (some 6)),(.full [0,8] (some 8)),(.full [0,8] (some 10)),(.full [0,8] (some 12)),(.full [0,8] (some 14)),(.full [0,8] (some 16)),(.full [0,8] (some 18)),(.full [0,9] none)]

private theorem prefix_check_2_4 :
    inputChunk_2_4.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_5 : List CausalView := [(.full [0,9] (some 0)),(.full [0,9] (some 2)),(.full [0,9] (some 4)),(.full [0,9] (some 6)),(.full [0,9] (some 8)),(.full [0,9] (some 10)),(.full [0,9] (some 12)),(.full [0,9] (some 14)),(.full [0,9] (some 16)),(.full [0,9] (some 18)),(.full [0,10] none),(.full [0,10] (some 0)),(.full [0,10] (some 2)),(.full [0,10] (some 4)),(.full [0,10] (some 6)),(.full [0,10] (some 8)),(.full [0,10] (some 10)),(.full [0,10] (some 12)),(.full [0,10] (some 14)),(.full [0,10] (some 16)),(.full [0,10] (some 18)),(.full [0,11] none),(.full [0,11] (some 0)),(.full [0,11] (some 2)),(.full [0,11] (some 4)),(.full [0,11] (some 6)),(.full [0,11] (some 8)),(.full [0,11] (some 10)),(.full [0,11] (some 12)),(.full [0,11] (some 14)),(.full [0,11] (some 16)),(.full [0,11] (some 18)),(.full [0,12] none),(.full [0,12] (some 0)),(.full [0,12] (some 2)),(.full [0,12] (some 4)),(.full [0,12] (some 6)),(.full [0,12] (some 8)),(.full [0,12] (some 10)),(.full [0,12] (some 12)),(.full [0,12] (some 14)),(.full [0,12] (some 16)),(.full [0,12] (some 18)),(.full [0,13] none),(.full [0,13] (some 0)),(.full [0,13] (some 2)),(.full [0,13] (some 4)),(.full [0,13] (some 6)),(.full [0,13] (some 8)),(.full [0,13] (some 10)),(.full [0,13] (some 12)),(.full [0,13] (some 14)),(.full [0,13] (some 16)),(.full [0,13] (some 18)),(.full [0,14] none),(.full [0,14] (some 0)),(.full [0,14] (some 2)),(.full [0,14] (some 4)),(.full [0,14] (some 6)),(.full [0,14] (some 8)),(.full [0,14] (some 10)),(.full [0,14] (some 12)),(.full [0,14] (some 14)),(.full [0,14] (some 16))]

private theorem prefix_check_2_5 :
    inputChunk_2_5.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_6 : List CausalView := [(.full [0,14] (some 18)),(.full [0,15] none),(.full [0,15] (some 0)),(.full [0,15] (some 2)),(.full [0,15] (some 4)),(.full [0,15] (some 6)),(.full [0,15] (some 8)),(.full [0,15] (some 10)),(.full [0,15] (some 12)),(.full [0,15] (some 14)),(.full [0,15] (some 16)),(.full [0,15] (some 18)),(.full [0,16] none),(.full [0,16] (some 0)),(.full [0,16] (some 2)),(.full [0,16] (some 4)),(.full [0,16] (some 6)),(.full [0,16] (some 8)),(.full [0,16] (some 10)),(.full [0,16] (some 12)),(.full [0,16] (some 14)),(.full [0,16] (some 16)),(.full [0,16] (some 18)),(.full [0,17] none),(.full [0,17] (some 0)),(.full [0,17] (some 2)),(.full [0,17] (some 4)),(.full [0,17] (some 6)),(.full [0,17] (some 8)),(.full [0,17] (some 10)),(.full [0,17] (some 12)),(.full [0,17] (some 14)),(.full [0,17] (some 16)),(.full [0,17] (some 18)),(.full [0,18] none),(.full [0,18] (some 0)),(.full [0,18] (some 2)),(.full [0,18] (some 4)),(.full [0,18] (some 6)),(.full [0,18] (some 8)),(.full [0,18] (some 10)),(.full [0,18] (some 12)),(.full [0,18] (some 14)),(.full [0,18] (some 16)),(.full [0,18] (some 18)),(.full [1,0] none),(.full [1,0] (some 0)),(.full [1,0] (some 2)),(.full [1,0] (some 4)),(.full [1,0] (some 6)),(.full [1,0] (some 8)),(.full [1,0] (some 10)),(.full [1,0] (some 12)),(.full [1,0] (some 14)),(.full [1,0] (some 16)),(.full [1,0] (some 18)),(.full [1,1] none),(.full [1,1] (some 0)),(.full [1,1] (some 2)),(.full [1,1] (some 4)),(.full [1,1] (some 6)),(.full [1,1] (some 8)),(.full [1,1] (some 10)),(.full [1,1] (some 12))]

private theorem prefix_check_2_6 :
    inputChunk_2_6.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_7 : List CausalView := [(.full [1,1] (some 14)),(.full [1,1] (some 16)),(.full [1,1] (some 18)),(.full [1,2] none),(.full [1,2] (some 0)),(.full [1,2] (some 2)),(.full [1,2] (some 4)),(.full [1,2] (some 6)),(.full [1,2] (some 8)),(.full [1,2] (some 10)),(.full [1,2] (some 12)),(.full [1,2] (some 14)),(.full [1,2] (some 16)),(.full [1,2] (some 18)),(.full [1,3] none),(.full [1,3] (some 0)),(.full [1,3] (some 2)),(.full [1,3] (some 4)),(.full [1,3] (some 6)),(.full [1,3] (some 8)),(.full [1,3] (some 10)),(.full [1,3] (some 12)),(.full [1,3] (some 14)),(.full [1,3] (some 16)),(.full [1,3] (some 18)),(.full [1,4] none),(.full [1,4] (some 0)),(.full [1,4] (some 2)),(.full [1,4] (some 4)),(.full [1,4] (some 6)),(.full [1,4] (some 8)),(.full [1,4] (some 10)),(.full [1,4] (some 12)),(.full [1,4] (some 14)),(.full [1,4] (some 16)),(.full [1,4] (some 18)),(.full [1,5] none),(.full [1,5] (some 0)),(.full [1,5] (some 2)),(.full [1,5] (some 4)),(.full [1,5] (some 6)),(.full [1,5] (some 8)),(.full [1,5] (some 10)),(.full [1,5] (some 12)),(.full [1,5] (some 14)),(.full [1,5] (some 16)),(.full [1,5] (some 18)),(.full [1,6] none),(.full [1,6] (some 0)),(.full [1,6] (some 2)),(.full [1,6] (some 4)),(.full [1,6] (some 6)),(.full [1,6] (some 8)),(.full [1,6] (some 10)),(.full [1,6] (some 12)),(.full [1,6] (some 14)),(.full [1,6] (some 16)),(.full [1,6] (some 18)),(.full [1,7] none),(.full [1,7] (some 0)),(.full [1,7] (some 2)),(.full [1,7] (some 4)),(.full [1,7] (some 6)),(.full [1,7] (some 8))]

private theorem prefix_check_2_7 :
    inputChunk_2_7.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_8 : List CausalView := [(.full [1,7] (some 10)),(.full [1,7] (some 12)),(.full [1,7] (some 14)),(.full [1,7] (some 16)),(.full [1,7] (some 18)),(.full [1,8] none),(.full [1,8] (some 0)),(.full [1,8] (some 2)),(.full [1,8] (some 4)),(.full [1,8] (some 6)),(.full [1,8] (some 8)),(.full [1,8] (some 10)),(.full [1,8] (some 12)),(.full [1,8] (some 14)),(.full [1,8] (some 16)),(.full [1,8] (some 18)),(.full [1,9] none),(.full [1,9] (some 0)),(.full [1,9] (some 2)),(.full [1,9] (some 4)),(.full [1,9] (some 6)),(.full [1,9] (some 8)),(.full [1,9] (some 10)),(.full [1,9] (some 12)),(.full [1,9] (some 14)),(.full [1,9] (some 16)),(.full [1,9] (some 18)),(.full [1,10] none),(.full [1,10] (some 0)),(.full [1,10] (some 2)),(.full [1,10] (some 4)),(.full [1,10] (some 6)),(.full [1,10] (some 8)),(.full [1,10] (some 10)),(.full [1,10] (some 12)),(.full [1,10] (some 14)),(.full [1,10] (some 16)),(.full [1,10] (some 18)),(.full [1,11] none),(.full [1,11] (some 0)),(.full [1,11] (some 2)),(.full [1,11] (some 4)),(.full [1,11] (some 6)),(.full [1,11] (some 8)),(.full [1,11] (some 10)),(.full [1,11] (some 12)),(.full [1,11] (some 14)),(.full [1,11] (some 16)),(.full [1,11] (some 18)),(.full [1,12] none),(.full [1,12] (some 0)),(.full [1,12] (some 2)),(.full [1,12] (some 4)),(.full [1,12] (some 6)),(.full [1,12] (some 8)),(.full [1,12] (some 10)),(.full [1,12] (some 12)),(.full [1,12] (some 14)),(.full [1,12] (some 16)),(.full [1,12] (some 18)),(.full [1,13] none),(.full [1,13] (some 0)),(.full [1,13] (some 2)),(.full [1,13] (some 4))]

private theorem prefix_check_2_8 :
    inputChunk_2_8.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_9 : List CausalView := [(.full [1,13] (some 6)),(.full [1,13] (some 8)),(.full [1,13] (some 10)),(.full [1,13] (some 12)),(.full [1,13] (some 14)),(.full [1,13] (some 16)),(.full [1,13] (some 18)),(.full [1,14] none),(.full [1,14] (some 0)),(.full [1,14] (some 2)),(.full [1,14] (some 4)),(.full [1,14] (some 6)),(.full [1,14] (some 8)),(.full [1,14] (some 10)),(.full [1,14] (some 12)),(.full [1,14] (some 14)),(.full [1,14] (some 16)),(.full [1,14] (some 18)),(.full [1,15] none),(.full [1,15] (some 0)),(.full [1,15] (some 2)),(.full [1,15] (some 4)),(.full [1,15] (some 6)),(.full [1,15] (some 8)),(.full [1,15] (some 10)),(.full [1,15] (some 12)),(.full [1,15] (some 14)),(.full [1,15] (some 16)),(.full [1,15] (some 18)),(.full [1,16] none),(.full [1,16] (some 0)),(.full [1,16] (some 2)),(.full [1,16] (some 4)),(.full [1,16] (some 6)),(.full [1,16] (some 8)),(.full [1,16] (some 10)),(.full [1,16] (some 12)),(.full [1,16] (some 14)),(.full [1,16] (some 16)),(.full [1,16] (some 18)),(.full [1,17] none),(.full [1,17] (some 0)),(.full [1,17] (some 2)),(.full [1,17] (some 4)),(.full [1,17] (some 6)),(.full [1,17] (some 8)),(.full [1,17] (some 10)),(.full [1,17] (some 12)),(.full [1,17] (some 14)),(.full [1,17] (some 16)),(.full [1,17] (some 18)),(.full [1,18] none),(.full [1,18] (some 0)),(.full [1,18] (some 2)),(.full [1,18] (some 4)),(.full [1,18] (some 6)),(.full [1,18] (some 8)),(.full [1,18] (some 10)),(.full [1,18] (some 12)),(.full [1,18] (some 14)),(.full [1,18] (some 16)),(.full [1,18] (some 18)),(.full [2,0] none),(.full [2,0] (some 0))]

private theorem prefix_check_2_9 :
    inputChunk_2_9.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_10 : List CausalView := [(.full [2,0] (some 2)),(.full [2,0] (some 4)),(.full [2,0] (some 6)),(.full [2,0] (some 8)),(.full [2,0] (some 10)),(.full [2,0] (some 12)),(.full [2,0] (some 14)),(.full [2,0] (some 16)),(.full [2,0] (some 18)),(.full [2,1] none),(.full [2,1] (some 0)),(.full [2,1] (some 2)),(.full [2,1] (some 4)),(.full [2,1] (some 6)),(.full [2,1] (some 8)),(.full [2,1] (some 10)),(.full [2,1] (some 12)),(.full [2,1] (some 14)),(.full [2,1] (some 16)),(.full [2,1] (some 18)),(.full [2,2] none),(.full [2,2] (some 0)),(.full [2,2] (some 2)),(.full [2,2] (some 4)),(.full [2,2] (some 6)),(.full [2,2] (some 8)),(.full [2,2] (some 10)),(.full [2,2] (some 12)),(.full [2,2] (some 14)),(.full [2,2] (some 16)),(.full [2,2] (some 18)),(.full [2,3] none),(.full [2,3] (some 0)),(.full [2,3] (some 2)),(.full [2,3] (some 4)),(.full [2,3] (some 6)),(.full [2,3] (some 8)),(.full [2,3] (some 10)),(.full [2,3] (some 12)),(.full [2,3] (some 14)),(.full [2,3] (some 16)),(.full [2,3] (some 18)),(.full [2,4] none),(.full [2,4] (some 0)),(.full [2,4] (some 2)),(.full [2,4] (some 4)),(.full [2,4] (some 6)),(.full [2,4] (some 8)),(.full [2,4] (some 10)),(.full [2,4] (some 12)),(.full [2,4] (some 14)),(.full [2,4] (some 16)),(.full [2,4] (some 18)),(.full [2,5] none),(.full [2,5] (some 0)),(.full [2,5] (some 2)),(.full [2,5] (some 4)),(.full [2,5] (some 6)),(.full [2,5] (some 8)),(.full [2,5] (some 10)),(.full [2,5] (some 12)),(.full [2,5] (some 14)),(.full [2,5] (some 16)),(.full [2,5] (some 18))]

private theorem prefix_check_2_10 :
    inputChunk_2_10.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_11 : List CausalView := [(.full [2,6] none),(.full [2,6] (some 0)),(.full [2,6] (some 2)),(.full [2,6] (some 4)),(.full [2,6] (some 6)),(.full [2,6] (some 8)),(.full [2,6] (some 10)),(.full [2,6] (some 12)),(.full [2,6] (some 14)),(.full [2,6] (some 16)),(.full [2,6] (some 18)),(.full [2,7] none),(.full [2,7] (some 0)),(.full [2,7] (some 2)),(.full [2,7] (some 4)),(.full [2,7] (some 6)),(.full [2,7] (some 8)),(.full [2,7] (some 10)),(.full [2,7] (some 12)),(.full [2,7] (some 14)),(.full [2,7] (some 16)),(.full [2,7] (some 18)),(.full [2,8] none),(.full [2,8] (some 0)),(.full [2,8] (some 2)),(.full [2,8] (some 4)),(.full [2,8] (some 6)),(.full [2,8] (some 8)),(.full [2,8] (some 10)),(.full [2,8] (some 12)),(.full [2,8] (some 14)),(.full [2,8] (some 16)),(.full [2,8] (some 18)),(.full [2,9] none),(.full [2,9] (some 0)),(.full [2,9] (some 2)),(.full [2,9] (some 4)),(.full [2,9] (some 6)),(.full [2,9] (some 8)),(.full [2,9] (some 10)),(.full [2,9] (some 12)),(.full [2,9] (some 14)),(.full [2,9] (some 16)),(.full [2,9] (some 18)),(.full [2,10] none),(.full [2,10] (some 0)),(.full [2,10] (some 2)),(.full [2,10] (some 4)),(.full [2,10] (some 6)),(.full [2,10] (some 8)),(.full [2,10] (some 10)),(.full [2,10] (some 12)),(.full [2,10] (some 14)),(.full [2,10] (some 16)),(.full [2,10] (some 18)),(.full [2,11] none),(.full [2,11] (some 0)),(.full [2,11] (some 2)),(.full [2,11] (some 4)),(.full [2,11] (some 6)),(.full [2,11] (some 8)),(.full [2,11] (some 10)),(.full [2,11] (some 12)),(.full [2,11] (some 14))]

private theorem prefix_check_2_11 :
    inputChunk_2_11.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_12 : List CausalView := [(.full [2,11] (some 16)),(.full [2,11] (some 18)),(.full [2,12] none),(.full [2,12] (some 0)),(.full [2,12] (some 2)),(.full [2,12] (some 4)),(.full [2,12] (some 6)),(.full [2,12] (some 8)),(.full [2,12] (some 10)),(.full [2,12] (some 12)),(.full [2,12] (some 14)),(.full [2,12] (some 16)),(.full [2,12] (some 18)),(.full [2,13] none),(.full [2,13] (some 0)),(.full [2,13] (some 2)),(.full [2,13] (some 4)),(.full [2,13] (some 6)),(.full [2,13] (some 8)),(.full [2,13] (some 10)),(.full [2,13] (some 12)),(.full [2,13] (some 14)),(.full [2,13] (some 16)),(.full [2,13] (some 18)),(.full [2,14] none),(.full [2,14] (some 0)),(.full [2,14] (some 2)),(.full [2,14] (some 4)),(.full [2,14] (some 6)),(.full [2,14] (some 8)),(.full [2,14] (some 10)),(.full [2,14] (some 12)),(.full [2,14] (some 14)),(.full [2,14] (some 16)),(.full [2,14] (some 18)),(.full [2,15] none),(.full [2,15] (some 0)),(.full [2,15] (some 2)),(.full [2,15] (some 4)),(.full [2,15] (some 6)),(.full [2,15] (some 8)),(.full [2,15] (some 10)),(.full [2,15] (some 12)),(.full [2,15] (some 14)),(.full [2,15] (some 16)),(.full [2,15] (some 18)),(.full [2,16] none),(.full [2,16] (some 0)),(.full [2,16] (some 2)),(.full [2,16] (some 4)),(.full [2,16] (some 6)),(.full [2,16] (some 8)),(.full [2,16] (some 10)),(.full [2,16] (some 12)),(.full [2,16] (some 14)),(.full [2,16] (some 16)),(.full [2,16] (some 18)),(.full [2,17] none),(.full [2,17] (some 0)),(.full [2,17] (some 2)),(.full [2,17] (some 4)),(.full [2,17] (some 6)),(.full [2,17] (some 8)),(.full [2,17] (some 10))]

private theorem prefix_check_2_12 :
    inputChunk_2_12.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_13 : List CausalView := [(.full [2,17] (some 12)),(.full [2,17] (some 14)),(.full [2,17] (some 16)),(.full [2,17] (some 18)),(.full [2,18] none),(.full [2,18] (some 0)),(.full [2,18] (some 2)),(.full [2,18] (some 4)),(.full [2,18] (some 6)),(.full [2,18] (some 8)),(.full [2,18] (some 10)),(.full [2,18] (some 12)),(.full [2,18] (some 14)),(.full [2,18] (some 16)),(.full [2,18] (some 18)),(.full [3,0] none),(.full [3,0] (some 0)),(.full [3,0] (some 2)),(.full [3,0] (some 4)),(.full [3,0] (some 6)),(.full [3,0] (some 8)),(.full [3,0] (some 10)),(.full [3,0] (some 12)),(.full [3,0] (some 14)),(.full [3,0] (some 16)),(.full [3,0] (some 18)),(.full [3,1] none),(.full [3,1] (some 0)),(.full [3,1] (some 2)),(.full [3,1] (some 4)),(.full [3,1] (some 6)),(.full [3,1] (some 8)),(.full [3,1] (some 10)),(.full [3,1] (some 12)),(.full [3,1] (some 14)),(.full [3,1] (some 16)),(.full [3,1] (some 18)),(.full [3,2] none),(.full [3,2] (some 0)),(.full [3,2] (some 2)),(.full [3,2] (some 4)),(.full [3,2] (some 6)),(.full [3,2] (some 8)),(.full [3,2] (some 10)),(.full [3,2] (some 12)),(.full [3,2] (some 14)),(.full [3,2] (some 16)),(.full [3,2] (some 18)),(.full [3,3] none),(.full [3,3] (some 0)),(.full [3,3] (some 2)),(.full [3,3] (some 4)),(.full [3,3] (some 6)),(.full [3,3] (some 8)),(.full [3,3] (some 10)),(.full [3,3] (some 12)),(.full [3,3] (some 14)),(.full [3,3] (some 16)),(.full [3,3] (some 18)),(.full [3,4] none),(.full [3,4] (some 0)),(.full [3,4] (some 2)),(.full [3,4] (some 4)),(.full [3,4] (some 6))]

private theorem prefix_check_2_13 :
    inputChunk_2_13.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_14 : List CausalView := [(.full [3,4] (some 8)),(.full [3,4] (some 10)),(.full [3,4] (some 12)),(.full [3,4] (some 14)),(.full [3,4] (some 16)),(.full [3,4] (some 18)),(.full [3,5] none),(.full [3,5] (some 0)),(.full [3,5] (some 2)),(.full [3,5] (some 4)),(.full [3,5] (some 6)),(.full [3,5] (some 8)),(.full [3,5] (some 10)),(.full [3,5] (some 12)),(.full [3,5] (some 14)),(.full [3,5] (some 16)),(.full [3,5] (some 18)),(.full [3,6] none),(.full [3,6] (some 0)),(.full [3,6] (some 2)),(.full [3,6] (some 4)),(.full [3,6] (some 6)),(.full [3,6] (some 8)),(.full [3,6] (some 10)),(.full [3,6] (some 12)),(.full [3,6] (some 14)),(.full [3,6] (some 16)),(.full [3,6] (some 18)),(.full [3,7] none),(.full [3,7] (some 0)),(.full [3,7] (some 2)),(.full [3,7] (some 4)),(.full [3,7] (some 6)),(.full [3,7] (some 8)),(.full [3,7] (some 10)),(.full [3,7] (some 12)),(.full [3,7] (some 14)),(.full [3,7] (some 16)),(.full [3,7] (some 18)),(.full [3,8] none),(.full [3,8] (some 0)),(.full [3,8] (some 2)),(.full [3,8] (some 4)),(.full [3,8] (some 6)),(.full [3,8] (some 8)),(.full [3,8] (some 10)),(.full [3,8] (some 12)),(.full [3,8] (some 14)),(.full [3,8] (some 16)),(.full [3,8] (some 18)),(.full [3,9] none),(.full [3,9] (some 0)),(.full [3,9] (some 2)),(.full [3,9] (some 4)),(.full [3,9] (some 6)),(.full [3,9] (some 8)),(.full [3,9] (some 10)),(.full [3,9] (some 12)),(.full [3,9] (some 14)),(.full [3,9] (some 16)),(.full [3,9] (some 18)),(.full [3,10] none),(.full [3,10] (some 0)),(.full [3,10] (some 2))]

private theorem prefix_check_2_14 :
    inputChunk_2_14.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_15 : List CausalView := [(.full [3,10] (some 4)),(.full [3,10] (some 6)),(.full [3,10] (some 8)),(.full [3,10] (some 10)),(.full [3,10] (some 12)),(.full [3,10] (some 14)),(.full [3,10] (some 16)),(.full [3,10] (some 18)),(.full [3,11] none),(.full [3,11] (some 0)),(.full [3,11] (some 2)),(.full [3,11] (some 4)),(.full [3,11] (some 6)),(.full [3,11] (some 8)),(.full [3,11] (some 10)),(.full [3,11] (some 12)),(.full [3,11] (some 14)),(.full [3,11] (some 16)),(.full [3,11] (some 18)),(.full [3,12] none),(.full [3,12] (some 0)),(.full [3,12] (some 2)),(.full [3,12] (some 4)),(.full [3,12] (some 6)),(.full [3,12] (some 8)),(.full [3,12] (some 10)),(.full [3,12] (some 12)),(.full [3,12] (some 14)),(.full [3,12] (some 16)),(.full [3,12] (some 18)),(.full [3,13] none),(.full [3,13] (some 0)),(.full [3,13] (some 2)),(.full [3,13] (some 4)),(.full [3,13] (some 6)),(.full [3,13] (some 8)),(.full [3,13] (some 10)),(.full [3,13] (some 12)),(.full [3,13] (some 14)),(.full [3,13] (some 16)),(.full [3,13] (some 18)),(.full [3,14] none),(.full [3,14] (some 0)),(.full [3,14] (some 2)),(.full [3,14] (some 4)),(.full [3,14] (some 6)),(.full [3,14] (some 8)),(.full [3,14] (some 10)),(.full [3,14] (some 12)),(.full [3,14] (some 14)),(.full [3,14] (some 16)),(.full [3,14] (some 18)),(.full [3,15] none),(.full [3,15] (some 0)),(.full [3,15] (some 2)),(.full [3,15] (some 4)),(.full [3,15] (some 6)),(.full [3,15] (some 8)),(.full [3,15] (some 10)),(.full [3,15] (some 12)),(.full [3,15] (some 14)),(.full [3,15] (some 16)),(.full [3,15] (some 18)),(.full [3,16] none)]

private theorem prefix_check_2_15 :
    inputChunk_2_15.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_16 : List CausalView := [(.full [3,16] (some 0)),(.full [3,16] (some 2)),(.full [3,16] (some 4)),(.full [3,16] (some 6)),(.full [3,16] (some 8)),(.full [3,16] (some 10)),(.full [3,16] (some 12)),(.full [3,16] (some 14)),(.full [3,16] (some 16)),(.full [3,16] (some 18)),(.full [3,17] none),(.full [3,17] (some 0)),(.full [3,17] (some 2)),(.full [3,17] (some 4)),(.full [3,17] (some 6)),(.full [3,17] (some 8)),(.full [3,17] (some 10)),(.full [3,17] (some 12)),(.full [3,17] (some 14)),(.full [3,17] (some 16)),(.full [3,17] (some 18)),(.full [3,18] none),(.full [3,18] (some 0)),(.full [3,18] (some 2)),(.full [3,18] (some 4)),(.full [3,18] (some 6)),(.full [3,18] (some 8)),(.full [3,18] (some 10)),(.full [3,18] (some 12)),(.full [3,18] (some 14)),(.full [3,18] (some 16)),(.full [3,18] (some 18)),(.full [4,0] none),(.full [4,0] (some 0)),(.full [4,0] (some 2)),(.full [4,0] (some 4)),(.full [4,0] (some 6)),(.full [4,0] (some 8)),(.full [4,0] (some 10)),(.full [4,0] (some 12)),(.full [4,0] (some 14)),(.full [4,0] (some 16)),(.full [4,0] (some 18)),(.full [4,1] none),(.full [4,1] (some 0)),(.full [4,1] (some 2)),(.full [4,1] (some 4)),(.full [4,1] (some 6)),(.full [4,1] (some 8)),(.full [4,1] (some 10)),(.full [4,1] (some 12)),(.full [4,1] (some 14)),(.full [4,1] (some 16)),(.full [4,1] (some 18)),(.full [4,2] none),(.full [4,2] (some 0)),(.full [4,2] (some 2)),(.full [4,2] (some 4)),(.full [4,2] (some 6)),(.full [4,2] (some 8)),(.full [4,2] (some 10)),(.full [4,2] (some 12)),(.full [4,2] (some 14)),(.full [4,2] (some 16))]

private theorem prefix_check_2_16 :
    inputChunk_2_16.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_17 : List CausalView := [(.full [4,2] (some 18)),(.full [4,3] none),(.full [4,3] (some 0)),(.full [4,3] (some 2)),(.full [4,3] (some 4)),(.full [4,3] (some 6)),(.full [4,3] (some 8)),(.full [4,3] (some 10)),(.full [4,3] (some 12)),(.full [4,3] (some 14)),(.full [4,3] (some 16)),(.full [4,3] (some 18)),(.full [4,4] none),(.full [4,4] (some 0)),(.full [4,4] (some 2)),(.full [4,4] (some 4)),(.full [4,4] (some 6)),(.full [4,4] (some 8)),(.full [4,4] (some 10)),(.full [4,4] (some 12)),(.full [4,4] (some 14)),(.full [4,4] (some 16)),(.full [4,4] (some 18)),(.full [4,5] none),(.full [4,5] (some 0)),(.full [4,5] (some 2)),(.full [4,5] (some 4)),(.full [4,5] (some 6)),(.full [4,5] (some 8)),(.full [4,5] (some 10)),(.full [4,5] (some 12)),(.full [4,5] (some 14)),(.full [4,5] (some 16)),(.full [4,5] (some 18)),(.full [4,6] none),(.full [4,6] (some 0)),(.full [4,6] (some 2)),(.full [4,6] (some 4)),(.full [4,6] (some 6)),(.full [4,6] (some 8)),(.full [4,6] (some 10)),(.full [4,6] (some 12)),(.full [4,6] (some 14)),(.full [4,6] (some 16)),(.full [4,6] (some 18)),(.full [4,7] none),(.full [4,7] (some 0)),(.full [4,7] (some 2)),(.full [4,7] (some 4)),(.full [4,7] (some 6)),(.full [4,7] (some 8)),(.full [4,7] (some 10)),(.full [4,7] (some 12)),(.full [4,7] (some 14)),(.full [4,7] (some 16)),(.full [4,7] (some 18)),(.full [4,8] none),(.full [4,8] (some 0)),(.full [4,8] (some 2)),(.full [4,8] (some 4)),(.full [4,8] (some 6)),(.full [4,8] (some 8)),(.full [4,8] (some 10)),(.full [4,8] (some 12))]

private theorem prefix_check_2_17 :
    inputChunk_2_17.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_18 : List CausalView := [(.full [4,8] (some 14)),(.full [4,8] (some 16)),(.full [4,8] (some 18)),(.full [4,9] none),(.full [4,9] (some 0)),(.full [4,9] (some 2)),(.full [4,9] (some 4)),(.full [4,9] (some 6)),(.full [4,9] (some 8)),(.full [4,9] (some 10)),(.full [4,9] (some 12)),(.full [4,9] (some 14)),(.full [4,9] (some 16)),(.full [4,9] (some 18)),(.full [4,10] none),(.full [4,10] (some 0)),(.full [4,10] (some 2)),(.full [4,10] (some 4)),(.full [4,10] (some 6)),(.full [4,10] (some 8)),(.full [4,10] (some 10)),(.full [4,10] (some 12)),(.full [4,10] (some 14)),(.full [4,10] (some 16)),(.full [4,10] (some 18)),(.full [4,11] none),(.full [4,11] (some 0)),(.full [4,11] (some 2)),(.full [4,11] (some 4)),(.full [4,11] (some 6)),(.full [4,11] (some 8)),(.full [4,11] (some 10)),(.full [4,11] (some 12)),(.full [4,11] (some 14)),(.full [4,11] (some 16)),(.full [4,11] (some 18)),(.full [4,12] none),(.full [4,12] (some 0)),(.full [4,12] (some 2)),(.full [4,12] (some 4)),(.full [4,12] (some 6)),(.full [4,12] (some 8)),(.full [4,12] (some 10)),(.full [4,12] (some 12)),(.full [4,12] (some 14)),(.full [4,12] (some 16)),(.full [4,12] (some 18)),(.full [4,13] none),(.full [4,13] (some 0)),(.full [4,13] (some 2)),(.full [4,13] (some 4)),(.full [4,13] (some 6)),(.full [4,13] (some 8)),(.full [4,13] (some 10)),(.full [4,13] (some 12)),(.full [4,13] (some 14)),(.full [4,13] (some 16)),(.full [4,13] (some 18)),(.full [4,14] none),(.full [4,14] (some 0)),(.full [4,14] (some 2)),(.full [4,14] (some 4)),(.full [4,14] (some 6)),(.full [4,14] (some 8))]

private theorem prefix_check_2_18 :
    inputChunk_2_18.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_19 : List CausalView := [(.full [4,14] (some 10)),(.full [4,14] (some 12)),(.full [4,14] (some 14)),(.full [4,14] (some 16)),(.full [4,14] (some 18)),(.full [4,15] none),(.full [4,15] (some 0)),(.full [4,15] (some 2)),(.full [4,15] (some 4)),(.full [4,15] (some 6)),(.full [4,15] (some 8)),(.full [4,15] (some 10)),(.full [4,15] (some 12)),(.full [4,15] (some 14)),(.full [4,15] (some 16)),(.full [4,15] (some 18)),(.full [4,16] none),(.full [4,16] (some 0)),(.full [4,16] (some 2)),(.full [4,16] (some 4)),(.full [4,16] (some 6)),(.full [4,16] (some 8)),(.full [4,16] (some 10)),(.full [4,16] (some 12)),(.full [4,16] (some 14)),(.full [4,16] (some 16)),(.full [4,16] (some 18)),(.full [4,17] none),(.full [4,17] (some 0)),(.full [4,17] (some 2)),(.full [4,17] (some 4)),(.full [4,17] (some 6)),(.full [4,17] (some 8)),(.full [4,17] (some 10)),(.full [4,17] (some 12)),(.full [4,17] (some 14)),(.full [4,17] (some 16)),(.full [4,17] (some 18)),(.full [4,18] none),(.full [4,18] (some 0)),(.full [4,18] (some 2)),(.full [4,18] (some 4)),(.full [4,18] (some 6)),(.full [4,18] (some 8)),(.full [4,18] (some 10)),(.full [4,18] (some 12)),(.full [4,18] (some 14)),(.full [4,18] (some 16)),(.full [4,18] (some 18)),(.full [5,0] none),(.full [5,0] (some 0)),(.full [5,0] (some 2)),(.full [5,0] (some 4)),(.full [5,0] (some 6)),(.full [5,0] (some 8)),(.full [5,0] (some 10)),(.full [5,0] (some 12)),(.full [5,0] (some 14)),(.full [5,0] (some 16)),(.full [5,0] (some 18)),(.full [5,1] none),(.full [5,1] (some 0)),(.full [5,1] (some 2)),(.full [5,1] (some 4))]

private theorem prefix_check_2_19 :
    inputChunk_2_19.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_20 : List CausalView := [(.full [5,1] (some 6)),(.full [5,1] (some 8)),(.full [5,1] (some 10)),(.full [5,1] (some 12)),(.full [5,1] (some 14)),(.full [5,1] (some 16)),(.full [5,1] (some 18)),(.full [5,2] none),(.full [5,2] (some 0)),(.full [5,2] (some 2)),(.full [5,2] (some 4)),(.full [5,2] (some 6)),(.full [5,2] (some 8)),(.full [5,2] (some 10)),(.full [5,2] (some 12)),(.full [5,2] (some 14)),(.full [5,2] (some 16)),(.full [5,2] (some 18)),(.full [5,3] none),(.full [5,3] (some 0)),(.full [5,3] (some 2)),(.full [5,3] (some 4)),(.full [5,3] (some 6)),(.full [5,3] (some 8)),(.full [5,3] (some 10)),(.full [5,3] (some 12)),(.full [5,3] (some 14)),(.full [5,3] (some 16)),(.full [5,3] (some 18)),(.full [5,4] none),(.full [5,4] (some 0)),(.full [5,4] (some 2)),(.full [5,4] (some 4)),(.full [5,4] (some 6)),(.full [5,4] (some 8)),(.full [5,4] (some 10)),(.full [5,4] (some 12)),(.full [5,4] (some 14)),(.full [5,4] (some 16)),(.full [5,4] (some 18)),(.full [5,5] none),(.full [5,5] (some 0)),(.full [5,5] (some 2)),(.full [5,5] (some 4)),(.full [5,5] (some 6)),(.full [5,5] (some 8)),(.full [5,5] (some 10)),(.full [5,5] (some 12)),(.full [5,5] (some 14)),(.full [5,5] (some 16)),(.full [5,5] (some 18)),(.full [5,6] none),(.full [5,6] (some 0)),(.full [5,6] (some 2)),(.full [5,6] (some 4)),(.full [5,6] (some 6)),(.full [5,6] (some 8)),(.full [5,6] (some 10)),(.full [5,6] (some 12)),(.full [5,6] (some 14)),(.full [5,6] (some 16)),(.full [5,6] (some 18)),(.full [5,7] none),(.full [5,7] (some 0))]

private theorem prefix_check_2_20 :
    inputChunk_2_20.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_21 : List CausalView := [(.full [5,7] (some 2)),(.full [5,7] (some 4)),(.full [5,7] (some 6)),(.full [5,7] (some 8)),(.full [5,7] (some 10)),(.full [5,7] (some 12)),(.full [5,7] (some 14)),(.full [5,7] (some 16)),(.full [5,7] (some 18)),(.full [5,8] none),(.full [5,8] (some 0)),(.full [5,8] (some 2)),(.full [5,8] (some 4)),(.full [5,8] (some 6)),(.full [5,8] (some 8)),(.full [5,8] (some 10)),(.full [5,8] (some 12)),(.full [5,8] (some 14)),(.full [5,8] (some 16)),(.full [5,8] (some 18)),(.full [5,9] none),(.full [5,9] (some 0)),(.full [5,9] (some 2)),(.full [5,9] (some 4)),(.full [5,9] (some 6)),(.full [5,9] (some 8)),(.full [5,9] (some 10)),(.full [5,9] (some 12)),(.full [5,9] (some 14)),(.full [5,9] (some 16)),(.full [5,9] (some 18)),(.full [5,10] none),(.full [5,10] (some 0)),(.full [5,10] (some 2)),(.full [5,10] (some 4)),(.full [5,10] (some 6)),(.full [5,10] (some 8)),(.full [5,10] (some 10)),(.full [5,10] (some 12)),(.full [5,10] (some 14)),(.full [5,10] (some 16)),(.full [5,10] (some 18)),(.full [5,11] none),(.full [5,11] (some 0)),(.full [5,11] (some 2)),(.full [5,11] (some 4)),(.full [5,11] (some 6)),(.full [5,11] (some 8)),(.full [5,11] (some 10)),(.full [5,11] (some 12)),(.full [5,11] (some 14)),(.full [5,11] (some 16)),(.full [5,11] (some 18)),(.full [5,12] none),(.full [5,12] (some 0)),(.full [5,12] (some 2)),(.full [5,12] (some 4)),(.full [5,12] (some 6)),(.full [5,12] (some 8)),(.full [5,12] (some 10)),(.full [5,12] (some 12)),(.full [5,12] (some 14)),(.full [5,12] (some 16)),(.full [5,12] (some 18))]

private theorem prefix_check_2_21 :
    inputChunk_2_21.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_22 : List CausalView := [(.full [5,13] none),(.full [5,13] (some 0)),(.full [5,13] (some 2)),(.full [5,13] (some 4)),(.full [5,13] (some 6)),(.full [5,13] (some 8)),(.full [5,13] (some 10)),(.full [5,13] (some 12)),(.full [5,13] (some 14)),(.full [5,13] (some 16)),(.full [5,13] (some 18)),(.full [5,14] none),(.full [5,14] (some 0)),(.full [5,14] (some 2)),(.full [5,14] (some 4)),(.full [5,14] (some 6)),(.full [5,14] (some 8)),(.full [5,14] (some 10)),(.full [5,14] (some 12)),(.full [5,14] (some 14)),(.full [5,14] (some 16)),(.full [5,14] (some 18)),(.full [5,15] none),(.full [5,15] (some 0)),(.full [5,15] (some 2)),(.full [5,15] (some 4)),(.full [5,15] (some 6)),(.full [5,15] (some 8)),(.full [5,15] (some 10)),(.full [5,15] (some 12)),(.full [5,15] (some 14)),(.full [5,15] (some 16)),(.full [5,15] (some 18)),(.full [5,16] none),(.full [5,16] (some 0)),(.full [5,16] (some 2)),(.full [5,16] (some 4)),(.full [5,16] (some 6)),(.full [5,16] (some 8)),(.full [5,16] (some 10)),(.full [5,16] (some 12)),(.full [5,16] (some 14)),(.full [5,16] (some 16)),(.full [5,16] (some 18)),(.full [5,17] none),(.full [5,17] (some 0)),(.full [5,17] (some 2)),(.full [5,17] (some 4)),(.full [5,17] (some 6)),(.full [5,17] (some 8)),(.full [5,17] (some 10)),(.full [5,17] (some 12)),(.full [5,17] (some 14)),(.full [5,17] (some 16)),(.full [5,17] (some 18)),(.full [5,18] none),(.full [5,18] (some 0)),(.full [5,18] (some 2)),(.full [5,18] (some 4)),(.full [5,18] (some 6)),(.full [5,18] (some 8)),(.full [5,18] (some 10)),(.full [5,18] (some 12)),(.full [5,18] (some 14))]

private theorem prefix_check_2_22 :
    inputChunk_2_22.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_23 : List CausalView := [(.full [5,18] (some 16)),(.full [5,18] (some 18)),(.full [6,0] none),(.full [6,0] (some 0)),(.full [6,0] (some 2)),(.full [6,0] (some 4)),(.full [6,0] (some 6)),(.full [6,0] (some 8)),(.full [6,0] (some 10)),(.full [6,0] (some 12)),(.full [6,0] (some 14)),(.full [6,0] (some 16)),(.full [6,0] (some 18)),(.full [6,1] none),(.full [6,1] (some 0)),(.full [6,1] (some 2)),(.full [6,1] (some 4)),(.full [6,1] (some 6)),(.full [6,1] (some 8)),(.full [6,1] (some 10)),(.full [6,1] (some 12)),(.full [6,1] (some 14)),(.full [6,1] (some 16)),(.full [6,1] (some 18)),(.full [6,2] none),(.full [6,2] (some 0)),(.full [6,2] (some 2)),(.full [6,2] (some 4)),(.full [6,2] (some 6)),(.full [6,2] (some 8)),(.full [6,2] (some 10)),(.full [6,2] (some 12)),(.full [6,2] (some 14)),(.full [6,2] (some 16)),(.full [6,2] (some 18)),(.full [6,3] none),(.full [6,3] (some 0)),(.full [6,3] (some 2)),(.full [6,3] (some 4)),(.full [6,3] (some 6)),(.full [6,3] (some 8)),(.full [6,3] (some 10)),(.full [6,3] (some 12)),(.full [6,3] (some 14)),(.full [6,3] (some 16)),(.full [6,3] (some 18)),(.full [6,4] none),(.full [6,4] (some 0)),(.full [6,4] (some 2)),(.full [6,4] (some 4)),(.full [6,4] (some 6)),(.full [6,4] (some 8)),(.full [6,4] (some 10)),(.full [6,4] (some 12)),(.full [6,4] (some 14)),(.full [6,4] (some 16)),(.full [6,4] (some 18)),(.full [6,5] none),(.full [6,5] (some 0)),(.full [6,5] (some 2)),(.full [6,5] (some 4)),(.full [6,5] (some 6)),(.full [6,5] (some 8)),(.full [6,5] (some 10))]

private theorem prefix_check_2_23 :
    inputChunk_2_23.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_24 : List CausalView := [(.full [6,5] (some 12)),(.full [6,5] (some 14)),(.full [6,5] (some 16)),(.full [6,5] (some 18)),(.full [6,6] none),(.full [6,6] (some 0)),(.full [6,6] (some 2)),(.full [6,6] (some 4)),(.full [6,6] (some 6)),(.full [6,6] (some 8)),(.full [6,6] (some 10)),(.full [6,6] (some 12)),(.full [6,6] (some 14)),(.full [6,6] (some 16)),(.full [6,6] (some 18)),(.full [6,7] none),(.full [6,7] (some 0)),(.full [6,7] (some 2)),(.full [6,7] (some 4)),(.full [6,7] (some 6)),(.full [6,7] (some 8)),(.full [6,7] (some 10)),(.full [6,7] (some 12)),(.full [6,7] (some 14)),(.full [6,7] (some 16)),(.full [6,7] (some 18)),(.full [6,8] none),(.full [6,8] (some 0)),(.full [6,8] (some 2)),(.full [6,8] (some 4)),(.full [6,8] (some 6)),(.full [6,8] (some 8)),(.full [6,8] (some 10)),(.full [6,8] (some 12)),(.full [6,8] (some 14)),(.full [6,8] (some 16)),(.full [6,8] (some 18)),(.full [6,9] none),(.full [6,9] (some 0)),(.full [6,9] (some 2)),(.full [6,9] (some 4)),(.full [6,9] (some 6)),(.full [6,9] (some 8)),(.full [6,9] (some 10)),(.full [6,9] (some 12)),(.full [6,9] (some 14)),(.full [6,9] (some 16)),(.full [6,9] (some 18)),(.full [6,10] none),(.full [6,10] (some 0)),(.full [6,10] (some 2)),(.full [6,10] (some 4)),(.full [6,10] (some 6)),(.full [6,10] (some 8)),(.full [6,10] (some 10)),(.full [6,10] (some 12)),(.full [6,10] (some 14)),(.full [6,10] (some 16)),(.full [6,10] (some 18)),(.full [6,11] none),(.full [6,11] (some 0)),(.full [6,11] (some 2)),(.full [6,11] (some 4)),(.full [6,11] (some 6))]

private theorem prefix_check_2_24 :
    inputChunk_2_24.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_25 : List CausalView := [(.full [6,11] (some 8)),(.full [6,11] (some 10)),(.full [6,11] (some 12)),(.full [6,11] (some 14)),(.full [6,11] (some 16)),(.full [6,11] (some 18)),(.full [6,12] none),(.full [6,12] (some 0)),(.full [6,12] (some 2)),(.full [6,12] (some 4)),(.full [6,12] (some 6)),(.full [6,12] (some 8)),(.full [6,12] (some 10)),(.full [6,12] (some 12)),(.full [6,12] (some 14)),(.full [6,12] (some 16)),(.full [6,12] (some 18)),(.full [6,13] none),(.full [6,13] (some 0)),(.full [6,13] (some 2)),(.full [6,13] (some 4)),(.full [6,13] (some 6)),(.full [6,13] (some 8)),(.full [6,13] (some 10)),(.full [6,13] (some 12)),(.full [6,13] (some 14)),(.full [6,13] (some 16)),(.full [6,13] (some 18)),(.full [6,14] none),(.full [6,14] (some 0)),(.full [6,14] (some 2)),(.full [6,14] (some 4)),(.full [6,14] (some 6)),(.full [6,14] (some 8)),(.full [6,14] (some 10)),(.full [6,14] (some 12)),(.full [6,14] (some 14)),(.full [6,14] (some 16)),(.full [6,14] (some 18)),(.full [6,15] none),(.full [6,15] (some 0)),(.full [6,15] (some 2)),(.full [6,15] (some 4)),(.full [6,15] (some 6)),(.full [6,15] (some 8)),(.full [6,15] (some 10)),(.full [6,15] (some 12)),(.full [6,15] (some 14)),(.full [6,15] (some 16)),(.full [6,15] (some 18)),(.full [6,16] none),(.full [6,16] (some 0)),(.full [6,16] (some 2)),(.full [6,16] (some 4)),(.full [6,16] (some 6)),(.full [6,16] (some 8)),(.full [6,16] (some 10)),(.full [6,16] (some 12)),(.full [6,16] (some 14)),(.full [6,16] (some 16)),(.full [6,16] (some 18)),(.full [6,17] none),(.full [6,17] (some 0)),(.full [6,17] (some 2))]

private theorem prefix_check_2_25 :
    inputChunk_2_25.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_26 : List CausalView := [(.full [6,17] (some 4)),(.full [6,17] (some 6)),(.full [6,17] (some 8)),(.full [6,17] (some 10)),(.full [6,17] (some 12)),(.full [6,17] (some 14)),(.full [6,17] (some 16)),(.full [6,17] (some 18)),(.full [6,18] none),(.full [6,18] (some 0)),(.full [6,18] (some 2)),(.full [6,18] (some 4)),(.full [6,18] (some 6)),(.full [6,18] (some 8)),(.full [6,18] (some 10)),(.full [6,18] (some 12)),(.full [6,18] (some 14)),(.full [6,18] (some 16)),(.full [6,18] (some 18)),(.full [7,0] none),(.full [7,0] (some 0)),(.full [7,0] (some 2)),(.full [7,0] (some 4)),(.full [7,0] (some 6)),(.full [7,0] (some 8)),(.full [7,0] (some 10)),(.full [7,0] (some 12)),(.full [7,0] (some 14)),(.full [7,0] (some 16)),(.full [7,0] (some 18)),(.full [7,1] none),(.full [7,1] (some 0)),(.full [7,1] (some 2)),(.full [7,1] (some 4)),(.full [7,1] (some 6)),(.full [7,1] (some 8)),(.full [7,1] (some 10)),(.full [7,1] (some 12)),(.full [7,1] (some 14)),(.full [7,1] (some 16)),(.full [7,1] (some 18)),(.full [7,2] none),(.full [7,2] (some 0)),(.full [7,2] (some 2)),(.full [7,2] (some 4)),(.full [7,2] (some 6)),(.full [7,2] (some 8)),(.full [7,2] (some 10)),(.full [7,2] (some 12)),(.full [7,2] (some 14)),(.full [7,2] (some 16)),(.full [7,2] (some 18)),(.full [7,3] none),(.full [7,3] (some 0)),(.full [7,3] (some 2)),(.full [7,3] (some 4)),(.full [7,3] (some 6)),(.full [7,3] (some 8)),(.full [7,3] (some 10)),(.full [7,3] (some 12)),(.full [7,3] (some 14)),(.full [7,3] (some 16)),(.full [7,3] (some 18)),(.full [7,4] none)]

private theorem prefix_check_2_26 :
    inputChunk_2_26.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_27 : List CausalView := [(.full [7,4] (some 0)),(.full [7,4] (some 2)),(.full [7,4] (some 4)),(.full [7,4] (some 6)),(.full [7,4] (some 8)),(.full [7,4] (some 10)),(.full [7,4] (some 12)),(.full [7,4] (some 14)),(.full [7,4] (some 16)),(.full [7,4] (some 18)),(.full [7,5] none),(.full [7,5] (some 0)),(.full [7,5] (some 2)),(.full [7,5] (some 4)),(.full [7,5] (some 6)),(.full [7,5] (some 8)),(.full [7,5] (some 10)),(.full [7,5] (some 12)),(.full [7,5] (some 14)),(.full [7,5] (some 16)),(.full [7,5] (some 18)),(.full [7,6] none),(.full [7,6] (some 0)),(.full [7,6] (some 2)),(.full [7,6] (some 4)),(.full [7,6] (some 6)),(.full [7,6] (some 8)),(.full [7,6] (some 10)),(.full [7,6] (some 12)),(.full [7,6] (some 14)),(.full [7,6] (some 16)),(.full [7,6] (some 18)),(.full [7,7] none),(.full [7,7] (some 0)),(.full [7,7] (some 2)),(.full [7,7] (some 4)),(.full [7,7] (some 6)),(.full [7,7] (some 8)),(.full [7,7] (some 10)),(.full [7,7] (some 12)),(.full [7,7] (some 14)),(.full [7,7] (some 16)),(.full [7,7] (some 18)),(.full [7,8] none),(.full [7,8] (some 0)),(.full [7,8] (some 2)),(.full [7,8] (some 4)),(.full [7,8] (some 6)),(.full [7,8] (some 8)),(.full [7,8] (some 10)),(.full [7,8] (some 12)),(.full [7,8] (some 14)),(.full [7,8] (some 16)),(.full [7,8] (some 18)),(.full [7,9] none),(.full [7,9] (some 0)),(.full [7,9] (some 2)),(.full [7,9] (some 4)),(.full [7,9] (some 6)),(.full [7,9] (some 8)),(.full [7,9] (some 10)),(.full [7,9] (some 12)),(.full [7,9] (some 14)),(.full [7,9] (some 16))]

private theorem prefix_check_2_27 :
    inputChunk_2_27.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_28 : List CausalView := [(.full [7,9] (some 18)),(.full [7,10] none),(.full [7,10] (some 0)),(.full [7,10] (some 2)),(.full [7,10] (some 4)),(.full [7,10] (some 6)),(.full [7,10] (some 8)),(.full [7,10] (some 10)),(.full [7,10] (some 12)),(.full [7,10] (some 14)),(.full [7,10] (some 16)),(.full [7,10] (some 18)),(.full [7,11] none),(.full [7,11] (some 0)),(.full [7,11] (some 2)),(.full [7,11] (some 4)),(.full [7,11] (some 6)),(.full [7,11] (some 8)),(.full [7,11] (some 10)),(.full [7,11] (some 12)),(.full [7,11] (some 14)),(.full [7,11] (some 16)),(.full [7,11] (some 18)),(.full [7,12] none),(.full [7,12] (some 0)),(.full [7,12] (some 2)),(.full [7,12] (some 4)),(.full [7,12] (some 6)),(.full [7,12] (some 8)),(.full [7,12] (some 10)),(.full [7,12] (some 12)),(.full [7,12] (some 14)),(.full [7,12] (some 16)),(.full [7,12] (some 18)),(.full [7,13] none),(.full [7,13] (some 0)),(.full [7,13] (some 2)),(.full [7,13] (some 4)),(.full [7,13] (some 6)),(.full [7,13] (some 8)),(.full [7,13] (some 10)),(.full [7,13] (some 12)),(.full [7,13] (some 14)),(.full [7,13] (some 16)),(.full [7,13] (some 18)),(.full [7,14] none),(.full [7,14] (some 0)),(.full [7,14] (some 2)),(.full [7,14] (some 4)),(.full [7,14] (some 6)),(.full [7,14] (some 8)),(.full [7,14] (some 10)),(.full [7,14] (some 12)),(.full [7,14] (some 14)),(.full [7,14] (some 16)),(.full [7,14] (some 18)),(.full [7,15] none),(.full [7,15] (some 0)),(.full [7,15] (some 2)),(.full [7,15] (some 4)),(.full [7,15] (some 6)),(.full [7,15] (some 8)),(.full [7,15] (some 10)),(.full [7,15] (some 12))]

private theorem prefix_check_2_28 :
    inputChunk_2_28.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_29 : List CausalView := [(.full [7,15] (some 14)),(.full [7,15] (some 16)),(.full [7,15] (some 18)),(.full [7,16] none),(.full [7,16] (some 0)),(.full [7,16] (some 2)),(.full [7,16] (some 4)),(.full [7,16] (some 6)),(.full [7,16] (some 8)),(.full [7,16] (some 10)),(.full [7,16] (some 12)),(.full [7,16] (some 14)),(.full [7,16] (some 16)),(.full [7,16] (some 18)),(.full [7,17] none),(.full [7,17] (some 0)),(.full [7,17] (some 2)),(.full [7,17] (some 4)),(.full [7,17] (some 6)),(.full [7,17] (some 8)),(.full [7,17] (some 10)),(.full [7,17] (some 12)),(.full [7,17] (some 14)),(.full [7,17] (some 16)),(.full [7,17] (some 18)),(.full [7,18] none),(.full [7,18] (some 0)),(.full [7,18] (some 2)),(.full [7,18] (some 4)),(.full [7,18] (some 6)),(.full [7,18] (some 8)),(.full [7,18] (some 10)),(.full [7,18] (some 12)),(.full [7,18] (some 14)),(.full [7,18] (some 16)),(.full [7,18] (some 18)),(.full [8,0] none),(.full [8,0] (some 0)),(.full [8,0] (some 2)),(.full [8,0] (some 4)),(.full [8,0] (some 6)),(.full [8,0] (some 8)),(.full [8,0] (some 10)),(.full [8,0] (some 12)),(.full [8,0] (some 14)),(.full [8,0] (some 16)),(.full [8,0] (some 18)),(.full [8,1] none),(.full [8,1] (some 0)),(.full [8,1] (some 2)),(.full [8,1] (some 4)),(.full [8,1] (some 6)),(.full [8,1] (some 8)),(.full [8,1] (some 10)),(.full [8,1] (some 12)),(.full [8,1] (some 14)),(.full [8,1] (some 16)),(.full [8,1] (some 18)),(.full [8,2] none),(.full [8,2] (some 0)),(.full [8,2] (some 2)),(.full [8,2] (some 4)),(.full [8,2] (some 6)),(.full [8,2] (some 8))]

private theorem prefix_check_2_29 :
    inputChunk_2_29.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_30 : List CausalView := [(.full [8,2] (some 10)),(.full [8,2] (some 12)),(.full [8,2] (some 14)),(.full [8,2] (some 16)),(.full [8,2] (some 18)),(.full [8,3] none),(.full [8,3] (some 0)),(.full [8,3] (some 2)),(.full [8,3] (some 4)),(.full [8,3] (some 6)),(.full [8,3] (some 8)),(.full [8,3] (some 10)),(.full [8,3] (some 12)),(.full [8,3] (some 14)),(.full [8,3] (some 16)),(.full [8,3] (some 18)),(.full [8,4] none),(.full [8,4] (some 0)),(.full [8,4] (some 2)),(.full [8,4] (some 4)),(.full [8,4] (some 6)),(.full [8,4] (some 8)),(.full [8,4] (some 10)),(.full [8,4] (some 12)),(.full [8,4] (some 14)),(.full [8,4] (some 16)),(.full [8,4] (some 18)),(.full [8,5] none),(.full [8,5] (some 0)),(.full [8,5] (some 2)),(.full [8,5] (some 4)),(.full [8,5] (some 6)),(.full [8,5] (some 8)),(.full [8,5] (some 10)),(.full [8,5] (some 12)),(.full [8,5] (some 14)),(.full [8,5] (some 16)),(.full [8,5] (some 18)),(.full [8,6] none),(.full [8,6] (some 0)),(.full [8,6] (some 2)),(.full [8,6] (some 4)),(.full [8,6] (some 6)),(.full [8,6] (some 8)),(.full [8,6] (some 10)),(.full [8,6] (some 12)),(.full [8,6] (some 14)),(.full [8,6] (some 16)),(.full [8,6] (some 18)),(.full [8,7] none),(.full [8,7] (some 0)),(.full [8,7] (some 2)),(.full [8,7] (some 4)),(.full [8,7] (some 6)),(.full [8,7] (some 8)),(.full [8,7] (some 10)),(.full [8,7] (some 12)),(.full [8,7] (some 14)),(.full [8,7] (some 16)),(.full [8,7] (some 18)),(.full [8,8] none),(.full [8,8] (some 0)),(.full [8,8] (some 2)),(.full [8,8] (some 4))]

private theorem prefix_check_2_30 :
    inputChunk_2_30.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_31 : List CausalView := [(.full [8,8] (some 6)),(.full [8,8] (some 8)),(.full [8,8] (some 10)),(.full [8,8] (some 12)),(.full [8,8] (some 14)),(.full [8,8] (some 16)),(.full [8,8] (some 18)),(.full [8,9] none),(.full [8,9] (some 0)),(.full [8,9] (some 2)),(.full [8,9] (some 4)),(.full [8,9] (some 6)),(.full [8,9] (some 8)),(.full [8,9] (some 10)),(.full [8,9] (some 12)),(.full [8,9] (some 14)),(.full [8,9] (some 16)),(.full [8,9] (some 18)),(.full [8,10] none),(.full [8,10] (some 0)),(.full [8,10] (some 2)),(.full [8,10] (some 4)),(.full [8,10] (some 6)),(.full [8,10] (some 8)),(.full [8,10] (some 10)),(.full [8,10] (some 12)),(.full [8,10] (some 14)),(.full [8,10] (some 16)),(.full [8,10] (some 18)),(.full [8,11] none),(.full [8,11] (some 0)),(.full [8,11] (some 2)),(.full [8,11] (some 4)),(.full [8,11] (some 6)),(.full [8,11] (some 8)),(.full [8,11] (some 10)),(.full [8,11] (some 12)),(.full [8,11] (some 14)),(.full [8,11] (some 16)),(.full [8,11] (some 18)),(.full [8,12] none),(.full [8,12] (some 0)),(.full [8,12] (some 2)),(.full [8,12] (some 4)),(.full [8,12] (some 6)),(.full [8,12] (some 8)),(.full [8,12] (some 10)),(.full [8,12] (some 12)),(.full [8,12] (some 14)),(.full [8,12] (some 16)),(.full [8,12] (some 18)),(.full [8,13] none),(.full [8,13] (some 0)),(.full [8,13] (some 2)),(.full [8,13] (some 4)),(.full [8,13] (some 6)),(.full [8,13] (some 8)),(.full [8,13] (some 10)),(.full [8,13] (some 12)),(.full [8,13] (some 14)),(.full [8,13] (some 16)),(.full [8,13] (some 18)),(.full [8,14] none),(.full [8,14] (some 0))]

private theorem prefix_check_2_31 :
    inputChunk_2_31.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_32 : List CausalView := [(.full [8,14] (some 2)),(.full [8,14] (some 4)),(.full [8,14] (some 6)),(.full [8,14] (some 8)),(.full [8,14] (some 10)),(.full [8,14] (some 12)),(.full [8,14] (some 14)),(.full [8,14] (some 16)),(.full [8,14] (some 18)),(.full [8,15] none),(.full [8,15] (some 0)),(.full [8,15] (some 2)),(.full [8,15] (some 4)),(.full [8,15] (some 6)),(.full [8,15] (some 8)),(.full [8,15] (some 10)),(.full [8,15] (some 12)),(.full [8,15] (some 14)),(.full [8,15] (some 16)),(.full [8,15] (some 18)),(.full [8,16] none),(.full [8,16] (some 0)),(.full [8,16] (some 2)),(.full [8,16] (some 4)),(.full [8,16] (some 6)),(.full [8,16] (some 8)),(.full [8,16] (some 10)),(.full [8,16] (some 12)),(.full [8,16] (some 14)),(.full [8,16] (some 16)),(.full [8,16] (some 18)),(.full [8,17] none),(.full [8,17] (some 0)),(.full [8,17] (some 2)),(.full [8,17] (some 4)),(.full [8,17] (some 6)),(.full [8,17] (some 8)),(.full [8,17] (some 10)),(.full [8,17] (some 12)),(.full [8,17] (some 14)),(.full [8,17] (some 16)),(.full [8,17] (some 18)),(.full [8,18] none),(.full [8,18] (some 0)),(.full [8,18] (some 2)),(.full [8,18] (some 4)),(.full [8,18] (some 6)),(.full [8,18] (some 8)),(.full [8,18] (some 10)),(.full [8,18] (some 12)),(.full [8,18] (some 14)),(.full [8,18] (some 16)),(.full [8,18] (some 18)),(.full [9,0] none),(.full [9,0] (some 0)),(.full [9,0] (some 2)),(.full [9,0] (some 4)),(.full [9,0] (some 6)),(.full [9,0] (some 8)),(.full [9,0] (some 10)),(.full [9,0] (some 12)),(.full [9,0] (some 14)),(.full [9,0] (some 16)),(.full [9,0] (some 18))]

private theorem prefix_check_2_32 :
    inputChunk_2_32.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_33 : List CausalView := [(.full [9,1] none),(.full [9,1] (some 0)),(.full [9,1] (some 2)),(.full [9,1] (some 4)),(.full [9,1] (some 6)),(.full [9,1] (some 8)),(.full [9,1] (some 10)),(.full [9,1] (some 12)),(.full [9,1] (some 14)),(.full [9,1] (some 16)),(.full [9,1] (some 18)),(.full [9,2] none),(.full [9,2] (some 0)),(.full [9,2] (some 2)),(.full [9,2] (some 4)),(.full [9,2] (some 6)),(.full [9,2] (some 8)),(.full [9,2] (some 10)),(.full [9,2] (some 12)),(.full [9,2] (some 14)),(.full [9,2] (some 16)),(.full [9,2] (some 18)),(.full [9,3] none),(.full [9,3] (some 0)),(.full [9,3] (some 2)),(.full [9,3] (some 4)),(.full [9,3] (some 6)),(.full [9,3] (some 8)),(.full [9,3] (some 10)),(.full [9,3] (some 12)),(.full [9,3] (some 14)),(.full [9,3] (some 16)),(.full [9,3] (some 18)),(.full [9,4] none),(.full [9,4] (some 0)),(.full [9,4] (some 2)),(.full [9,4] (some 4)),(.full [9,4] (some 6)),(.full [9,4] (some 8)),(.full [9,4] (some 10)),(.full [9,4] (some 12)),(.full [9,4] (some 14)),(.full [9,4] (some 16)),(.full [9,4] (some 18)),(.full [9,5] none),(.full [9,5] (some 0)),(.full [9,5] (some 2)),(.full [9,5] (some 4)),(.full [9,5] (some 6)),(.full [9,5] (some 8)),(.full [9,5] (some 10)),(.full [9,5] (some 12)),(.full [9,5] (some 14)),(.full [9,5] (some 16)),(.full [9,5] (some 18)),(.full [9,6] none),(.full [9,6] (some 0)),(.full [9,6] (some 2)),(.full [9,6] (some 4)),(.full [9,6] (some 6)),(.full [9,6] (some 8)),(.full [9,6] (some 10)),(.full [9,6] (some 12)),(.full [9,6] (some 14))]

private theorem prefix_check_2_33 :
    inputChunk_2_33.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_34 : List CausalView := [(.full [9,6] (some 16)),(.full [9,6] (some 18)),(.full [9,7] none),(.full [9,7] (some 0)),(.full [9,7] (some 2)),(.full [9,7] (some 4)),(.full [9,7] (some 6)),(.full [9,7] (some 8)),(.full [9,7] (some 10)),(.full [9,7] (some 12)),(.full [9,7] (some 14)),(.full [9,7] (some 16)),(.full [9,7] (some 18)),(.full [9,8] none),(.full [9,8] (some 0)),(.full [9,8] (some 2)),(.full [9,8] (some 4)),(.full [9,8] (some 6)),(.full [9,8] (some 8)),(.full [9,8] (some 10)),(.full [9,8] (some 12)),(.full [9,8] (some 14)),(.full [9,8] (some 16)),(.full [9,8] (some 18)),(.full [9,9] none),(.full [9,9] (some 0)),(.full [9,9] (some 2)),(.full [9,9] (some 4)),(.full [9,9] (some 6)),(.full [9,9] (some 8)),(.full [9,9] (some 10)),(.full [9,9] (some 12)),(.full [9,9] (some 14)),(.full [9,9] (some 16)),(.full [9,9] (some 18)),(.full [9,10] none),(.full [9,10] (some 0)),(.full [9,10] (some 2)),(.full [9,10] (some 4)),(.full [9,10] (some 6)),(.full [9,10] (some 8)),(.full [9,10] (some 10)),(.full [9,10] (some 12)),(.full [9,10] (some 14)),(.full [9,10] (some 16)),(.full [9,10] (some 18)),(.full [9,11] none),(.full [9,11] (some 0)),(.full [9,11] (some 2)),(.full [9,11] (some 4)),(.full [9,11] (some 6)),(.full [9,11] (some 8)),(.full [9,11] (some 10)),(.full [9,11] (some 12)),(.full [9,11] (some 14)),(.full [9,11] (some 16)),(.full [9,11] (some 18)),(.full [9,12] none),(.full [9,12] (some 0)),(.full [9,12] (some 2)),(.full [9,12] (some 4)),(.full [9,12] (some 6)),(.full [9,12] (some 8)),(.full [9,12] (some 10))]

private theorem prefix_check_2_34 :
    inputChunk_2_34.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_35 : List CausalView := [(.full [9,12] (some 12)),(.full [9,12] (some 14)),(.full [9,12] (some 16)),(.full [9,12] (some 18)),(.full [9,13] none),(.full [9,13] (some 0)),(.full [9,13] (some 2)),(.full [9,13] (some 4)),(.full [9,13] (some 6)),(.full [9,13] (some 8)),(.full [9,13] (some 10)),(.full [9,13] (some 12)),(.full [9,13] (some 14)),(.full [9,13] (some 16)),(.full [9,13] (some 18)),(.full [9,14] none),(.full [9,14] (some 0)),(.full [9,14] (some 2)),(.full [9,14] (some 4)),(.full [9,14] (some 6)),(.full [9,14] (some 8)),(.full [9,14] (some 10)),(.full [9,14] (some 12)),(.full [9,14] (some 14)),(.full [9,14] (some 16)),(.full [9,14] (some 18)),(.full [9,15] none),(.full [9,15] (some 0)),(.full [9,15] (some 2)),(.full [9,15] (some 4)),(.full [9,15] (some 6)),(.full [9,15] (some 8)),(.full [9,15] (some 10)),(.full [9,15] (some 12)),(.full [9,15] (some 14)),(.full [9,15] (some 16)),(.full [9,15] (some 18)),(.full [9,16] none),(.full [9,16] (some 0)),(.full [9,16] (some 2)),(.full [9,16] (some 4)),(.full [9,16] (some 6)),(.full [9,16] (some 8)),(.full [9,16] (some 10)),(.full [9,16] (some 12)),(.full [9,16] (some 14)),(.full [9,16] (some 16)),(.full [9,16] (some 18)),(.full [9,17] none),(.full [9,17] (some 0)),(.full [9,17] (some 2)),(.full [9,17] (some 4)),(.full [9,17] (some 6)),(.full [9,17] (some 8)),(.full [9,17] (some 10)),(.full [9,17] (some 12)),(.full [9,17] (some 14)),(.full [9,17] (some 16)),(.full [9,17] (some 18)),(.full [9,18] none),(.full [9,18] (some 0)),(.full [9,18] (some 2)),(.full [9,18] (some 4)),(.full [9,18] (some 6))]

private theorem prefix_check_2_35 :
    inputChunk_2_35.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_36 : List CausalView := [(.full [9,18] (some 8)),(.full [9,18] (some 10)),(.full [9,18] (some 12)),(.full [9,18] (some 14)),(.full [9,18] (some 16)),(.full [9,18] (some 18)),(.full [10,0] none),(.full [10,0] (some 0)),(.full [10,0] (some 2)),(.full [10,0] (some 4)),(.full [10,0] (some 6)),(.full [10,0] (some 8)),(.full [10,0] (some 10)),(.full [10,0] (some 12)),(.full [10,0] (some 14)),(.full [10,0] (some 16)),(.full [10,0] (some 18)),(.full [10,1] none),(.full [10,1] (some 0)),(.full [10,1] (some 2)),(.full [10,1] (some 4)),(.full [10,1] (some 6)),(.full [10,1] (some 8)),(.full [10,1] (some 10)),(.full [10,1] (some 12)),(.full [10,1] (some 14)),(.full [10,1] (some 16)),(.full [10,1] (some 18)),(.full [10,2] none),(.full [10,2] (some 0)),(.full [10,2] (some 2)),(.full [10,2] (some 4)),(.full [10,2] (some 6)),(.full [10,2] (some 8)),(.full [10,2] (some 10)),(.full [10,2] (some 12)),(.full [10,2] (some 14)),(.full [10,2] (some 16)),(.full [10,2] (some 18)),(.full [10,3] none),(.full [10,3] (some 0)),(.full [10,3] (some 2)),(.full [10,3] (some 4)),(.full [10,3] (some 6)),(.full [10,3] (some 8)),(.full [10,3] (some 10)),(.full [10,3] (some 12)),(.full [10,3] (some 14)),(.full [10,3] (some 16)),(.full [10,3] (some 18)),(.full [10,4] none),(.full [10,4] (some 0)),(.full [10,4] (some 2)),(.full [10,4] (some 4)),(.full [10,4] (some 6)),(.full [10,4] (some 8)),(.full [10,4] (some 10)),(.full [10,4] (some 12)),(.full [10,4] (some 14)),(.full [10,4] (some 16)),(.full [10,4] (some 18)),(.full [10,5] none),(.full [10,5] (some 0)),(.full [10,5] (some 2))]

private theorem prefix_check_2_36 :
    inputChunk_2_36.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_37 : List CausalView := [(.full [10,5] (some 4)),(.full [10,5] (some 6)),(.full [10,5] (some 8)),(.full [10,5] (some 10)),(.full [10,5] (some 12)),(.full [10,5] (some 14)),(.full [10,5] (some 16)),(.full [10,5] (some 18)),(.full [10,6] none),(.full [10,6] (some 0)),(.full [10,6] (some 2)),(.full [10,6] (some 4)),(.full [10,6] (some 6)),(.full [10,6] (some 8)),(.full [10,6] (some 10)),(.full [10,6] (some 12)),(.full [10,6] (some 14)),(.full [10,6] (some 16)),(.full [10,6] (some 18)),(.full [10,7] none),(.full [10,7] (some 0)),(.full [10,7] (some 2)),(.full [10,7] (some 4)),(.full [10,7] (some 6)),(.full [10,7] (some 8)),(.full [10,7] (some 10)),(.full [10,7] (some 12)),(.full [10,7] (some 14)),(.full [10,7] (some 16)),(.full [10,7] (some 18)),(.full [10,8] none),(.full [10,8] (some 0)),(.full [10,8] (some 2)),(.full [10,8] (some 4)),(.full [10,8] (some 6)),(.full [10,8] (some 8)),(.full [10,8] (some 10)),(.full [10,8] (some 12)),(.full [10,8] (some 14)),(.full [10,8] (some 16)),(.full [10,8] (some 18)),(.full [10,9] none),(.full [10,9] (some 0)),(.full [10,9] (some 2)),(.full [10,9] (some 4)),(.full [10,9] (some 6)),(.full [10,9] (some 8)),(.full [10,9] (some 10)),(.full [10,9] (some 12)),(.full [10,9] (some 14)),(.full [10,9] (some 16)),(.full [10,9] (some 18)),(.full [10,10] none),(.full [10,10] (some 0)),(.full [10,10] (some 2)),(.full [10,10] (some 4)),(.full [10,10] (some 6)),(.full [10,10] (some 8)),(.full [10,10] (some 10)),(.full [10,10] (some 12)),(.full [10,10] (some 14)),(.full [10,10] (some 16)),(.full [10,10] (some 18)),(.full [10,11] none)]

private theorem prefix_check_2_37 :
    inputChunk_2_37.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_38 : List CausalView := [(.full [10,11] (some 0)),(.full [10,11] (some 2)),(.full [10,11] (some 4)),(.full [10,11] (some 6)),(.full [10,11] (some 8)),(.full [10,11] (some 10)),(.full [10,11] (some 12)),(.full [10,11] (some 14)),(.full [10,11] (some 16)),(.full [10,11] (some 18)),(.full [10,12] none),(.full [10,12] (some 0)),(.full [10,12] (some 2)),(.full [10,12] (some 4)),(.full [10,12] (some 6)),(.full [10,12] (some 8)),(.full [10,12] (some 10)),(.full [10,12] (some 12)),(.full [10,12] (some 14)),(.full [10,12] (some 16)),(.full [10,12] (some 18)),(.full [10,13] none),(.full [10,13] (some 0)),(.full [10,13] (some 2)),(.full [10,13] (some 4)),(.full [10,13] (some 6)),(.full [10,13] (some 8)),(.full [10,13] (some 10)),(.full [10,13] (some 12)),(.full [10,13] (some 14)),(.full [10,13] (some 16)),(.full [10,13] (some 18)),(.full [10,14] none),(.full [10,14] (some 0)),(.full [10,14] (some 2)),(.full [10,14] (some 4)),(.full [10,14] (some 6)),(.full [10,14] (some 8)),(.full [10,14] (some 10)),(.full [10,14] (some 12)),(.full [10,14] (some 14)),(.full [10,14] (some 16)),(.full [10,14] (some 18)),(.full [10,15] none),(.full [10,15] (some 0)),(.full [10,15] (some 2)),(.full [10,15] (some 4)),(.full [10,15] (some 6)),(.full [10,15] (some 8)),(.full [10,15] (some 10)),(.full [10,15] (some 12)),(.full [10,15] (some 14)),(.full [10,15] (some 16)),(.full [10,15] (some 18)),(.full [10,16] none),(.full [10,16] (some 0)),(.full [10,16] (some 2)),(.full [10,16] (some 4)),(.full [10,16] (some 6)),(.full [10,16] (some 8)),(.full [10,16] (some 10)),(.full [10,16] (some 12)),(.full [10,16] (some 14)),(.full [10,16] (some 16))]

private theorem prefix_check_2_38 :
    inputChunk_2_38.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_39 : List CausalView := [(.full [10,16] (some 18)),(.full [10,17] none),(.full [10,17] (some 0)),(.full [10,17] (some 2)),(.full [10,17] (some 4)),(.full [10,17] (some 6)),(.full [10,17] (some 8)),(.full [10,17] (some 10)),(.full [10,17] (some 12)),(.full [10,17] (some 14)),(.full [10,17] (some 16)),(.full [10,17] (some 18)),(.full [10,18] none),(.full [10,18] (some 0)),(.full [10,18] (some 2)),(.full [10,18] (some 4)),(.full [10,18] (some 6)),(.full [10,18] (some 8)),(.full [10,18] (some 10)),(.full [10,18] (some 12)),(.full [10,18] (some 14)),(.full [10,18] (some 16)),(.full [10,18] (some 18)),(.full [11,0] none),(.full [11,0] (some 0)),(.full [11,0] (some 2)),(.full [11,0] (some 4)),(.full [11,0] (some 6)),(.full [11,0] (some 8)),(.full [11,0] (some 10)),(.full [11,0] (some 12)),(.full [11,0] (some 14)),(.full [11,0] (some 16)),(.full [11,0] (some 18)),(.full [11,1] none),(.full [11,1] (some 0)),(.full [11,1] (some 2)),(.full [11,1] (some 4)),(.full [11,1] (some 6)),(.full [11,1] (some 8)),(.full [11,1] (some 10)),(.full [11,1] (some 12)),(.full [11,1] (some 14)),(.full [11,1] (some 16)),(.full [11,1] (some 18)),(.full [11,2] none),(.full [11,2] (some 0)),(.full [11,2] (some 2)),(.full [11,2] (some 4)),(.full [11,2] (some 6)),(.full [11,2] (some 8)),(.full [11,2] (some 10)),(.full [11,2] (some 12)),(.full [11,2] (some 14)),(.full [11,2] (some 16)),(.full [11,2] (some 18)),(.full [11,3] none),(.full [11,3] (some 0)),(.full [11,3] (some 2)),(.full [11,3] (some 4)),(.full [11,3] (some 6)),(.full [11,3] (some 8)),(.full [11,3] (some 10)),(.full [11,3] (some 12))]

private theorem prefix_check_2_39 :
    inputChunk_2_39.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_40 : List CausalView := [(.full [11,3] (some 14)),(.full [11,3] (some 16)),(.full [11,3] (some 18)),(.full [11,4] none),(.full [11,4] (some 0)),(.full [11,4] (some 2)),(.full [11,4] (some 4)),(.full [11,4] (some 6)),(.full [11,4] (some 8)),(.full [11,4] (some 10)),(.full [11,4] (some 12)),(.full [11,4] (some 14)),(.full [11,4] (some 16)),(.full [11,4] (some 18)),(.full [11,5] none),(.full [11,5] (some 0)),(.full [11,5] (some 2)),(.full [11,5] (some 4)),(.full [11,5] (some 6)),(.full [11,5] (some 8)),(.full [11,5] (some 10)),(.full [11,5] (some 12)),(.full [11,5] (some 14)),(.full [11,5] (some 16)),(.full [11,5] (some 18)),(.full [11,6] none),(.full [11,6] (some 0)),(.full [11,6] (some 2)),(.full [11,6] (some 4)),(.full [11,6] (some 6)),(.full [11,6] (some 8)),(.full [11,6] (some 10)),(.full [11,6] (some 12)),(.full [11,6] (some 14)),(.full [11,6] (some 16)),(.full [11,6] (some 18)),(.full [11,7] none),(.full [11,7] (some 0)),(.full [11,7] (some 2)),(.full [11,7] (some 4)),(.full [11,7] (some 6)),(.full [11,7] (some 8)),(.full [11,7] (some 10)),(.full [11,7] (some 12)),(.full [11,7] (some 14)),(.full [11,7] (some 16)),(.full [11,7] (some 18)),(.full [11,8] none),(.full [11,8] (some 0)),(.full [11,8] (some 2)),(.full [11,8] (some 4)),(.full [11,8] (some 6)),(.full [11,8] (some 8)),(.full [11,8] (some 10)),(.full [11,8] (some 12)),(.full [11,8] (some 14)),(.full [11,8] (some 16)),(.full [11,8] (some 18)),(.full [11,9] none),(.full [11,9] (some 0)),(.full [11,9] (some 2)),(.full [11,9] (some 4)),(.full [11,9] (some 6)),(.full [11,9] (some 8))]

private theorem prefix_check_2_40 :
    inputChunk_2_40.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_41 : List CausalView := [(.full [11,9] (some 10)),(.full [11,9] (some 12)),(.full [11,9] (some 14)),(.full [11,9] (some 16)),(.full [11,9] (some 18)),(.full [11,10] none),(.full [11,10] (some 0)),(.full [11,10] (some 2)),(.full [11,10] (some 4)),(.full [11,10] (some 6)),(.full [11,10] (some 8)),(.full [11,10] (some 10)),(.full [11,10] (some 12)),(.full [11,10] (some 14)),(.full [11,10] (some 16)),(.full [11,10] (some 18)),(.full [11,11] none),(.full [11,11] (some 0)),(.full [11,11] (some 2)),(.full [11,11] (some 4)),(.full [11,11] (some 6)),(.full [11,11] (some 8)),(.full [11,11] (some 10)),(.full [11,11] (some 12)),(.full [11,11] (some 14)),(.full [11,11] (some 16)),(.full [11,11] (some 18)),(.full [11,12] none),(.full [11,12] (some 0)),(.full [11,12] (some 2)),(.full [11,12] (some 4)),(.full [11,12] (some 6)),(.full [11,12] (some 8)),(.full [11,12] (some 10)),(.full [11,12] (some 12)),(.full [11,12] (some 14)),(.full [11,12] (some 16)),(.full [11,12] (some 18)),(.full [11,13] none),(.full [11,13] (some 0)),(.full [11,13] (some 2)),(.full [11,13] (some 4)),(.full [11,13] (some 6)),(.full [11,13] (some 8)),(.full [11,13] (some 10)),(.full [11,13] (some 12)),(.full [11,13] (some 14)),(.full [11,13] (some 16)),(.full [11,13] (some 18)),(.full [11,14] none),(.full [11,14] (some 0)),(.full [11,14] (some 2)),(.full [11,14] (some 4)),(.full [11,14] (some 6)),(.full [11,14] (some 8)),(.full [11,14] (some 10)),(.full [11,14] (some 12)),(.full [11,14] (some 14)),(.full [11,14] (some 16)),(.full [11,14] (some 18)),(.full [11,15] none),(.full [11,15] (some 0)),(.full [11,15] (some 2)),(.full [11,15] (some 4))]

private theorem prefix_check_2_41 :
    inputChunk_2_41.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_42 : List CausalView := [(.full [11,15] (some 6)),(.full [11,15] (some 8)),(.full [11,15] (some 10)),(.full [11,15] (some 12)),(.full [11,15] (some 14)),(.full [11,15] (some 16)),(.full [11,15] (some 18)),(.full [11,16] none),(.full [11,16] (some 0)),(.full [11,16] (some 2)),(.full [11,16] (some 4)),(.full [11,16] (some 6)),(.full [11,16] (some 8)),(.full [11,16] (some 10)),(.full [11,16] (some 12)),(.full [11,16] (some 14)),(.full [11,16] (some 16)),(.full [11,16] (some 18)),(.full [11,17] none),(.full [11,17] (some 0)),(.full [11,17] (some 2)),(.full [11,17] (some 4)),(.full [11,17] (some 6)),(.full [11,17] (some 8)),(.full [11,17] (some 10)),(.full [11,17] (some 12)),(.full [11,17] (some 14)),(.full [11,17] (some 16)),(.full [11,17] (some 18)),(.full [11,18] none),(.full [11,18] (some 0)),(.full [11,18] (some 2)),(.full [11,18] (some 4)),(.full [11,18] (some 6)),(.full [11,18] (some 8)),(.full [11,18] (some 10)),(.full [11,18] (some 12)),(.full [11,18] (some 14)),(.full [11,18] (some 16)),(.full [11,18] (some 18)),(.full [12,0] none),(.full [12,0] (some 0)),(.full [12,0] (some 2)),(.full [12,0] (some 4)),(.full [12,0] (some 6)),(.full [12,0] (some 8)),(.full [12,0] (some 10)),(.full [12,0] (some 12)),(.full [12,0] (some 14)),(.full [12,0] (some 16)),(.full [12,0] (some 18)),(.full [12,1] none),(.full [12,1] (some 0)),(.full [12,1] (some 2)),(.full [12,1] (some 4)),(.full [12,1] (some 6)),(.full [12,1] (some 8)),(.full [12,1] (some 10)),(.full [12,1] (some 12)),(.full [12,1] (some 14)),(.full [12,1] (some 16)),(.full [12,1] (some 18)),(.full [12,2] none),(.full [12,2] (some 0))]

private theorem prefix_check_2_42 :
    inputChunk_2_42.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_43 : List CausalView := [(.full [12,2] (some 2)),(.full [12,2] (some 4)),(.full [12,2] (some 6)),(.full [12,2] (some 8)),(.full [12,2] (some 10)),(.full [12,2] (some 12)),(.full [12,2] (some 14)),(.full [12,2] (some 16)),(.full [12,2] (some 18)),(.full [12,3] none),(.full [12,3] (some 0)),(.full [12,3] (some 2)),(.full [12,3] (some 4)),(.full [12,3] (some 6)),(.full [12,3] (some 8)),(.full [12,3] (some 10)),(.full [12,3] (some 12)),(.full [12,3] (some 14)),(.full [12,3] (some 16)),(.full [12,3] (some 18)),(.full [12,4] none),(.full [12,4] (some 0)),(.full [12,4] (some 2)),(.full [12,4] (some 4)),(.full [12,4] (some 6)),(.full [12,4] (some 8)),(.full [12,4] (some 10)),(.full [12,4] (some 12)),(.full [12,4] (some 14)),(.full [12,4] (some 16)),(.full [12,4] (some 18)),(.full [12,5] none),(.full [12,5] (some 0)),(.full [12,5] (some 2)),(.full [12,5] (some 4)),(.full [12,5] (some 6)),(.full [12,5] (some 8)),(.full [12,5] (some 10)),(.full [12,5] (some 12)),(.full [12,5] (some 14)),(.full [12,5] (some 16)),(.full [12,5] (some 18)),(.full [12,6] none),(.full [12,6] (some 0)),(.full [12,6] (some 2)),(.full [12,6] (some 4)),(.full [12,6] (some 6)),(.full [12,6] (some 8)),(.full [12,6] (some 10)),(.full [12,6] (some 12)),(.full [12,6] (some 14)),(.full [12,6] (some 16)),(.full [12,6] (some 18)),(.full [12,7] none),(.full [12,7] (some 0)),(.full [12,7] (some 2)),(.full [12,7] (some 4)),(.full [12,7] (some 6)),(.full [12,7] (some 8)),(.full [12,7] (some 10)),(.full [12,7] (some 12)),(.full [12,7] (some 14)),(.full [12,7] (some 16)),(.full [12,7] (some 18))]

private theorem prefix_check_2_43 :
    inputChunk_2_43.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_44 : List CausalView := [(.full [12,8] none),(.full [12,8] (some 0)),(.full [12,8] (some 2)),(.full [12,8] (some 4)),(.full [12,8] (some 6)),(.full [12,8] (some 8)),(.full [12,8] (some 10)),(.full [12,8] (some 12)),(.full [12,8] (some 14)),(.full [12,8] (some 16)),(.full [12,8] (some 18)),(.full [12,9] none),(.full [12,9] (some 0)),(.full [12,9] (some 2)),(.full [12,9] (some 4)),(.full [12,9] (some 6)),(.full [12,9] (some 8)),(.full [12,9] (some 10)),(.full [12,9] (some 12)),(.full [12,9] (some 14)),(.full [12,9] (some 16)),(.full [12,9] (some 18)),(.full [12,10] none),(.full [12,10] (some 0)),(.full [12,10] (some 2)),(.full [12,10] (some 4)),(.full [12,10] (some 6)),(.full [12,10] (some 8)),(.full [12,10] (some 10)),(.full [12,10] (some 12)),(.full [12,10] (some 14)),(.full [12,10] (some 16)),(.full [12,10] (some 18)),(.full [12,11] none),(.full [12,11] (some 0)),(.full [12,11] (some 2)),(.full [12,11] (some 4)),(.full [12,11] (some 6)),(.full [12,11] (some 8)),(.full [12,11] (some 10)),(.full [12,11] (some 12)),(.full [12,11] (some 14)),(.full [12,11] (some 16)),(.full [12,11] (some 18)),(.full [12,12] none),(.full [12,12] (some 0)),(.full [12,12] (some 2)),(.full [12,12] (some 4)),(.full [12,12] (some 6)),(.full [12,12] (some 8)),(.full [12,12] (some 10)),(.full [12,12] (some 12)),(.full [12,12] (some 14)),(.full [12,12] (some 16)),(.full [12,12] (some 18)),(.full [12,13] none),(.full [12,13] (some 0)),(.full [12,13] (some 2)),(.full [12,13] (some 4)),(.full [12,13] (some 6)),(.full [12,13] (some 8)),(.full [12,13] (some 10)),(.full [12,13] (some 12)),(.full [12,13] (some 14))]

private theorem prefix_check_2_44 :
    inputChunk_2_44.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_45 : List CausalView := [(.full [12,13] (some 16)),(.full [12,13] (some 18)),(.full [12,14] none),(.full [12,14] (some 0)),(.full [12,14] (some 2)),(.full [12,14] (some 4)),(.full [12,14] (some 6)),(.full [12,14] (some 8)),(.full [12,14] (some 10)),(.full [12,14] (some 12)),(.full [12,14] (some 14)),(.full [12,14] (some 16)),(.full [12,14] (some 18)),(.full [12,15] none),(.full [12,15] (some 0)),(.full [12,15] (some 2)),(.full [12,15] (some 4)),(.full [12,15] (some 6)),(.full [12,15] (some 8)),(.full [12,15] (some 10)),(.full [12,15] (some 12)),(.full [12,15] (some 14)),(.full [12,15] (some 16)),(.full [12,15] (some 18)),(.full [12,16] none),(.full [12,16] (some 0)),(.full [12,16] (some 2)),(.full [12,16] (some 4)),(.full [12,16] (some 6)),(.full [12,16] (some 8)),(.full [12,16] (some 10)),(.full [12,16] (some 12)),(.full [12,16] (some 14)),(.full [12,16] (some 16)),(.full [12,16] (some 18)),(.full [12,17] none),(.full [12,17] (some 0)),(.full [12,17] (some 2)),(.full [12,17] (some 4)),(.full [12,17] (some 6)),(.full [12,17] (some 8)),(.full [12,17] (some 10)),(.full [12,17] (some 12)),(.full [12,17] (some 14)),(.full [12,17] (some 16)),(.full [12,17] (some 18)),(.full [12,18] none),(.full [12,18] (some 0)),(.full [12,18] (some 2)),(.full [12,18] (some 4)),(.full [12,18] (some 6)),(.full [12,18] (some 8)),(.full [12,18] (some 10)),(.full [12,18] (some 12)),(.full [12,18] (some 14)),(.full [12,18] (some 16)),(.full [12,18] (some 18)),(.full [13,0] none),(.full [13,0] (some 0)),(.full [13,0] (some 2)),(.full [13,0] (some 4)),(.full [13,0] (some 6)),(.full [13,0] (some 8)),(.full [13,0] (some 10))]

private theorem prefix_check_2_45 :
    inputChunk_2_45.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_46 : List CausalView := [(.full [13,0] (some 12)),(.full [13,0] (some 14)),(.full [13,0] (some 16)),(.full [13,0] (some 18)),(.full [13,1] none),(.full [13,1] (some 0)),(.full [13,1] (some 2)),(.full [13,1] (some 4)),(.full [13,1] (some 6)),(.full [13,1] (some 8)),(.full [13,1] (some 10)),(.full [13,1] (some 12)),(.full [13,1] (some 14)),(.full [13,1] (some 16)),(.full [13,1] (some 18)),(.full [13,2] none),(.full [13,2] (some 0)),(.full [13,2] (some 2)),(.full [13,2] (some 4)),(.full [13,2] (some 6)),(.full [13,2] (some 8)),(.full [13,2] (some 10)),(.full [13,2] (some 12)),(.full [13,2] (some 14)),(.full [13,2] (some 16)),(.full [13,2] (some 18)),(.full [13,3] none),(.full [13,3] (some 0)),(.full [13,3] (some 2)),(.full [13,3] (some 4)),(.full [13,3] (some 6)),(.full [13,3] (some 8)),(.full [13,3] (some 10)),(.full [13,3] (some 12)),(.full [13,3] (some 14)),(.full [13,3] (some 16)),(.full [13,3] (some 18)),(.full [13,4] none),(.full [13,4] (some 0)),(.full [13,4] (some 2)),(.full [13,4] (some 4)),(.full [13,4] (some 6)),(.full [13,4] (some 8)),(.full [13,4] (some 10)),(.full [13,4] (some 12)),(.full [13,4] (some 14)),(.full [13,4] (some 16)),(.full [13,4] (some 18)),(.full [13,5] none),(.full [13,5] (some 0)),(.full [13,5] (some 2)),(.full [13,5] (some 4)),(.full [13,5] (some 6)),(.full [13,5] (some 8)),(.full [13,5] (some 10)),(.full [13,5] (some 12)),(.full [13,5] (some 14)),(.full [13,5] (some 16)),(.full [13,5] (some 18)),(.full [13,6] none),(.full [13,6] (some 0)),(.full [13,6] (some 2)),(.full [13,6] (some 4)),(.full [13,6] (some 6))]

private theorem prefix_check_2_46 :
    inputChunk_2_46.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_47 : List CausalView := [(.full [13,6] (some 8)),(.full [13,6] (some 10)),(.full [13,6] (some 12)),(.full [13,6] (some 14)),(.full [13,6] (some 16)),(.full [13,6] (some 18)),(.full [13,7] none),(.full [13,7] (some 0)),(.full [13,7] (some 2)),(.full [13,7] (some 4)),(.full [13,7] (some 6)),(.full [13,7] (some 8)),(.full [13,7] (some 10)),(.full [13,7] (some 12)),(.full [13,7] (some 14)),(.full [13,7] (some 16)),(.full [13,7] (some 18)),(.full [13,8] none),(.full [13,8] (some 0)),(.full [13,8] (some 2)),(.full [13,8] (some 4)),(.full [13,8] (some 6)),(.full [13,8] (some 8)),(.full [13,8] (some 10)),(.full [13,8] (some 12)),(.full [13,8] (some 14)),(.full [13,8] (some 16)),(.full [13,8] (some 18)),(.full [13,9] none),(.full [13,9] (some 0)),(.full [13,9] (some 2)),(.full [13,9] (some 4)),(.full [13,9] (some 6)),(.full [13,9] (some 8)),(.full [13,9] (some 10)),(.full [13,9] (some 12)),(.full [13,9] (some 14)),(.full [13,9] (some 16)),(.full [13,9] (some 18)),(.full [13,10] none),(.full [13,10] (some 0)),(.full [13,10] (some 2)),(.full [13,10] (some 4)),(.full [13,10] (some 6)),(.full [13,10] (some 8)),(.full [13,10] (some 10)),(.full [13,10] (some 12)),(.full [13,10] (some 14)),(.full [13,10] (some 16)),(.full [13,10] (some 18)),(.full [13,11] none),(.full [13,11] (some 0)),(.full [13,11] (some 2)),(.full [13,11] (some 4)),(.full [13,11] (some 6)),(.full [13,11] (some 8)),(.full [13,11] (some 10)),(.full [13,11] (some 12)),(.full [13,11] (some 14)),(.full [13,11] (some 16)),(.full [13,11] (some 18)),(.full [13,12] none),(.full [13,12] (some 0)),(.full [13,12] (some 2))]

private theorem prefix_check_2_47 :
    inputChunk_2_47.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_48 : List CausalView := [(.full [13,12] (some 4)),(.full [13,12] (some 6)),(.full [13,12] (some 8)),(.full [13,12] (some 10)),(.full [13,12] (some 12)),(.full [13,12] (some 14)),(.full [13,12] (some 16)),(.full [13,12] (some 18)),(.full [13,13] none),(.full [13,13] (some 0)),(.full [13,13] (some 2)),(.full [13,13] (some 4)),(.full [13,13] (some 6)),(.full [13,13] (some 8)),(.full [13,13] (some 10)),(.full [13,13] (some 12)),(.full [13,13] (some 14)),(.full [13,13] (some 16)),(.full [13,13] (some 18)),(.full [13,14] none),(.full [13,14] (some 0)),(.full [13,14] (some 2)),(.full [13,14] (some 4)),(.full [13,14] (some 6)),(.full [13,14] (some 8)),(.full [13,14] (some 10)),(.full [13,14] (some 12)),(.full [13,14] (some 14)),(.full [13,14] (some 16)),(.full [13,14] (some 18)),(.full [13,15] none),(.full [13,15] (some 0)),(.full [13,15] (some 2)),(.full [13,15] (some 4)),(.full [13,15] (some 6)),(.full [13,15] (some 8)),(.full [13,15] (some 10)),(.full [13,15] (some 12)),(.full [13,15] (some 14)),(.full [13,15] (some 16)),(.full [13,15] (some 18)),(.full [13,16] none),(.full [13,16] (some 0)),(.full [13,16] (some 2)),(.full [13,16] (some 4)),(.full [13,16] (some 6)),(.full [13,16] (some 8)),(.full [13,16] (some 10)),(.full [13,16] (some 12)),(.full [13,16] (some 14)),(.full [13,16] (some 16)),(.full [13,16] (some 18)),(.full [13,17] none),(.full [13,17] (some 0)),(.full [13,17] (some 2)),(.full [13,17] (some 4)),(.full [13,17] (some 6)),(.full [13,17] (some 8)),(.full [13,17] (some 10)),(.full [13,17] (some 12)),(.full [13,17] (some 14)),(.full [13,17] (some 16)),(.full [13,17] (some 18)),(.full [13,18] none)]

private theorem prefix_check_2_48 :
    inputChunk_2_48.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_49 : List CausalView := [(.full [13,18] (some 0)),(.full [13,18] (some 2)),(.full [13,18] (some 4)),(.full [13,18] (some 6)),(.full [13,18] (some 8)),(.full [13,18] (some 10)),(.full [13,18] (some 12)),(.full [13,18] (some 14)),(.full [13,18] (some 16)),(.full [13,18] (some 18)),(.full [14,0] none),(.full [14,0] (some 0)),(.full [14,0] (some 2)),(.full [14,0] (some 4)),(.full [14,0] (some 6)),(.full [14,0] (some 8)),(.full [14,0] (some 10)),(.full [14,0] (some 12)),(.full [14,0] (some 14)),(.full [14,0] (some 16)),(.full [14,0] (some 18)),(.full [14,1] none),(.full [14,1] (some 0)),(.full [14,1] (some 2)),(.full [14,1] (some 4)),(.full [14,1] (some 6)),(.full [14,1] (some 8)),(.full [14,1] (some 10)),(.full [14,1] (some 12)),(.full [14,1] (some 14)),(.full [14,1] (some 16)),(.full [14,1] (some 18)),(.full [14,2] none),(.full [14,2] (some 0)),(.full [14,2] (some 2)),(.full [14,2] (some 4)),(.full [14,2] (some 6)),(.full [14,2] (some 8)),(.full [14,2] (some 10)),(.full [14,2] (some 12)),(.full [14,2] (some 14)),(.full [14,2] (some 16)),(.full [14,2] (some 18)),(.full [14,3] none),(.full [14,3] (some 0)),(.full [14,3] (some 2)),(.full [14,3] (some 4)),(.full [14,3] (some 6)),(.full [14,3] (some 8)),(.full [14,3] (some 10)),(.full [14,3] (some 12)),(.full [14,3] (some 14)),(.full [14,3] (some 16)),(.full [14,3] (some 18)),(.full [14,4] none),(.full [14,4] (some 0)),(.full [14,4] (some 2)),(.full [14,4] (some 4)),(.full [14,4] (some 6)),(.full [14,4] (some 8)),(.full [14,4] (some 10)),(.full [14,4] (some 12)),(.full [14,4] (some 14)),(.full [14,4] (some 16))]

private theorem prefix_check_2_49 :
    inputChunk_2_49.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_50 : List CausalView := [(.full [14,4] (some 18)),(.full [14,5] none),(.full [14,5] (some 0)),(.full [14,5] (some 2)),(.full [14,5] (some 4)),(.full [14,5] (some 6)),(.full [14,5] (some 8)),(.full [14,5] (some 10)),(.full [14,5] (some 12)),(.full [14,5] (some 14)),(.full [14,5] (some 16)),(.full [14,5] (some 18)),(.full [14,6] none),(.full [14,6] (some 0)),(.full [14,6] (some 2)),(.full [14,6] (some 4)),(.full [14,6] (some 6)),(.full [14,6] (some 8)),(.full [14,6] (some 10)),(.full [14,6] (some 12)),(.full [14,6] (some 14)),(.full [14,6] (some 16)),(.full [14,6] (some 18)),(.full [14,7] none),(.full [14,7] (some 0)),(.full [14,7] (some 2)),(.full [14,7] (some 4)),(.full [14,7] (some 6)),(.full [14,7] (some 8)),(.full [14,7] (some 10)),(.full [14,7] (some 12)),(.full [14,7] (some 14)),(.full [14,7] (some 16)),(.full [14,7] (some 18)),(.full [14,8] none),(.full [14,8] (some 0)),(.full [14,8] (some 2)),(.full [14,8] (some 4)),(.full [14,8] (some 6)),(.full [14,8] (some 8)),(.full [14,8] (some 10)),(.full [14,8] (some 12)),(.full [14,8] (some 14)),(.full [14,8] (some 16)),(.full [14,8] (some 18)),(.full [14,9] none),(.full [14,9] (some 0)),(.full [14,9] (some 2)),(.full [14,9] (some 4)),(.full [14,9] (some 6)),(.full [14,9] (some 8)),(.full [14,9] (some 10)),(.full [14,9] (some 12)),(.full [14,9] (some 14)),(.full [14,9] (some 16)),(.full [14,9] (some 18)),(.full [14,10] none),(.full [14,10] (some 0)),(.full [14,10] (some 2)),(.full [14,10] (some 4)),(.full [14,10] (some 6)),(.full [14,10] (some 8)),(.full [14,10] (some 10)),(.full [14,10] (some 12))]

private theorem prefix_check_2_50 :
    inputChunk_2_50.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_51 : List CausalView := [(.full [14,10] (some 14)),(.full [14,10] (some 16)),(.full [14,10] (some 18)),(.full [14,11] none),(.full [14,11] (some 0)),(.full [14,11] (some 2)),(.full [14,11] (some 4)),(.full [14,11] (some 6)),(.full [14,11] (some 8)),(.full [14,11] (some 10)),(.full [14,11] (some 12)),(.full [14,11] (some 14)),(.full [14,11] (some 16)),(.full [14,11] (some 18)),(.full [14,12] none),(.full [14,12] (some 0)),(.full [14,12] (some 2)),(.full [14,12] (some 4)),(.full [14,12] (some 6)),(.full [14,12] (some 8)),(.full [14,12] (some 10)),(.full [14,12] (some 12)),(.full [14,12] (some 14)),(.full [14,12] (some 16)),(.full [14,12] (some 18)),(.full [14,13] none),(.full [14,13] (some 0)),(.full [14,13] (some 2)),(.full [14,13] (some 4)),(.full [14,13] (some 6)),(.full [14,13] (some 8)),(.full [14,13] (some 10)),(.full [14,13] (some 12)),(.full [14,13] (some 14)),(.full [14,13] (some 16)),(.full [14,13] (some 18)),(.full [14,14] none),(.full [14,14] (some 0)),(.full [14,14] (some 2)),(.full [14,14] (some 4)),(.full [14,14] (some 6)),(.full [14,14] (some 8)),(.full [14,14] (some 10)),(.full [14,14] (some 12)),(.full [14,14] (some 14)),(.full [14,14] (some 16)),(.full [14,14] (some 18)),(.full [14,15] none),(.full [14,15] (some 0)),(.full [14,15] (some 2)),(.full [14,15] (some 4)),(.full [14,15] (some 6)),(.full [14,15] (some 8)),(.full [14,15] (some 10)),(.full [14,15] (some 12)),(.full [14,15] (some 14)),(.full [14,15] (some 16)),(.full [14,15] (some 18)),(.full [14,16] none),(.full [14,16] (some 0)),(.full [14,16] (some 2)),(.full [14,16] (some 4)),(.full [14,16] (some 6)),(.full [14,16] (some 8))]

private theorem prefix_check_2_51 :
    inputChunk_2_51.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_52 : List CausalView := [(.full [14,16] (some 10)),(.full [14,16] (some 12)),(.full [14,16] (some 14)),(.full [14,16] (some 16)),(.full [14,16] (some 18)),(.full [14,17] none),(.full [14,17] (some 0)),(.full [14,17] (some 2)),(.full [14,17] (some 4)),(.full [14,17] (some 6)),(.full [14,17] (some 8)),(.full [14,17] (some 10)),(.full [14,17] (some 12)),(.full [14,17] (some 14)),(.full [14,17] (some 16)),(.full [14,17] (some 18)),(.full [14,18] none),(.full [14,18] (some 0)),(.full [14,18] (some 2)),(.full [14,18] (some 4)),(.full [14,18] (some 6)),(.full [14,18] (some 8)),(.full [14,18] (some 10)),(.full [14,18] (some 12)),(.full [14,18] (some 14)),(.full [14,18] (some 16)),(.full [14,18] (some 18)),(.full [15,0] none),(.full [15,0] (some 0)),(.full [15,0] (some 2)),(.full [15,0] (some 4)),(.full [15,0] (some 6)),(.full [15,0] (some 8)),(.full [15,0] (some 10)),(.full [15,0] (some 12)),(.full [15,0] (some 14)),(.full [15,0] (some 16)),(.full [15,0] (some 18)),(.full [15,1] none),(.full [15,1] (some 0)),(.full [15,1] (some 2)),(.full [15,1] (some 4)),(.full [15,1] (some 6)),(.full [15,1] (some 8)),(.full [15,1] (some 10)),(.full [15,1] (some 12)),(.full [15,1] (some 14)),(.full [15,1] (some 16)),(.full [15,1] (some 18)),(.full [15,2] none),(.full [15,2] (some 0)),(.full [15,2] (some 2)),(.full [15,2] (some 4)),(.full [15,2] (some 6)),(.full [15,2] (some 8)),(.full [15,2] (some 10)),(.full [15,2] (some 12)),(.full [15,2] (some 14)),(.full [15,2] (some 16)),(.full [15,2] (some 18)),(.full [15,3] none),(.full [15,3] (some 0)),(.full [15,3] (some 2)),(.full [15,3] (some 4))]

private theorem prefix_check_2_52 :
    inputChunk_2_52.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_53 : List CausalView := [(.full [15,3] (some 6)),(.full [15,3] (some 8)),(.full [15,3] (some 10)),(.full [15,3] (some 12)),(.full [15,3] (some 14)),(.full [15,3] (some 16)),(.full [15,3] (some 18)),(.full [15,4] none),(.full [15,4] (some 0)),(.full [15,4] (some 2)),(.full [15,4] (some 4)),(.full [15,4] (some 6)),(.full [15,4] (some 8)),(.full [15,4] (some 10)),(.full [15,4] (some 12)),(.full [15,4] (some 14)),(.full [15,4] (some 16)),(.full [15,4] (some 18)),(.full [15,5] none),(.full [15,5] (some 0)),(.full [15,5] (some 2)),(.full [15,5] (some 4)),(.full [15,5] (some 6)),(.full [15,5] (some 8)),(.full [15,5] (some 10)),(.full [15,5] (some 12)),(.full [15,5] (some 14)),(.full [15,5] (some 16)),(.full [15,5] (some 18)),(.full [15,6] none),(.full [15,6] (some 0)),(.full [15,6] (some 2)),(.full [15,6] (some 4)),(.full [15,6] (some 6)),(.full [15,6] (some 8)),(.full [15,6] (some 10)),(.full [15,6] (some 12)),(.full [15,6] (some 14)),(.full [15,6] (some 16)),(.full [15,6] (some 18)),(.full [15,7] none),(.full [15,7] (some 0)),(.full [15,7] (some 2)),(.full [15,7] (some 4)),(.full [15,7] (some 6)),(.full [15,7] (some 8)),(.full [15,7] (some 10)),(.full [15,7] (some 12)),(.full [15,7] (some 14)),(.full [15,7] (some 16)),(.full [15,7] (some 18)),(.full [15,8] none),(.full [15,8] (some 0)),(.full [15,8] (some 2)),(.full [15,8] (some 4)),(.full [15,8] (some 6)),(.full [15,8] (some 8)),(.full [15,8] (some 10)),(.full [15,8] (some 12)),(.full [15,8] (some 14)),(.full [15,8] (some 16)),(.full [15,8] (some 18)),(.full [15,9] none),(.full [15,9] (some 0))]

private theorem prefix_check_2_53 :
    inputChunk_2_53.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_54 : List CausalView := [(.full [15,9] (some 2)),(.full [15,9] (some 4)),(.full [15,9] (some 6)),(.full [15,9] (some 8)),(.full [15,9] (some 10)),(.full [15,9] (some 12)),(.full [15,9] (some 14)),(.full [15,9] (some 16)),(.full [15,9] (some 18)),(.full [15,10] none),(.full [15,10] (some 0)),(.full [15,10] (some 2)),(.full [15,10] (some 4)),(.full [15,10] (some 6)),(.full [15,10] (some 8)),(.full [15,10] (some 10)),(.full [15,10] (some 12)),(.full [15,10] (some 14)),(.full [15,10] (some 16)),(.full [15,10] (some 18)),(.full [15,11] none),(.full [15,11] (some 0)),(.full [15,11] (some 2)),(.full [15,11] (some 4)),(.full [15,11] (some 6)),(.full [15,11] (some 8)),(.full [15,11] (some 10)),(.full [15,11] (some 12)),(.full [15,11] (some 14)),(.full [15,11] (some 16)),(.full [15,11] (some 18)),(.full [15,12] none),(.full [15,12] (some 0)),(.full [15,12] (some 2)),(.full [15,12] (some 4)),(.full [15,12] (some 6)),(.full [15,12] (some 8)),(.full [15,12] (some 10)),(.full [15,12] (some 12)),(.full [15,12] (some 14)),(.full [15,12] (some 16)),(.full [15,12] (some 18)),(.full [15,13] none),(.full [15,13] (some 0)),(.full [15,13] (some 2)),(.full [15,13] (some 4)),(.full [15,13] (some 6)),(.full [15,13] (some 8)),(.full [15,13] (some 10)),(.full [15,13] (some 12)),(.full [15,13] (some 14)),(.full [15,13] (some 16)),(.full [15,13] (some 18)),(.full [15,14] none),(.full [15,14] (some 0)),(.full [15,14] (some 2)),(.full [15,14] (some 4)),(.full [15,14] (some 6)),(.full [15,14] (some 8)),(.full [15,14] (some 10)),(.full [15,14] (some 12)),(.full [15,14] (some 14)),(.full [15,14] (some 16)),(.full [15,14] (some 18))]

private theorem prefix_check_2_54 :
    inputChunk_2_54.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_55 : List CausalView := [(.full [15,15] none),(.full [15,15] (some 0)),(.full [15,15] (some 2)),(.full [15,15] (some 4)),(.full [15,15] (some 6)),(.full [15,15] (some 8)),(.full [15,15] (some 10)),(.full [15,15] (some 12)),(.full [15,15] (some 14)),(.full [15,15] (some 16)),(.full [15,15] (some 18)),(.full [15,16] none),(.full [15,16] (some 0)),(.full [15,16] (some 2)),(.full [15,16] (some 4)),(.full [15,16] (some 6)),(.full [15,16] (some 8)),(.full [15,16] (some 10)),(.full [15,16] (some 12)),(.full [15,16] (some 14)),(.full [15,16] (some 16)),(.full [15,16] (some 18)),(.full [15,17] none),(.full [15,17] (some 0)),(.full [15,17] (some 2)),(.full [15,17] (some 4)),(.full [15,17] (some 6)),(.full [15,17] (some 8)),(.full [15,17] (some 10)),(.full [15,17] (some 12)),(.full [15,17] (some 14)),(.full [15,17] (some 16)),(.full [15,17] (some 18)),(.full [15,18] none),(.full [15,18] (some 0)),(.full [15,18] (some 2)),(.full [15,18] (some 4)),(.full [15,18] (some 6)),(.full [15,18] (some 8)),(.full [15,18] (some 10)),(.full [15,18] (some 12)),(.full [15,18] (some 14)),(.full [15,18] (some 16)),(.full [15,18] (some 18)),(.full [16,0] none),(.full [16,0] (some 0)),(.full [16,0] (some 2)),(.full [16,0] (some 4)),(.full [16,0] (some 6)),(.full [16,0] (some 8)),(.full [16,0] (some 10)),(.full [16,0] (some 12)),(.full [16,0] (some 14)),(.full [16,0] (some 16)),(.full [16,0] (some 18)),(.full [16,1] none),(.full [16,1] (some 0)),(.full [16,1] (some 2)),(.full [16,1] (some 4)),(.full [16,1] (some 6)),(.full [16,1] (some 8)),(.full [16,1] (some 10)),(.full [16,1] (some 12)),(.full [16,1] (some 14))]

private theorem prefix_check_2_55 :
    inputChunk_2_55.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_56 : List CausalView := [(.full [16,1] (some 16)),(.full [16,1] (some 18)),(.full [16,2] none),(.full [16,2] (some 0)),(.full [16,2] (some 2)),(.full [16,2] (some 4)),(.full [16,2] (some 6)),(.full [16,2] (some 8)),(.full [16,2] (some 10)),(.full [16,2] (some 12)),(.full [16,2] (some 14)),(.full [16,2] (some 16)),(.full [16,2] (some 18)),(.full [16,3] none),(.full [16,3] (some 0)),(.full [16,3] (some 2)),(.full [16,3] (some 4)),(.full [16,3] (some 6)),(.full [16,3] (some 8)),(.full [16,3] (some 10)),(.full [16,3] (some 12)),(.full [16,3] (some 14)),(.full [16,3] (some 16)),(.full [16,3] (some 18)),(.full [16,4] none),(.full [16,4] (some 0)),(.full [16,4] (some 2)),(.full [16,4] (some 4)),(.full [16,4] (some 6)),(.full [16,4] (some 8)),(.full [16,4] (some 10)),(.full [16,4] (some 12)),(.full [16,4] (some 14)),(.full [16,4] (some 16)),(.full [16,4] (some 18)),(.full [16,5] none),(.full [16,5] (some 0)),(.full [16,5] (some 2)),(.full [16,5] (some 4)),(.full [16,5] (some 6)),(.full [16,5] (some 8)),(.full [16,5] (some 10)),(.full [16,5] (some 12)),(.full [16,5] (some 14)),(.full [16,5] (some 16)),(.full [16,5] (some 18)),(.full [16,6] none),(.full [16,6] (some 0)),(.full [16,6] (some 2)),(.full [16,6] (some 4)),(.full [16,6] (some 6)),(.full [16,6] (some 8)),(.full [16,6] (some 10)),(.full [16,6] (some 12)),(.full [16,6] (some 14)),(.full [16,6] (some 16)),(.full [16,6] (some 18)),(.full [16,7] none),(.full [16,7] (some 0)),(.full [16,7] (some 2)),(.full [16,7] (some 4)),(.full [16,7] (some 6)),(.full [16,7] (some 8)),(.full [16,7] (some 10))]

private theorem prefix_check_2_56 :
    inputChunk_2_56.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_57 : List CausalView := [(.full [16,7] (some 12)),(.full [16,7] (some 14)),(.full [16,7] (some 16)),(.full [16,7] (some 18)),(.full [16,8] none),(.full [16,8] (some 0)),(.full [16,8] (some 2)),(.full [16,8] (some 4)),(.full [16,8] (some 6)),(.full [16,8] (some 8)),(.full [16,8] (some 10)),(.full [16,8] (some 12)),(.full [16,8] (some 14)),(.full [16,8] (some 16)),(.full [16,8] (some 18)),(.full [16,9] none),(.full [16,9] (some 0)),(.full [16,9] (some 2)),(.full [16,9] (some 4)),(.full [16,9] (some 6)),(.full [16,9] (some 8)),(.full [16,9] (some 10)),(.full [16,9] (some 12)),(.full [16,9] (some 14)),(.full [16,9] (some 16)),(.full [16,9] (some 18)),(.full [16,10] none),(.full [16,10] (some 0)),(.full [16,10] (some 2)),(.full [16,10] (some 4)),(.full [16,10] (some 6)),(.full [16,10] (some 8)),(.full [16,10] (some 10)),(.full [16,10] (some 12)),(.full [16,10] (some 14)),(.full [16,10] (some 16)),(.full [16,10] (some 18)),(.full [16,11] none),(.full [16,11] (some 0)),(.full [16,11] (some 2)),(.full [16,11] (some 4)),(.full [16,11] (some 6)),(.full [16,11] (some 8)),(.full [16,11] (some 10)),(.full [16,11] (some 12)),(.full [16,11] (some 14)),(.full [16,11] (some 16)),(.full [16,11] (some 18)),(.full [16,12] none),(.full [16,12] (some 0)),(.full [16,12] (some 2)),(.full [16,12] (some 4)),(.full [16,12] (some 6)),(.full [16,12] (some 8)),(.full [16,12] (some 10)),(.full [16,12] (some 12)),(.full [16,12] (some 14)),(.full [16,12] (some 16)),(.full [16,12] (some 18)),(.full [16,13] none),(.full [16,13] (some 0)),(.full [16,13] (some 2)),(.full [16,13] (some 4)),(.full [16,13] (some 6))]

private theorem prefix_check_2_57 :
    inputChunk_2_57.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_58 : List CausalView := [(.full [16,13] (some 8)),(.full [16,13] (some 10)),(.full [16,13] (some 12)),(.full [16,13] (some 14)),(.full [16,13] (some 16)),(.full [16,13] (some 18)),(.full [16,14] none),(.full [16,14] (some 0)),(.full [16,14] (some 2)),(.full [16,14] (some 4)),(.full [16,14] (some 6)),(.full [16,14] (some 8)),(.full [16,14] (some 10)),(.full [16,14] (some 12)),(.full [16,14] (some 14)),(.full [16,14] (some 16)),(.full [16,14] (some 18)),(.full [16,15] none),(.full [16,15] (some 0)),(.full [16,15] (some 2)),(.full [16,15] (some 4)),(.full [16,15] (some 6)),(.full [16,15] (some 8)),(.full [16,15] (some 10)),(.full [16,15] (some 12)),(.full [16,15] (some 14)),(.full [16,15] (some 16)),(.full [16,15] (some 18)),(.full [16,16] none),(.full [16,16] (some 0)),(.full [16,16] (some 2)),(.full [16,16] (some 4)),(.full [16,16] (some 6)),(.full [16,16] (some 8)),(.full [16,16] (some 10)),(.full [16,16] (some 12)),(.full [16,16] (some 14)),(.full [16,16] (some 16)),(.full [16,16] (some 18)),(.full [16,17] none),(.full [16,17] (some 0)),(.full [16,17] (some 2)),(.full [16,17] (some 4)),(.full [16,17] (some 6)),(.full [16,17] (some 8)),(.full [16,17] (some 10)),(.full [16,17] (some 12)),(.full [16,17] (some 14)),(.full [16,17] (some 16)),(.full [16,17] (some 18)),(.full [16,18] none),(.full [16,18] (some 0)),(.full [16,18] (some 2)),(.full [16,18] (some 4)),(.full [16,18] (some 6)),(.full [16,18] (some 8)),(.full [16,18] (some 10)),(.full [16,18] (some 12)),(.full [16,18] (some 14)),(.full [16,18] (some 16)),(.full [16,18] (some 18)),(.full [17,0] none),(.full [17,0] (some 0)),(.full [17,0] (some 2))]

private theorem prefix_check_2_58 :
    inputChunk_2_58.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_59 : List CausalView := [(.full [17,0] (some 4)),(.full [17,0] (some 6)),(.full [17,0] (some 8)),(.full [17,0] (some 10)),(.full [17,0] (some 12)),(.full [17,0] (some 14)),(.full [17,0] (some 16)),(.full [17,0] (some 18)),(.full [17,1] none),(.full [17,1] (some 0)),(.full [17,1] (some 2)),(.full [17,1] (some 4)),(.full [17,1] (some 6)),(.full [17,1] (some 8)),(.full [17,1] (some 10)),(.full [17,1] (some 12)),(.full [17,1] (some 14)),(.full [17,1] (some 16)),(.full [17,1] (some 18)),(.full [17,2] none),(.full [17,2] (some 0)),(.full [17,2] (some 2)),(.full [17,2] (some 4)),(.full [17,2] (some 6)),(.full [17,2] (some 8)),(.full [17,2] (some 10)),(.full [17,2] (some 12)),(.full [17,2] (some 14)),(.full [17,2] (some 16)),(.full [17,2] (some 18)),(.full [17,3] none),(.full [17,3] (some 0)),(.full [17,3] (some 2)),(.full [17,3] (some 4)),(.full [17,3] (some 6)),(.full [17,3] (some 8)),(.full [17,3] (some 10)),(.full [17,3] (some 12)),(.full [17,3] (some 14)),(.full [17,3] (some 16)),(.full [17,3] (some 18)),(.full [17,4] none),(.full [17,4] (some 0)),(.full [17,4] (some 2)),(.full [17,4] (some 4)),(.full [17,4] (some 6)),(.full [17,4] (some 8)),(.full [17,4] (some 10)),(.full [17,4] (some 12)),(.full [17,4] (some 14)),(.full [17,4] (some 16)),(.full [17,4] (some 18)),(.full [17,5] none),(.full [17,5] (some 0)),(.full [17,5] (some 2)),(.full [17,5] (some 4)),(.full [17,5] (some 6)),(.full [17,5] (some 8)),(.full [17,5] (some 10)),(.full [17,5] (some 12)),(.full [17,5] (some 14)),(.full [17,5] (some 16)),(.full [17,5] (some 18)),(.full [17,6] none)]

private theorem prefix_check_2_59 :
    inputChunk_2_59.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_60 : List CausalView := [(.full [17,6] (some 0)),(.full [17,6] (some 2)),(.full [17,6] (some 4)),(.full [17,6] (some 6)),(.full [17,6] (some 8)),(.full [17,6] (some 10)),(.full [17,6] (some 12)),(.full [17,6] (some 14)),(.full [17,6] (some 16)),(.full [17,6] (some 18)),(.full [17,7] none),(.full [17,7] (some 0)),(.full [17,7] (some 2)),(.full [17,7] (some 4)),(.full [17,7] (some 6)),(.full [17,7] (some 8)),(.full [17,7] (some 10)),(.full [17,7] (some 12)),(.full [17,7] (some 14)),(.full [17,7] (some 16)),(.full [17,7] (some 18)),(.full [17,8] none),(.full [17,8] (some 0)),(.full [17,8] (some 2)),(.full [17,8] (some 4)),(.full [17,8] (some 6)),(.full [17,8] (some 8)),(.full [17,8] (some 10)),(.full [17,8] (some 12)),(.full [17,8] (some 14)),(.full [17,8] (some 16)),(.full [17,8] (some 18)),(.full [17,9] none),(.full [17,9] (some 0)),(.full [17,9] (some 2)),(.full [17,9] (some 4)),(.full [17,9] (some 6)),(.full [17,9] (some 8)),(.full [17,9] (some 10)),(.full [17,9] (some 12)),(.full [17,9] (some 14)),(.full [17,9] (some 16)),(.full [17,9] (some 18)),(.full [17,10] none),(.full [17,10] (some 0)),(.full [17,10] (some 2)),(.full [17,10] (some 4)),(.full [17,10] (some 6)),(.full [17,10] (some 8)),(.full [17,10] (some 10)),(.full [17,10] (some 12)),(.full [17,10] (some 14)),(.full [17,10] (some 16)),(.full [17,10] (some 18)),(.full [17,11] none),(.full [17,11] (some 0)),(.full [17,11] (some 2)),(.full [17,11] (some 4)),(.full [17,11] (some 6)),(.full [17,11] (some 8)),(.full [17,11] (some 10)),(.full [17,11] (some 12)),(.full [17,11] (some 14)),(.full [17,11] (some 16))]

private theorem prefix_check_2_60 :
    inputChunk_2_60.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_61 : List CausalView := [(.full [17,11] (some 18)),(.full [17,12] none),(.full [17,12] (some 0)),(.full [17,12] (some 2)),(.full [17,12] (some 4)),(.full [17,12] (some 6)),(.full [17,12] (some 8)),(.full [17,12] (some 10)),(.full [17,12] (some 12)),(.full [17,12] (some 14)),(.full [17,12] (some 16)),(.full [17,12] (some 18)),(.full [17,13] none),(.full [17,13] (some 0)),(.full [17,13] (some 2)),(.full [17,13] (some 4)),(.full [17,13] (some 6)),(.full [17,13] (some 8)),(.full [17,13] (some 10)),(.full [17,13] (some 12)),(.full [17,13] (some 14)),(.full [17,13] (some 16)),(.full [17,13] (some 18)),(.full [17,14] none),(.full [17,14] (some 0)),(.full [17,14] (some 2)),(.full [17,14] (some 4)),(.full [17,14] (some 6)),(.full [17,14] (some 8)),(.full [17,14] (some 10)),(.full [17,14] (some 12)),(.full [17,14] (some 14)),(.full [17,14] (some 16)),(.full [17,14] (some 18)),(.full [17,15] none),(.full [17,15] (some 0)),(.full [17,15] (some 2)),(.full [17,15] (some 4)),(.full [17,15] (some 6)),(.full [17,15] (some 8)),(.full [17,15] (some 10)),(.full [17,15] (some 12)),(.full [17,15] (some 14)),(.full [17,15] (some 16)),(.full [17,15] (some 18)),(.full [17,16] none),(.full [17,16] (some 0)),(.full [17,16] (some 2)),(.full [17,16] (some 4)),(.full [17,16] (some 6)),(.full [17,16] (some 8)),(.full [17,16] (some 10)),(.full [17,16] (some 12)),(.full [17,16] (some 14)),(.full [17,16] (some 16)),(.full [17,16] (some 18)),(.full [17,17] none),(.full [17,17] (some 0)),(.full [17,17] (some 2)),(.full [17,17] (some 4)),(.full [17,17] (some 6)),(.full [17,17] (some 8)),(.full [17,17] (some 10)),(.full [17,17] (some 12))]

private theorem prefix_check_2_61 :
    inputChunk_2_61.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_62 : List CausalView := [(.full [17,17] (some 14)),(.full [17,17] (some 16)),(.full [17,17] (some 18)),(.full [17,18] none),(.full [17,18] (some 0)),(.full [17,18] (some 2)),(.full [17,18] (some 4)),(.full [17,18] (some 6)),(.full [17,18] (some 8)),(.full [17,18] (some 10)),(.full [17,18] (some 12)),(.full [17,18] (some 14)),(.full [17,18] (some 16)),(.full [17,18] (some 18)),(.full [18,0] none),(.full [18,0] (some 0)),(.full [18,0] (some 2)),(.full [18,0] (some 4)),(.full [18,0] (some 6)),(.full [18,0] (some 8)),(.full [18,0] (some 10)),(.full [18,0] (some 12)),(.full [18,0] (some 14)),(.full [18,0] (some 16)),(.full [18,0] (some 18)),(.full [18,1] none),(.full [18,1] (some 0)),(.full [18,1] (some 2)),(.full [18,1] (some 4)),(.full [18,1] (some 6)),(.full [18,1] (some 8)),(.full [18,1] (some 10)),(.full [18,1] (some 12)),(.full [18,1] (some 14)),(.full [18,1] (some 16)),(.full [18,1] (some 18)),(.full [18,2] none),(.full [18,2] (some 0)),(.full [18,2] (some 2)),(.full [18,2] (some 4)),(.full [18,2] (some 6)),(.full [18,2] (some 8)),(.full [18,2] (some 10)),(.full [18,2] (some 12)),(.full [18,2] (some 14)),(.full [18,2] (some 16)),(.full [18,2] (some 18)),(.full [18,3] none),(.full [18,3] (some 0)),(.full [18,3] (some 2)),(.full [18,3] (some 4)),(.full [18,3] (some 6)),(.full [18,3] (some 8)),(.full [18,3] (some 10)),(.full [18,3] (some 12)),(.full [18,3] (some 14)),(.full [18,3] (some 16)),(.full [18,3] (some 18)),(.full [18,4] none),(.full [18,4] (some 0)),(.full [18,4] (some 2)),(.full [18,4] (some 4)),(.full [18,4] (some 6)),(.full [18,4] (some 8))]

private theorem prefix_check_2_62 :
    inputChunk_2_62.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_63 : List CausalView := [(.full [18,4] (some 10)),(.full [18,4] (some 12)),(.full [18,4] (some 14)),(.full [18,4] (some 16)),(.full [18,4] (some 18)),(.full [18,5] none),(.full [18,5] (some 0)),(.full [18,5] (some 2)),(.full [18,5] (some 4)),(.full [18,5] (some 6)),(.full [18,5] (some 8)),(.full [18,5] (some 10)),(.full [18,5] (some 12)),(.full [18,5] (some 14)),(.full [18,5] (some 16)),(.full [18,5] (some 18)),(.full [18,6] none),(.full [18,6] (some 0)),(.full [18,6] (some 2)),(.full [18,6] (some 4)),(.full [18,6] (some 6)),(.full [18,6] (some 8)),(.full [18,6] (some 10)),(.full [18,6] (some 12)),(.full [18,6] (some 14)),(.full [18,6] (some 16)),(.full [18,6] (some 18)),(.full [18,7] none),(.full [18,7] (some 0)),(.full [18,7] (some 2)),(.full [18,7] (some 4)),(.full [18,7] (some 6)),(.full [18,7] (some 8)),(.full [18,7] (some 10)),(.full [18,7] (some 12)),(.full [18,7] (some 14)),(.full [18,7] (some 16)),(.full [18,7] (some 18)),(.full [18,8] none),(.full [18,8] (some 0)),(.full [18,8] (some 2)),(.full [18,8] (some 4)),(.full [18,8] (some 6)),(.full [18,8] (some 8)),(.full [18,8] (some 10)),(.full [18,8] (some 12)),(.full [18,8] (some 14)),(.full [18,8] (some 16)),(.full [18,8] (some 18)),(.full [18,9] none),(.full [18,9] (some 0)),(.full [18,9] (some 2)),(.full [18,9] (some 4)),(.full [18,9] (some 6)),(.full [18,9] (some 8)),(.full [18,9] (some 10)),(.full [18,9] (some 12)),(.full [18,9] (some 14)),(.full [18,9] (some 16)),(.full [18,9] (some 18)),(.full [18,10] none),(.full [18,10] (some 0)),(.full [18,10] (some 2)),(.full [18,10] (some 4))]

private theorem prefix_check_2_63 :
    inputChunk_2_63.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_64 : List CausalView := [(.full [18,10] (some 6)),(.full [18,10] (some 8)),(.full [18,10] (some 10)),(.full [18,10] (some 12)),(.full [18,10] (some 14)),(.full [18,10] (some 16)),(.full [18,10] (some 18)),(.full [18,11] none),(.full [18,11] (some 0)),(.full [18,11] (some 2)),(.full [18,11] (some 4)),(.full [18,11] (some 6)),(.full [18,11] (some 8)),(.full [18,11] (some 10)),(.full [18,11] (some 12)),(.full [18,11] (some 14)),(.full [18,11] (some 16)),(.full [18,11] (some 18)),(.full [18,12] none),(.full [18,12] (some 0)),(.full [18,12] (some 2)),(.full [18,12] (some 4)),(.full [18,12] (some 6)),(.full [18,12] (some 8)),(.full [18,12] (some 10)),(.full [18,12] (some 12)),(.full [18,12] (some 14)),(.full [18,12] (some 16)),(.full [18,12] (some 18)),(.full [18,13] none),(.full [18,13] (some 0)),(.full [18,13] (some 2)),(.full [18,13] (some 4)),(.full [18,13] (some 6)),(.full [18,13] (some 8)),(.full [18,13] (some 10)),(.full [18,13] (some 12)),(.full [18,13] (some 14)),(.full [18,13] (some 16)),(.full [18,13] (some 18)),(.full [18,14] none),(.full [18,14] (some 0)),(.full [18,14] (some 2)),(.full [18,14] (some 4)),(.full [18,14] (some 6)),(.full [18,14] (some 8)),(.full [18,14] (some 10)),(.full [18,14] (some 12)),(.full [18,14] (some 14)),(.full [18,14] (some 16)),(.full [18,14] (some 18)),(.full [18,15] none),(.full [18,15] (some 0)),(.full [18,15] (some 2)),(.full [18,15] (some 4)),(.full [18,15] (some 6)),(.full [18,15] (some 8)),(.full [18,15] (some 10)),(.full [18,15] (some 12)),(.full [18,15] (some 14)),(.full [18,15] (some 16)),(.full [18,15] (some 18)),(.full [18,16] none),(.full [18,16] (some 0))]

private theorem prefix_check_2_64 :
    inputChunk_2_64.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_65 : List CausalView := [(.full [18,16] (some 2)),(.full [18,16] (some 4)),(.full [18,16] (some 6)),(.full [18,16] (some 8)),(.full [18,16] (some 10)),(.full [18,16] (some 12)),(.full [18,16] (some 14)),(.full [18,16] (some 16)),(.full [18,16] (some 18)),(.full [18,17] none),(.full [18,17] (some 0)),(.full [18,17] (some 2)),(.full [18,17] (some 4)),(.full [18,17] (some 6)),(.full [18,17] (some 8)),(.full [18,17] (some 10)),(.full [18,17] (some 12)),(.full [18,17] (some 14)),(.full [18,17] (some 16)),(.full [18,17] (some 18)),(.full [18,18] none),(.full [18,18] (some 0)),(.full [18,18] (some 2)),(.full [18,18] (some 4)),(.full [18,18] (some 6)),(.full [18,18] (some 8)),(.full [18,18] (some 10)),(.full [18,18] (some 12)),(.full [18,18] (some 14)),(.full [18,18] (some 16)),(.full [18,18] (some 18)),(.truncated [0,0]),(.truncated [0,1]),(.truncated [0,2]),(.truncated [0,3]),(.truncated [0,4]),(.truncated [0,5]),(.truncated [0,6]),(.truncated [0,7]),(.truncated [0,8]),(.truncated [0,9]),(.truncated [0,10]),(.truncated [0,11]),(.truncated [0,12]),(.truncated [0,13]),(.truncated [0,14]),(.truncated [0,15]),(.truncated [0,16]),(.truncated [0,17]),(.truncated [0,18]),(.truncated [1,0]),(.truncated [1,1]),(.truncated [1,2]),(.truncated [1,3]),(.truncated [1,4]),(.truncated [1,5]),(.truncated [1,6]),(.truncated [1,7]),(.truncated [1,8]),(.truncated [1,9]),(.truncated [1,10]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13])]

private theorem prefix_check_2_65 :
    inputChunk_2_65.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_66 : List CausalView := [(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [2,11]),(.truncated [2,12]),(.truncated [2,13]),(.truncated [2,14]),(.truncated [2,15]),(.truncated [2,16]),(.truncated [2,17]),(.truncated [2,18]),(.truncated [3,0]),(.truncated [3,1]),(.truncated [3,2]),(.truncated [3,3]),(.truncated [3,4]),(.truncated [3,5]),(.truncated [3,6]),(.truncated [3,7]),(.truncated [3,8]),(.truncated [3,9]),(.truncated [3,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [3,17]),(.truncated [3,18]),(.truncated [4,0]),(.truncated [4,1]),(.truncated [4,2]),(.truncated [4,3]),(.truncated [4,4]),(.truncated [4,5]),(.truncated [4,6]),(.truncated [4,7]),(.truncated [4,8]),(.truncated [4,9]),(.truncated [4,10]),(.truncated [4,11]),(.truncated [4,12]),(.truncated [4,13]),(.truncated [4,14]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [5,0]),(.truncated [5,1])]

private theorem prefix_check_2_66 :
    inputChunk_2_66.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_67 : List CausalView := [(.truncated [5,2]),(.truncated [5,3]),(.truncated [5,4]),(.truncated [5,5]),(.truncated [5,6]),(.truncated [5,7]),(.truncated [5,8]),(.truncated [5,9]),(.truncated [5,10]),(.truncated [5,11]),(.truncated [5,12]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8])]

private theorem prefix_check_2_67 :
    inputChunk_2_67.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_68 : List CausalView := [(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8]),(.truncated [10,9]),(.truncated [10,10]),(.truncated [10,11]),(.truncated [10,12]),(.truncated [10,13]),(.truncated [10,14]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [11,13]),(.truncated [11,14]),(.truncated [11,15])]

private theorem prefix_check_2_68 :
    inputChunk_2_68.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_69 : List CausalView := [(.truncated [11,16]),(.truncated [11,17]),(.truncated [11,18]),(.truncated [12,0]),(.truncated [12,1]),(.truncated [12,2]),(.truncated [12,3]),(.truncated [12,4]),(.truncated [12,5]),(.truncated [12,6]),(.truncated [12,7]),(.truncated [12,8]),(.truncated [12,9]),(.truncated [12,10]),(.truncated [12,11]),(.truncated [12,12]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [13,15]),(.truncated [13,16]),(.truncated [13,17]),(.truncated [13,18]),(.truncated [14,0]),(.truncated [14,1]),(.truncated [14,2]),(.truncated [14,3]),(.truncated [14,4]),(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [14,16]),(.truncated [14,17]),(.truncated [14,18]),(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3])]

private theorem prefix_check_2_69 :
    inputChunk_2_69.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_70 : List CausalView := [(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,0]),(.truncated [16,1]),(.truncated [16,2]),(.truncated [16,3]),(.truncated [16,4]),(.truncated [16,5]),(.truncated [16,6]),(.truncated [16,7]),(.truncated [16,8]),(.truncated [16,9]),(.truncated [16,10]),(.truncated [16,11]),(.truncated [16,12]),(.truncated [16,13]),(.truncated [16,14]),(.truncated [16,15]),(.truncated [16,16]),(.truncated [16,17]),(.truncated [16,18]),(.truncated [17,0]),(.truncated [17,1]),(.truncated [17,2]),(.truncated [17,3]),(.truncated [17,4]),(.truncated [17,5]),(.truncated [17,6]),(.truncated [17,7]),(.truncated [17,8]),(.truncated [17,9]),(.truncated [17,10]),(.truncated [17,11]),(.truncated [17,12]),(.truncated [17,13]),(.truncated [17,14]),(.truncated [17,15]),(.truncated [17,16]),(.truncated [17,17]),(.truncated [17,18]),(.truncated [18,0]),(.truncated [18,1]),(.truncated [18,2]),(.truncated [18,3]),(.truncated [18,4]),(.truncated [18,5]),(.truncated [18,6]),(.truncated [18,7]),(.truncated [18,8]),(.truncated [18,9]),(.truncated [18,10])]

private theorem prefix_check_2_70 :
    inputChunk_2_70.all (prefixCovered prefixGroups_2 2) = true := by decide

private def inputChunk_2_71 : List CausalView := [(.truncated [18,11]),(.truncated [18,12]),(.truncated [18,13]),(.truncated [18,14]),(.truncated [18,15]),(.truncated [18,16]),(.truncated [18,17]),(.truncated [18,18])]

private theorem prefix_check_2_71 :
    inputChunk_2_71.all (prefixCovered prefixGroups_2 2) = true := by decide

private theorem input_split_2 : boundedViews 2 =
    inputChunk_2_0 ++
    inputChunk_2_1 ++
    inputChunk_2_2 ++
    inputChunk_2_3 ++
    inputChunk_2_4 ++
    inputChunk_2_5 ++
    inputChunk_2_6 ++
    inputChunk_2_7 ++
    inputChunk_2_8 ++
    inputChunk_2_9 ++
    inputChunk_2_10 ++
    inputChunk_2_11 ++
    inputChunk_2_12 ++
    inputChunk_2_13 ++
    inputChunk_2_14 ++
    inputChunk_2_15 ++
    inputChunk_2_16 ++
    inputChunk_2_17 ++
    inputChunk_2_18 ++
    inputChunk_2_19 ++
    inputChunk_2_20 ++
    inputChunk_2_21 ++
    inputChunk_2_22 ++
    inputChunk_2_23 ++
    inputChunk_2_24 ++
    inputChunk_2_25 ++
    inputChunk_2_26 ++
    inputChunk_2_27 ++
    inputChunk_2_28 ++
    inputChunk_2_29 ++
    inputChunk_2_30 ++
    inputChunk_2_31 ++
    inputChunk_2_32 ++
    inputChunk_2_33 ++
    inputChunk_2_34 ++
    inputChunk_2_35 ++
    inputChunk_2_36 ++
    inputChunk_2_37 ++
    inputChunk_2_38 ++
    inputChunk_2_39 ++
    inputChunk_2_40 ++
    inputChunk_2_41 ++
    inputChunk_2_42 ++
    inputChunk_2_43 ++
    inputChunk_2_44 ++
    inputChunk_2_45 ++
    inputChunk_2_46 ++
    inputChunk_2_47 ++
    inputChunk_2_48 ++
    inputChunk_2_49 ++
    inputChunk_2_50 ++
    inputChunk_2_51 ++
    inputChunk_2_52 ++
    inputChunk_2_53 ++
    inputChunk_2_54 ++
    inputChunk_2_55 ++
    inputChunk_2_56 ++
    inputChunk_2_57 ++
    inputChunk_2_58 ++
    inputChunk_2_59 ++
    inputChunk_2_60 ++
    inputChunk_2_61 ++
    inputChunk_2_62 ++
    inputChunk_2_63 ++
    inputChunk_2_64 ++
    inputChunk_2_65 ++
    inputChunk_2_66 ++
    inputChunk_2_67 ++
    inputChunk_2_68 ++
    inputChunk_2_69 ++
    inputChunk_2_70 ++
    inputChunk_2_71 := by decide

theorem prefix_coverage_2 :
    (boundedViews 2).all (prefixCovered prefixGroups_2 2) = true := by
  rw [input_split_2]
  simp only [List.all_append,prefix_check_2_0,prefix_check_2_1,prefix_check_2_2,prefix_check_2_3,prefix_check_2_4,prefix_check_2_5,prefix_check_2_6,prefix_check_2_7,prefix_check_2_8,prefix_check_2_9,prefix_check_2_10,prefix_check_2_11,prefix_check_2_12,prefix_check_2_13,prefix_check_2_14,prefix_check_2_15,prefix_check_2_16,prefix_check_2_17,prefix_check_2_18,prefix_check_2_19,prefix_check_2_20,prefix_check_2_21,prefix_check_2_22,prefix_check_2_23,prefix_check_2_24,prefix_check_2_25,prefix_check_2_26,prefix_check_2_27,prefix_check_2_28,prefix_check_2_29,prefix_check_2_30,prefix_check_2_31,prefix_check_2_32,prefix_check_2_33,prefix_check_2_34,prefix_check_2_35,prefix_check_2_36,prefix_check_2_37,prefix_check_2_38,prefix_check_2_39,prefix_check_2_40,prefix_check_2_41,prefix_check_2_42,prefix_check_2_43,prefix_check_2_44,prefix_check_2_45,prefix_check_2_46,prefix_check_2_47,prefix_check_2_48,prefix_check_2_49,prefix_check_2_50,prefix_check_2_51,prefix_check_2_52,prefix_check_2_53,prefix_check_2_54,prefix_check_2_55,prefix_check_2_56,prefix_check_2_57,prefix_check_2_58,prefix_check_2_59,prefix_check_2_60,prefix_check_2_61,prefix_check_2_62,prefix_check_2_63,prefix_check_2_64,prefix_check_2_65,prefix_check_2_66,prefix_check_2_67,prefix_check_2_68,prefix_check_2_69,prefix_check_2_70,prefix_check_2_71,Bool.and_true,Bool.true_and]

private def block_left_0_0_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_0_0_1 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_0_checked :
    sameViews (runViews 0 block_left_0_0_0 prefixGroup_0_0) image_left_0_0_1 = true := by decide

private def block_left_0_0_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_0_0_2 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_1_checked :
    sameViews (runViews 0 block_left_0_0_1 image_left_0_0_1) image_left_0_0_2 = true := by decide

private def block_left_0_0_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_0_0_3 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_2_checked :
    sameViews (runViews 0 block_left_0_0_2 image_left_0_0_2) image_left_0_0_3 = true := by decide

private def block_left_0_0_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_0_0_4 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_3_checked :
    sameViews (runViews 0 block_left_0_0_3 image_left_0_0_3) image_left_0_0_4 = true := by decide

private def block_left_0_0_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_0_0_5 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_4_checked :
    sameViews (runViews 0 block_left_0_0_4 image_left_0_0_4) image_left_0_0_5 = true := by decide

private def block_left_0_0_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_0_0_6 : List CausalView := [(.truncated [])]

private theorem block_left_0_0_5_checked :
    sameViews (runViews 0 block_left_0_0_5 image_left_0_0_5) image_left_0_0_6 = true := by decide

private def block_left_0_0_6 : List Nat := [11,3,11,2]

private theorem block_left_0_0_6_checked :
    sameViews (runViews 0 block_left_0_0_6 image_left_0_0_6) finalGroup_0_0 = true := by decide

private theorem suffix_left_0_0 :
    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 := by
  have h6 := (sameViews_exact _ _).mp block_left_0_0_6_checked
  have h5 := runViews_chain 0 block_left_0_0_5 [11,3,11,2]
    image_left_0_0_5 image_left_0_0_6 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_5_checked) h6
  have h4 := runViews_chain 0 block_left_0_0_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_0_4 image_left_0_0_5 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_4_checked) h5
  have h3 := runViews_chain 0 block_left_0_0_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_0_3 image_left_0_0_4 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_3_checked) h4
  have h2 := runViews_chain 0 block_left_0_0_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_0_2 image_left_0_0_3 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_2_checked) h3
  have h1 := runViews_chain 0 block_left_0_0_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_0_1 image_left_0_0_2 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_1_checked) h2
  have h0 := runViews_chain 0 block_left_0_0_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_0_0 image_left_0_0_1 finalGroup_0_0
    ((sameViews_exact _ _).mp block_left_0_0_0_checked) h1
  exact h0

private def block_right_0_0_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_0_0_1 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_0_checked :
    sameViews (runViews 0 block_right_0_0_0 prefixGroup_0_0) image_right_0_0_1 = true := by decide

private def block_right_0_0_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_0_0_2 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_1_checked :
    sameViews (runViews 0 block_right_0_0_1 image_right_0_0_1) image_right_0_0_2 = true := by decide

private def block_right_0_0_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_0_0_3 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_2_checked :
    sameViews (runViews 0 block_right_0_0_2 image_right_0_0_2) image_right_0_0_3 = true := by decide

private def block_right_0_0_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_0_0_4 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_3_checked :
    sameViews (runViews 0 block_right_0_0_3 image_right_0_0_3) image_right_0_0_4 = true := by decide

private def block_right_0_0_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_0_0_5 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_4_checked :
    sameViews (runViews 0 block_right_0_0_4 image_right_0_0_4) image_right_0_0_5 = true := by decide

private def block_right_0_0_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_0_0_6 : List CausalView := [(.truncated [])]

private theorem block_right_0_0_5_checked :
    sameViews (runViews 0 block_right_0_0_5 image_right_0_0_5) image_right_0_0_6 = true := by decide

private def block_right_0_0_6 : List Nat := [11,3,11,2]

private theorem block_right_0_0_6_checked :
    sameViews (runViews 0 block_right_0_0_6 image_right_0_0_6) finalGroup_0_0 = true := by decide

private theorem suffix_right_0_0 :
    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_0 ↔ b ∈ finalGroup_0_0 := by
  have h6 := (sameViews_exact _ _).mp block_right_0_0_6_checked
  have h5 := runViews_chain 0 block_right_0_0_5 [11,3,11,2]
    image_right_0_0_5 image_right_0_0_6 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_5_checked) h6
  have h4 := runViews_chain 0 block_right_0_0_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_0_4 image_right_0_0_5 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_4_checked) h5
  have h3 := runViews_chain 0 block_right_0_0_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_0_3 image_right_0_0_4 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_3_checked) h4
  have h2 := runViews_chain 0 block_right_0_0_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_0_2 image_right_0_0_3 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_2_checked) h3
  have h1 := runViews_chain 0 block_right_0_0_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_0_1 image_right_0_0_2 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_1_checked) h2
  have h0 := runViews_chain 0 block_right_0_0_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_0_0 image_right_0_0_1 finalGroup_0_0
    ((sameViews_exact _ _).mp block_right_0_0_0_checked) h1
  exact h0

private def block_left_0_1_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_0_1_1 : List CausalView := []

private theorem block_left_0_1_0_checked :
    sameViews (runViews 0 block_left_0_1_0 prefixGroup_0_1) image_left_0_1_1 = true := by decide

private def block_left_0_1_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_0_1_2 : List CausalView := []

private theorem block_left_0_1_1_checked :
    sameViews (runViews 0 block_left_0_1_1 image_left_0_1_1) image_left_0_1_2 = true := by decide

private def block_left_0_1_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_0_1_3 : List CausalView := []

private theorem block_left_0_1_2_checked :
    sameViews (runViews 0 block_left_0_1_2 image_left_0_1_2) image_left_0_1_3 = true := by decide

private def block_left_0_1_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_0_1_4 : List CausalView := []

private theorem block_left_0_1_3_checked :
    sameViews (runViews 0 block_left_0_1_3 image_left_0_1_3) image_left_0_1_4 = true := by decide

private def block_left_0_1_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_0_1_5 : List CausalView := []

private theorem block_left_0_1_4_checked :
    sameViews (runViews 0 block_left_0_1_4 image_left_0_1_4) image_left_0_1_5 = true := by decide

private def block_left_0_1_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_0_1_6 : List CausalView := []

private theorem block_left_0_1_5_checked :
    sameViews (runViews 0 block_left_0_1_5 image_left_0_1_5) image_left_0_1_6 = true := by decide

private def block_left_0_1_6 : List Nat := [11,3,11,2]

private theorem block_left_0_1_6_checked :
    sameViews (runViews 0 block_left_0_1_6 image_left_0_1_6) finalGroup_0_1 = true := by decide

private theorem suffix_left_0_1 :
    ∀ b, b ∈ runViews 0 leftRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 := by
  have h6 := (sameViews_exact _ _).mp block_left_0_1_6_checked
  have h5 := runViews_chain 0 block_left_0_1_5 [11,3,11,2]
    image_left_0_1_5 image_left_0_1_6 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_5_checked) h6
  have h4 := runViews_chain 0 block_left_0_1_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_1_4 image_left_0_1_5 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_4_checked) h5
  have h3 := runViews_chain 0 block_left_0_1_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_1_3 image_left_0_1_4 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_3_checked) h4
  have h2 := runViews_chain 0 block_left_0_1_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_1_2 image_left_0_1_3 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_2_checked) h3
  have h1 := runViews_chain 0 block_left_0_1_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_0_1_1 image_left_0_1_2 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_1_checked) h2
  have h0 := runViews_chain 0 block_left_0_1_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_0_1 image_left_0_1_1 finalGroup_0_1
    ((sameViews_exact _ _).mp block_left_0_1_0_checked) h1
  exact h0

private def block_right_0_1_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_0_1_1 : List CausalView := []

private theorem block_right_0_1_0_checked :
    sameViews (runViews 0 block_right_0_1_0 prefixGroup_0_1) image_right_0_1_1 = true := by decide

private def block_right_0_1_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_0_1_2 : List CausalView := []

private theorem block_right_0_1_1_checked :
    sameViews (runViews 0 block_right_0_1_1 image_right_0_1_1) image_right_0_1_2 = true := by decide

private def block_right_0_1_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_0_1_3 : List CausalView := []

private theorem block_right_0_1_2_checked :
    sameViews (runViews 0 block_right_0_1_2 image_right_0_1_2) image_right_0_1_3 = true := by decide

private def block_right_0_1_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_0_1_4 : List CausalView := []

private theorem block_right_0_1_3_checked :
    sameViews (runViews 0 block_right_0_1_3 image_right_0_1_3) image_right_0_1_4 = true := by decide

private def block_right_0_1_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_0_1_5 : List CausalView := []

private theorem block_right_0_1_4_checked :
    sameViews (runViews 0 block_right_0_1_4 image_right_0_1_4) image_right_0_1_5 = true := by decide

private def block_right_0_1_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_0_1_6 : List CausalView := []

private theorem block_right_0_1_5_checked :
    sameViews (runViews 0 block_right_0_1_5 image_right_0_1_5) image_right_0_1_6 = true := by decide

private def block_right_0_1_6 : List Nat := [11,3,11,2]

private theorem block_right_0_1_6_checked :
    sameViews (runViews 0 block_right_0_1_6 image_right_0_1_6) finalGroup_0_1 = true := by decide

private theorem suffix_right_0_1 :
    ∀ b, b ∈ runViews 0 rightRest prefixGroup_0_1 ↔ b ∈ finalGroup_0_1 := by
  have h6 := (sameViews_exact _ _).mp block_right_0_1_6_checked
  have h5 := runViews_chain 0 block_right_0_1_5 [11,3,11,2]
    image_right_0_1_5 image_right_0_1_6 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_5_checked) h6
  have h4 := runViews_chain 0 block_right_0_1_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_1_4 image_right_0_1_5 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_4_checked) h5
  have h3 := runViews_chain 0 block_right_0_1_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_1_3 image_right_0_1_4 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_3_checked) h4
  have h2 := runViews_chain 0 block_right_0_1_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_1_2 image_right_0_1_3 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_2_checked) h3
  have h1 := runViews_chain 0 block_right_0_1_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_0_1_1 image_right_0_1_2 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_1_checked) h2
  have h0 := runViews_chain 0 block_right_0_1_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_0_1 image_right_0_1_1 finalGroup_0_1
    ((sameViews_exact _ _).mp block_right_0_1_0_checked) h1
  exact h0

private def block_left_1_0_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_1_0_1 : List CausalView := [(.truncated [9])]

private theorem block_left_1_0_0_checked :
    sameViews (runViews 1 block_left_1_0_0 prefixGroup_1_0) image_left_1_0_1 = true := by decide

private def block_left_1_0_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_1_0_2 : List CausalView := [(.truncated [0]),(.truncated [1]),(.truncated [2]),(.truncated [3]),(.truncated [4]),(.truncated [5]),(.truncated [6]),(.truncated [7]),(.truncated [8])]

private theorem block_left_1_0_1_checked :
    sameViews (runViews 1 block_left_1_0_1 image_left_1_0_1) image_left_1_0_2 = true := by decide

private def block_left_1_0_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_1_0_3 : List CausalView := [(.truncated [9]),(.truncated [10]),(.truncated [11]),(.truncated [12]),(.truncated [13]),(.truncated [14]),(.truncated [15]),(.truncated [16]),(.truncated [17]),(.truncated [18])]

private theorem block_left_1_0_2_checked :
    sameViews (runViews 1 block_left_1_0_2 image_left_1_0_2) image_left_1_0_3 = true := by decide

private def block_left_1_0_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_1_0_4 : List CausalView := [(.truncated [9])]

private theorem block_left_1_0_3_checked :
    sameViews (runViews 1 block_left_1_0_3 image_left_1_0_3) image_left_1_0_4 = true := by decide

private def block_left_1_0_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_1_0_5 : List CausalView := [(.truncated [5]),(.truncated [6]),(.truncated [7]),(.truncated [8]),(.truncated [9]),(.truncated [10]),(.truncated [11]),(.truncated [12])]

private theorem block_left_1_0_4_checked :
    sameViews (runViews 1 block_left_1_0_4 image_left_1_0_4) image_left_1_0_5 = true := by decide

private def block_left_1_0_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_1_0_6 : List CausalView := [(.truncated [0]),(.truncated [1]),(.truncated [2]),(.truncated [3]),(.truncated [4]),(.truncated [5]),(.truncated [6]),(.truncated [7]),(.truncated [8]),(.truncated [9]),(.truncated [10])]

private theorem block_left_1_0_5_checked :
    sameViews (runViews 1 block_left_1_0_5 image_left_1_0_5) image_left_1_0_6 = true := by decide

private def block_left_1_0_6 : List Nat := [11,3,11,2]

private theorem block_left_1_0_6_checked :
    sameViews (runViews 1 block_left_1_0_6 image_left_1_0_6) finalGroup_1_0 = true := by decide

private theorem suffix_left_1_0 :
    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0 := by
  have h6 := (sameViews_exact _ _).mp block_left_1_0_6_checked
  have h5 := runViews_chain 1 block_left_1_0_5 [11,3,11,2]
    image_left_1_0_5 image_left_1_0_6 finalGroup_1_0
    ((sameViews_exact _ _).mp block_left_1_0_5_checked) h6
  have h4 := runViews_chain 1 block_left_1_0_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_1_0_4 image_left_1_0_5 finalGroup_1_0
    ((sameViews_exact _ _).mp block_left_1_0_4_checked) h5
  have h3 := runViews_chain 1 block_left_1_0_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_1_0_3 image_left_1_0_4 finalGroup_1_0
    ((sameViews_exact _ _).mp block_left_1_0_3_checked) h4
  have h2 := runViews_chain 1 block_left_1_0_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_1_0_2 image_left_1_0_3 finalGroup_1_0
    ((sameViews_exact _ _).mp block_left_1_0_2_checked) h3
  have h1 := runViews_chain 1 block_left_1_0_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_1_0_1 image_left_1_0_2 finalGroup_1_0
    ((sameViews_exact _ _).mp block_left_1_0_1_checked) h2
  have h0 := runViews_chain 1 block_left_1_0_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_1_0 image_left_1_0_1 finalGroup_1_0
    ((sameViews_exact _ _).mp block_left_1_0_0_checked) h1
  exact h0

private def block_right_1_0_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_1_0_1 : List CausalView := [(.truncated [14]),(.truncated [15]),(.truncated [16]),(.truncated [17])]

private theorem block_right_1_0_0_checked :
    sameViews (runViews 1 block_right_1_0_0 prefixGroup_1_0) image_right_1_0_1 = true := by decide

private def block_right_1_0_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_1_0_2 : List CausalView := [(.truncated [0]),(.truncated [1]),(.truncated [2]),(.truncated [3]),(.truncated [4]),(.truncated [5]),(.truncated [6]),(.truncated [7]),(.truncated [8]),(.truncated [9]),(.truncated [10]),(.truncated [11]),(.truncated [12]),(.truncated [13]),(.truncated [14]),(.truncated [15]),(.truncated [16]),(.truncated [17])]

private theorem block_right_1_0_1_checked :
    sameViews (runViews 1 block_right_1_0_1 image_right_1_0_1) image_right_1_0_2 = true := by decide

private def block_right_1_0_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_1_0_3 : List CausalView := [(.truncated [9]),(.truncated [15]),(.truncated [16]),(.truncated [17]),(.truncated [18])]

private theorem block_right_1_0_2_checked :
    sameViews (runViews 1 block_right_1_0_2 image_right_1_0_2) image_right_1_0_3 = true := by decide

private def block_right_1_0_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_1_0_4 : List CausalView := [(.truncated [9])]

private theorem block_right_1_0_3_checked :
    sameViews (runViews 1 block_right_1_0_3 image_right_1_0_3) image_right_1_0_4 = true := by decide

private def block_right_1_0_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_1_0_5 : List CausalView := [(.truncated [5]),(.truncated [6]),(.truncated [7]),(.truncated [8]),(.truncated [9]),(.truncated [10]),(.truncated [11]),(.truncated [12])]

private theorem block_right_1_0_4_checked :
    sameViews (runViews 1 block_right_1_0_4 image_right_1_0_4) image_right_1_0_5 = true := by decide

private def block_right_1_0_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_1_0_6 : List CausalView := [(.truncated [0]),(.truncated [1]),(.truncated [2]),(.truncated [3]),(.truncated [4]),(.truncated [5]),(.truncated [6]),(.truncated [7]),(.truncated [8]),(.truncated [9]),(.truncated [10])]

private theorem block_right_1_0_5_checked :
    sameViews (runViews 1 block_right_1_0_5 image_right_1_0_5) image_right_1_0_6 = true := by decide

private def block_right_1_0_6 : List Nat := [11,3,11,2]

private theorem block_right_1_0_6_checked :
    sameViews (runViews 1 block_right_1_0_6 image_right_1_0_6) finalGroup_1_0 = true := by decide

private theorem suffix_right_1_0 :
    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_0 ↔ b ∈ finalGroup_1_0 := by
  have h6 := (sameViews_exact _ _).mp block_right_1_0_6_checked
  have h5 := runViews_chain 1 block_right_1_0_5 [11,3,11,2]
    image_right_1_0_5 image_right_1_0_6 finalGroup_1_0
    ((sameViews_exact _ _).mp block_right_1_0_5_checked) h6
  have h4 := runViews_chain 1 block_right_1_0_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_1_0_4 image_right_1_0_5 finalGroup_1_0
    ((sameViews_exact _ _).mp block_right_1_0_4_checked) h5
  have h3 := runViews_chain 1 block_right_1_0_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_1_0_3 image_right_1_0_4 finalGroup_1_0
    ((sameViews_exact _ _).mp block_right_1_0_3_checked) h4
  have h2 := runViews_chain 1 block_right_1_0_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_1_0_2 image_right_1_0_3 finalGroup_1_0
    ((sameViews_exact _ _).mp block_right_1_0_2_checked) h3
  have h1 := runViews_chain 1 block_right_1_0_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_1_0_1 image_right_1_0_2 finalGroup_1_0
    ((sameViews_exact _ _).mp block_right_1_0_1_checked) h2
  have h0 := runViews_chain 1 block_right_1_0_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_1_0 image_right_1_0_1 finalGroup_1_0
    ((sameViews_exact _ _).mp block_right_1_0_0_checked) h1
  exact h0

private def block_left_1_1_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_1_1_1 : List CausalView := []

private theorem block_left_1_1_0_checked :
    sameViews (runViews 1 block_left_1_1_0 prefixGroup_1_1) image_left_1_1_1 = true := by decide

private def block_left_1_1_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_1_1_2 : List CausalView := []

private theorem block_left_1_1_1_checked :
    sameViews (runViews 1 block_left_1_1_1 image_left_1_1_1) image_left_1_1_2 = true := by decide

private def block_left_1_1_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_1_1_3 : List CausalView := []

private theorem block_left_1_1_2_checked :
    sameViews (runViews 1 block_left_1_1_2 image_left_1_1_2) image_left_1_1_3 = true := by decide

private def block_left_1_1_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_1_1_4 : List CausalView := []

private theorem block_left_1_1_3_checked :
    sameViews (runViews 1 block_left_1_1_3 image_left_1_1_3) image_left_1_1_4 = true := by decide

private def block_left_1_1_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_1_1_5 : List CausalView := []

private theorem block_left_1_1_4_checked :
    sameViews (runViews 1 block_left_1_1_4 image_left_1_1_4) image_left_1_1_5 = true := by decide

private def block_left_1_1_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_1_1_6 : List CausalView := []

private theorem block_left_1_1_5_checked :
    sameViews (runViews 1 block_left_1_1_5 image_left_1_1_5) image_left_1_1_6 = true := by decide

private def block_left_1_1_6 : List Nat := [11,3,11,2]

private theorem block_left_1_1_6_checked :
    sameViews (runViews 1 block_left_1_1_6 image_left_1_1_6) finalGroup_1_1 = true := by decide

private theorem suffix_left_1_1 :
    ∀ b, b ∈ runViews 1 leftRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1 := by
  have h6 := (sameViews_exact _ _).mp block_left_1_1_6_checked
  have h5 := runViews_chain 1 block_left_1_1_5 [11,3,11,2]
    image_left_1_1_5 image_left_1_1_6 finalGroup_1_1
    ((sameViews_exact _ _).mp block_left_1_1_5_checked) h6
  have h4 := runViews_chain 1 block_left_1_1_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_1_1_4 image_left_1_1_5 finalGroup_1_1
    ((sameViews_exact _ _).mp block_left_1_1_4_checked) h5
  have h3 := runViews_chain 1 block_left_1_1_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_1_1_3 image_left_1_1_4 finalGroup_1_1
    ((sameViews_exact _ _).mp block_left_1_1_3_checked) h4
  have h2 := runViews_chain 1 block_left_1_1_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_1_1_2 image_left_1_1_3 finalGroup_1_1
    ((sameViews_exact _ _).mp block_left_1_1_2_checked) h3
  have h1 := runViews_chain 1 block_left_1_1_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_1_1_1 image_left_1_1_2 finalGroup_1_1
    ((sameViews_exact _ _).mp block_left_1_1_1_checked) h2
  have h0 := runViews_chain 1 block_left_1_1_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_1_1 image_left_1_1_1 finalGroup_1_1
    ((sameViews_exact _ _).mp block_left_1_1_0_checked) h1
  exact h0

private def block_right_1_1_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_1_1_1 : List CausalView := []

private theorem block_right_1_1_0_checked :
    sameViews (runViews 1 block_right_1_1_0 prefixGroup_1_1) image_right_1_1_1 = true := by decide

private def block_right_1_1_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_1_1_2 : List CausalView := []

private theorem block_right_1_1_1_checked :
    sameViews (runViews 1 block_right_1_1_1 image_right_1_1_1) image_right_1_1_2 = true := by decide

private def block_right_1_1_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_1_1_3 : List CausalView := []

private theorem block_right_1_1_2_checked :
    sameViews (runViews 1 block_right_1_1_2 image_right_1_1_2) image_right_1_1_3 = true := by decide

private def block_right_1_1_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_1_1_4 : List CausalView := []

private theorem block_right_1_1_3_checked :
    sameViews (runViews 1 block_right_1_1_3 image_right_1_1_3) image_right_1_1_4 = true := by decide

private def block_right_1_1_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_1_1_5 : List CausalView := []

private theorem block_right_1_1_4_checked :
    sameViews (runViews 1 block_right_1_1_4 image_right_1_1_4) image_right_1_1_5 = true := by decide

private def block_right_1_1_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_1_1_6 : List CausalView := []

private theorem block_right_1_1_5_checked :
    sameViews (runViews 1 block_right_1_1_5 image_right_1_1_5) image_right_1_1_6 = true := by decide

private def block_right_1_1_6 : List Nat := [11,3,11,2]

private theorem block_right_1_1_6_checked :
    sameViews (runViews 1 block_right_1_1_6 image_right_1_1_6) finalGroup_1_1 = true := by decide

private theorem suffix_right_1_1 :
    ∀ b, b ∈ runViews 1 rightRest prefixGroup_1_1 ↔ b ∈ finalGroup_1_1 := by
  have h6 := (sameViews_exact _ _).mp block_right_1_1_6_checked
  have h5 := runViews_chain 1 block_right_1_1_5 [11,3,11,2]
    image_right_1_1_5 image_right_1_1_6 finalGroup_1_1
    ((sameViews_exact _ _).mp block_right_1_1_5_checked) h6
  have h4 := runViews_chain 1 block_right_1_1_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_1_1_4 image_right_1_1_5 finalGroup_1_1
    ((sameViews_exact _ _).mp block_right_1_1_4_checked) h5
  have h3 := runViews_chain 1 block_right_1_1_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_1_1_3 image_right_1_1_4 finalGroup_1_1
    ((sameViews_exact _ _).mp block_right_1_1_3_checked) h4
  have h2 := runViews_chain 1 block_right_1_1_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_1_1_2 image_right_1_1_3 finalGroup_1_1
    ((sameViews_exact _ _).mp block_right_1_1_2_checked) h3
  have h1 := runViews_chain 1 block_right_1_1_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_1_1_1 image_right_1_1_2 finalGroup_1_1
    ((sameViews_exact _ _).mp block_right_1_1_1_checked) h2
  have h0 := runViews_chain 1 block_right_1_1_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_1_1 image_right_1_1_1 finalGroup_1_1
    ((sameViews_exact _ _).mp block_right_1_1_0_checked) h1
  exact h0

private def block_left_2_0_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_2_0_1 : List CausalView := [(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14])]

private theorem block_left_2_0_0_checked :
    sameViews (runViews 2 block_left_2_0_0 prefixGroup_2_0) image_left_2_0_1 = true := by decide

private def block_left_2_0_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_2_0_2 : List CausalView := [(.truncated [6,9]),(.truncated [6,10]),(.truncated [7,9]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4])]

private theorem block_left_2_0_1_checked :
    sameViews (runViews 2 block_left_2_0_1 image_left_2_0_1) image_left_2_0_2 = true := by decide

private def block_left_2_0_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_2_0_3 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4])]

private theorem block_left_2_0_2_checked :
    sameViews (runViews 2 block_left_2_0_2 image_left_2_0_2) image_left_2_0_3 = true := by decide

private def block_left_2_0_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_2_0_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_left_2_0_3_checked :
    sameViews (runViews 2 block_left_2_0_3 image_left_2_0_3) image_left_2_0_4 = true := by decide

private def block_left_2_0_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_2_0_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_left_2_0_4_checked :
    sameViews (runViews 2 block_left_2_0_4 image_left_2_0_4) image_left_2_0_5 = true := by decide

private def block_left_2_0_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_2_0_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_left_2_0_5_checked :
    sameViews (runViews 2 block_left_2_0_5 image_left_2_0_5) image_left_2_0_6 = true := by decide

private def block_left_2_0_6 : List Nat := [11,3,11,2]

private theorem block_left_2_0_6_checked :
    sameViews (runViews 2 block_left_2_0_6 image_left_2_0_6) finalGroup_2_0 = true := by decide

private theorem suffix_left_2_0 :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0 := by
  have h6 := (sameViews_exact _ _).mp block_left_2_0_6_checked
  have h5 := runViews_chain 2 block_left_2_0_5 [11,3,11,2]
    image_left_2_0_5 image_left_2_0_6 finalGroup_2_0
    ((sameViews_exact _ _).mp block_left_2_0_5_checked) h6
  have h4 := runViews_chain 2 block_left_2_0_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_0_4 image_left_2_0_5 finalGroup_2_0
    ((sameViews_exact _ _).mp block_left_2_0_4_checked) h5
  have h3 := runViews_chain 2 block_left_2_0_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_0_3 image_left_2_0_4 finalGroup_2_0
    ((sameViews_exact _ _).mp block_left_2_0_3_checked) h4
  have h2 := runViews_chain 2 block_left_2_0_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_0_2 image_left_2_0_3 finalGroup_2_0
    ((sameViews_exact _ _).mp block_left_2_0_2_checked) h3
  have h1 := runViews_chain 2 block_left_2_0_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_0_1 image_left_2_0_2 finalGroup_2_0
    ((sameViews_exact _ _).mp block_left_2_0_1_checked) h2
  have h0 := runViews_chain 2 block_left_2_0_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_0 image_left_2_0_1 finalGroup_2_0
    ((sameViews_exact _ _).mp block_left_2_0_0_checked) h1
  exact h0

private def block_right_2_0_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_2_0_1 : List CausalView := [(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8])]

private theorem block_right_2_0_0_checked :
    sameViews (runViews 2 block_right_2_0_0 prefixGroup_2_0) image_right_2_0_1 = true := by decide

private def block_right_2_0_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_2_0_2 : List CausalView := [(.truncated [0,7]),(.truncated [0,8]),(.truncated [0,9]),(.truncated [0,10]),(.truncated [4,9]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [10,9]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [12,9]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [17,1]),(.truncated [17,2]),(.truncated [17,3]),(.truncated [17,4])]

private theorem block_right_2_0_1_checked :
    sameViews (runViews 2 block_right_2_0_1 image_right_2_0_1) image_right_2_0_2 = true := by decide

private def block_right_2_0_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_2_0_3 : List CausalView := [(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,9]),(.truncated [17,4]),(.truncated [17,5]),(.truncated [17,6]),(.truncated [17,7])]

private theorem block_right_2_0_2_checked :
    sameViews (runViews 2 block_right_2_0_2 image_right_2_0_2) image_right_2_0_3 = true := by decide

private def block_right_2_0_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_2_0_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_right_2_0_3_checked :
    sameViews (runViews 2 block_right_2_0_3 image_right_2_0_3) image_right_2_0_4 = true := by decide

private def block_right_2_0_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_2_0_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_right_2_0_4_checked :
    sameViews (runViews 2 block_right_2_0_4 image_right_2_0_4) image_right_2_0_5 = true := by decide

private def block_right_2_0_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_2_0_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_right_2_0_5_checked :
    sameViews (runViews 2 block_right_2_0_5 image_right_2_0_5) image_right_2_0_6 = true := by decide

private def block_right_2_0_6 : List Nat := [11,3,11,2]

private theorem block_right_2_0_6_checked :
    sameViews (runViews 2 block_right_2_0_6 image_right_2_0_6) finalGroup_2_0 = true := by decide

private theorem suffix_right_2_0 :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_0 ↔ b ∈ finalGroup_2_0 := by
  have h6 := (sameViews_exact _ _).mp block_right_2_0_6_checked
  have h5 := runViews_chain 2 block_right_2_0_5 [11,3,11,2]
    image_right_2_0_5 image_right_2_0_6 finalGroup_2_0
    ((sameViews_exact _ _).mp block_right_2_0_5_checked) h6
  have h4 := runViews_chain 2 block_right_2_0_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_0_4 image_right_2_0_5 finalGroup_2_0
    ((sameViews_exact _ _).mp block_right_2_0_4_checked) h5
  have h3 := runViews_chain 2 block_right_2_0_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_0_3 image_right_2_0_4 finalGroup_2_0
    ((sameViews_exact _ _).mp block_right_2_0_3_checked) h4
  have h2 := runViews_chain 2 block_right_2_0_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_0_2 image_right_2_0_3 finalGroup_2_0
    ((sameViews_exact _ _).mp block_right_2_0_2_checked) h3
  have h1 := runViews_chain 2 block_right_2_0_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_0_1 image_right_2_0_2 finalGroup_2_0
    ((sameViews_exact _ _).mp block_right_2_0_1_checked) h2
  have h0 := runViews_chain 2 block_right_2_0_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_0 image_right_2_0_1 finalGroup_2_0
    ((sameViews_exact _ _).mp block_right_2_0_0_checked) h1
  exact h0

private def block_left_2_1_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_2_1_1 : List CausalView := []

private theorem block_left_2_1_0_checked :
    sameViews (runViews 2 block_left_2_1_0 prefixGroup_2_1) image_left_2_1_1 = true := by decide

private def block_left_2_1_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_2_1_2 : List CausalView := []

private theorem block_left_2_1_1_checked :
    sameViews (runViews 2 block_left_2_1_1 image_left_2_1_1) image_left_2_1_2 = true := by decide

private def block_left_2_1_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_2_1_3 : List CausalView := []

private theorem block_left_2_1_2_checked :
    sameViews (runViews 2 block_left_2_1_2 image_left_2_1_2) image_left_2_1_3 = true := by decide

private def block_left_2_1_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_2_1_4 : List CausalView := []

private theorem block_left_2_1_3_checked :
    sameViews (runViews 2 block_left_2_1_3 image_left_2_1_3) image_left_2_1_4 = true := by decide

private def block_left_2_1_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_2_1_5 : List CausalView := []

private theorem block_left_2_1_4_checked :
    sameViews (runViews 2 block_left_2_1_4 image_left_2_1_4) image_left_2_1_5 = true := by decide

private def block_left_2_1_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_2_1_6 : List CausalView := []

private theorem block_left_2_1_5_checked :
    sameViews (runViews 2 block_left_2_1_5 image_left_2_1_5) image_left_2_1_6 = true := by decide

private def block_left_2_1_6 : List Nat := [11,3,11,2]

private theorem block_left_2_1_6_checked :
    sameViews (runViews 2 block_left_2_1_6 image_left_2_1_6) finalGroup_2_1 = true := by decide

private theorem suffix_left_2_1 :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1 := by
  have h6 := (sameViews_exact _ _).mp block_left_2_1_6_checked
  have h5 := runViews_chain 2 block_left_2_1_5 [11,3,11,2]
    image_left_2_1_5 image_left_2_1_6 finalGroup_2_1
    ((sameViews_exact _ _).mp block_left_2_1_5_checked) h6
  have h4 := runViews_chain 2 block_left_2_1_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_1_4 image_left_2_1_5 finalGroup_2_1
    ((sameViews_exact _ _).mp block_left_2_1_4_checked) h5
  have h3 := runViews_chain 2 block_left_2_1_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_1_3 image_left_2_1_4 finalGroup_2_1
    ((sameViews_exact _ _).mp block_left_2_1_3_checked) h4
  have h2 := runViews_chain 2 block_left_2_1_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_1_2 image_left_2_1_3 finalGroup_2_1
    ((sameViews_exact _ _).mp block_left_2_1_2_checked) h3
  have h1 := runViews_chain 2 block_left_2_1_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_1_1 image_left_2_1_2 finalGroup_2_1
    ((sameViews_exact _ _).mp block_left_2_1_1_checked) h2
  have h0 := runViews_chain 2 block_left_2_1_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_1 image_left_2_1_1 finalGroup_2_1
    ((sameViews_exact _ _).mp block_left_2_1_0_checked) h1
  exact h0

private def block_right_2_1_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_2_1_1 : List CausalView := []

private theorem block_right_2_1_0_checked :
    sameViews (runViews 2 block_right_2_1_0 prefixGroup_2_1) image_right_2_1_1 = true := by decide

private def block_right_2_1_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_2_1_2 : List CausalView := []

private theorem block_right_2_1_1_checked :
    sameViews (runViews 2 block_right_2_1_1 image_right_2_1_1) image_right_2_1_2 = true := by decide

private def block_right_2_1_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_2_1_3 : List CausalView := []

private theorem block_right_2_1_2_checked :
    sameViews (runViews 2 block_right_2_1_2 image_right_2_1_2) image_right_2_1_3 = true := by decide

private def block_right_2_1_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_2_1_4 : List CausalView := []

private theorem block_right_2_1_3_checked :
    sameViews (runViews 2 block_right_2_1_3 image_right_2_1_3) image_right_2_1_4 = true := by decide

private def block_right_2_1_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_2_1_5 : List CausalView := []

private theorem block_right_2_1_4_checked :
    sameViews (runViews 2 block_right_2_1_4 image_right_2_1_4) image_right_2_1_5 = true := by decide

private def block_right_2_1_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_2_1_6 : List CausalView := []

private theorem block_right_2_1_5_checked :
    sameViews (runViews 2 block_right_2_1_5 image_right_2_1_5) image_right_2_1_6 = true := by decide

private def block_right_2_1_6 : List Nat := [11,3,11,2]

private theorem block_right_2_1_6_checked :
    sameViews (runViews 2 block_right_2_1_6 image_right_2_1_6) finalGroup_2_1 = true := by decide

private theorem suffix_right_2_1 :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_1 ↔ b ∈ finalGroup_2_1 := by
  have h6 := (sameViews_exact _ _).mp block_right_2_1_6_checked
  have h5 := runViews_chain 2 block_right_2_1_5 [11,3,11,2]
    image_right_2_1_5 image_right_2_1_6 finalGroup_2_1
    ((sameViews_exact _ _).mp block_right_2_1_5_checked) h6
  have h4 := runViews_chain 2 block_right_2_1_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_1_4 image_right_2_1_5 finalGroup_2_1
    ((sameViews_exact _ _).mp block_right_2_1_4_checked) h5
  have h3 := runViews_chain 2 block_right_2_1_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_1_3 image_right_2_1_4 finalGroup_2_1
    ((sameViews_exact _ _).mp block_right_2_1_3_checked) h4
  have h2 := runViews_chain 2 block_right_2_1_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_1_2 image_right_2_1_3 finalGroup_2_1
    ((sameViews_exact _ _).mp block_right_2_1_2_checked) h3
  have h1 := runViews_chain 2 block_right_2_1_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_1_1 image_right_2_1_2 finalGroup_2_1
    ((sameViews_exact _ _).mp block_right_2_1_1_checked) h2
  have h0 := runViews_chain 2 block_right_2_1_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_1 image_right_2_1_1 finalGroup_2_1
    ((sameViews_exact _ _).mp block_right_2_1_0_checked) h1
  exact h0

private def block_left_2_2_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_2_2_1 : List CausalView := [(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14])]

private theorem block_left_2_2_0_checked :
    sameViews (runViews 2 block_left_2_2_0 prefixGroup_2_2) image_left_2_2_1 = true := by decide

private def block_left_2_2_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_2_2_2 : List CausalView := [(.truncated [6,9]),(.truncated [6,10]),(.truncated [7,9]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4])]

private theorem block_left_2_2_1_checked :
    sameViews (runViews 2 block_left_2_2_1 image_left_2_2_1) image_left_2_2_2 = true := by decide

private def block_left_2_2_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_2_2_3 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4])]

private theorem block_left_2_2_2_checked :
    sameViews (runViews 2 block_left_2_2_2 image_left_2_2_2) image_left_2_2_3 = true := by decide

private def block_left_2_2_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_2_2_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_left_2_2_3_checked :
    sameViews (runViews 2 block_left_2_2_3 image_left_2_2_3) image_left_2_2_4 = true := by decide

private def block_left_2_2_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_2_2_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_left_2_2_4_checked :
    sameViews (runViews 2 block_left_2_2_4 image_left_2_2_4) image_left_2_2_5 = true := by decide

private def block_left_2_2_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_2_2_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_left_2_2_5_checked :
    sameViews (runViews 2 block_left_2_2_5 image_left_2_2_5) image_left_2_2_6 = true := by decide

private def block_left_2_2_6 : List Nat := [11,3,11,2]

private theorem block_left_2_2_6_checked :
    sameViews (runViews 2 block_left_2_2_6 image_left_2_2_6) finalGroup_2_2 = true := by decide

private theorem suffix_left_2_2 :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 := by
  have h6 := (sameViews_exact _ _).mp block_left_2_2_6_checked
  have h5 := runViews_chain 2 block_left_2_2_5 [11,3,11,2]
    image_left_2_2_5 image_left_2_2_6 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_5_checked) h6
  have h4 := runViews_chain 2 block_left_2_2_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_2_4 image_left_2_2_5 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_4_checked) h5
  have h3 := runViews_chain 2 block_left_2_2_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_2_3 image_left_2_2_4 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_3_checked) h4
  have h2 := runViews_chain 2 block_left_2_2_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_2_2 image_left_2_2_3 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_2_checked) h3
  have h1 := runViews_chain 2 block_left_2_2_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_2_1 image_left_2_2_2 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_1_checked) h2
  have h0 := runViews_chain 2 block_left_2_2_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_2 image_left_2_2_1 finalGroup_2_2
    ((sameViews_exact _ _).mp block_left_2_2_0_checked) h1
  exact h0

private def block_right_2_2_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_2_2_1 : List CausalView := [(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8])]

private theorem block_right_2_2_0_checked :
    sameViews (runViews 2 block_right_2_2_0 prefixGroup_2_2) image_right_2_2_1 = true := by decide

private def block_right_2_2_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_2_2_2 : List CausalView := [(.truncated [0,7]),(.truncated [0,8]),(.truncated [0,9]),(.truncated [0,10]),(.truncated [4,9]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [10,9]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [12,9]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [17,1]),(.truncated [17,2]),(.truncated [17,3]),(.truncated [17,4])]

private theorem block_right_2_2_1_checked :
    sameViews (runViews 2 block_right_2_2_1 image_right_2_2_1) image_right_2_2_2 = true := by decide

private def block_right_2_2_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_2_2_3 : List CausalView := [(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,9]),(.truncated [17,4]),(.truncated [17,5]),(.truncated [17,6]),(.truncated [17,7])]

private theorem block_right_2_2_2_checked :
    sameViews (runViews 2 block_right_2_2_2 image_right_2_2_2) image_right_2_2_3 = true := by decide

private def block_right_2_2_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_2_2_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_right_2_2_3_checked :
    sameViews (runViews 2 block_right_2_2_3 image_right_2_2_3) image_right_2_2_4 = true := by decide

private def block_right_2_2_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_2_2_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_right_2_2_4_checked :
    sameViews (runViews 2 block_right_2_2_4 image_right_2_2_4) image_right_2_2_5 = true := by decide

private def block_right_2_2_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_2_2_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_right_2_2_5_checked :
    sameViews (runViews 2 block_right_2_2_5 image_right_2_2_5) image_right_2_2_6 = true := by decide

private def block_right_2_2_6 : List Nat := [11,3,11,2]

private theorem block_right_2_2_6_checked :
    sameViews (runViews 2 block_right_2_2_6 image_right_2_2_6) finalGroup_2_2 = true := by decide

private theorem suffix_right_2_2 :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_2 ↔ b ∈ finalGroup_2_2 := by
  have h6 := (sameViews_exact _ _).mp block_right_2_2_6_checked
  have h5 := runViews_chain 2 block_right_2_2_5 [11,3,11,2]
    image_right_2_2_5 image_right_2_2_6 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_5_checked) h6
  have h4 := runViews_chain 2 block_right_2_2_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_2_4 image_right_2_2_5 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_4_checked) h5
  have h3 := runViews_chain 2 block_right_2_2_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_2_3 image_right_2_2_4 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_3_checked) h4
  have h2 := runViews_chain 2 block_right_2_2_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_2_2 image_right_2_2_3 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_2_checked) h3
  have h1 := runViews_chain 2 block_right_2_2_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_2_1 image_right_2_2_2 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_1_checked) h2
  have h0 := runViews_chain 2 block_right_2_2_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_2 image_right_2_2_1 finalGroup_2_2
    ((sameViews_exact _ _).mp block_right_2_2_0_checked) h1
  exact h0

private def block_left_2_3_0 : List Nat := [15,1,0,32,3,27,2,4]

private def image_left_2_3_1 : List CausalView := [(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14])]

private theorem block_left_2_3_0_checked :
    sameViews (runViews 2 block_left_2_3_0 prefixGroup_2_3) image_left_2_3_1 = true := by decide

private def block_left_2_3_1 : List Nat := [0,1,42,3,36,0,41,3]

private def image_left_2_3_2 : List CausalView := [(.truncated [6,9]),(.truncated [6,10]),(.truncated [7,9]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [7,17]),(.truncated [7,18]),(.truncated [8,0]),(.truncated [8,1]),(.truncated [8,2]),(.truncated [8,3]),(.truncated [8,4])]

private theorem block_left_2_3_1_checked :
    sameViews (runViews 2 block_left_2_3_1 image_left_2_3_1) image_left_2_3_2 = true := by decide

private def block_left_2_3_2 : List Nat := [0,17,1,29,0,3,0,43]

private def image_left_2_3_3 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4])]

private theorem block_left_2_3_2_checked :
    sameViews (runViews 2 block_left_2_3_2 image_left_2_3_2) image_left_2_3_3 = true := by decide

private def block_left_2_3_3 : List Nat := [2,0,1,16,1,1,33,1]

private def image_left_2_3_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_left_2_3_3_checked :
    sameViews (runViews 2 block_left_2_3_3 image_left_2_3_3) image_left_2_3_4 = true := by decide

private def block_left_2_3_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_left_2_3_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_left_2_3_4_checked :
    sameViews (runViews 2 block_left_2_3_4 image_left_2_3_4) image_left_2_3_5 = true := by decide

private def block_left_2_3_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_left_2_3_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_left_2_3_5_checked :
    sameViews (runViews 2 block_left_2_3_5 image_left_2_3_5) image_left_2_3_6 = true := by decide

private def block_left_2_3_6 : List Nat := [11,3,11,2]

private theorem block_left_2_3_6_checked :
    sameViews (runViews 2 block_left_2_3_6 image_left_2_3_6) finalGroup_2_3 = true := by decide

private theorem suffix_left_2_3 :
    ∀ b, b ∈ runViews 2 leftRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 := by
  have h6 := (sameViews_exact _ _).mp block_left_2_3_6_checked
  have h5 := runViews_chain 2 block_left_2_3_5 [11,3,11,2]
    image_left_2_3_5 image_left_2_3_6 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_5_checked) h6
  have h4 := runViews_chain 2 block_left_2_3_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_3_4 image_left_2_3_5 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_4_checked) h5
  have h3 := runViews_chain 2 block_left_2_3_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_3_3 image_left_2_3_4 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_3_checked) h4
  have h2 := runViews_chain 2 block_left_2_3_2 [2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_3_2 image_left_2_3_3 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_2_checked) h3
  have h1 := runViews_chain 2 block_left_2_3_1 [0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_left_2_3_1 image_left_2_3_2 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_1_checked) h2
  have h0 := runViews_chain 2 block_left_2_3_0 [0,1,42,3,36,0,41,3,0,17,1,29,0,3,0,43,2,0,1,16,1,1,33,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_3 image_left_2_3_1 finalGroup_2_3
    ((sameViews_exact _ _).mp block_left_2_3_0_checked) h1
  exact h0

private def block_right_2_3_0 : List Nat := [4,1,1,34,0,30,2,23]

private def image_right_2_3_1 : List CausalView := [(.truncated [14,5]),(.truncated [14,6]),(.truncated [14,7]),(.truncated [14,8]),(.truncated [14,9]),(.truncated [14,10]),(.truncated [14,11]),(.truncated [14,12]),(.truncated [14,13]),(.truncated [14,14]),(.truncated [14,15]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8])]

private theorem block_right_2_3_0_checked :
    sameViews (runViews 2 block_right_2_3_0 prefixGroup_2_3) image_right_2_3_1 = true := by decide

private def block_right_2_3_1 : List Nat := [3,34,0,0,30,3,33,1]

private def image_right_2_3_2 : List CausalView := [(.truncated [0,7]),(.truncated [0,8]),(.truncated [0,9]),(.truncated [0,10]),(.truncated [4,9]),(.truncated [4,15]),(.truncated [4,16]),(.truncated [4,17]),(.truncated [4,18]),(.truncated [5,0]),(.truncated [5,1]),(.truncated [5,2]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,0]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12]),(.truncated [8,13]),(.truncated [8,14]),(.truncated [8,15]),(.truncated [8,16]),(.truncated [8,17]),(.truncated [8,18]),(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [10,9]),(.truncated [10,15]),(.truncated [10,16]),(.truncated [10,17]),(.truncated [10,18]),(.truncated [11,0]),(.truncated [11,1]),(.truncated [11,2]),(.truncated [11,3]),(.truncated [11,4]),(.truncated [11,5]),(.truncated [11,6]),(.truncated [11,7]),(.truncated [11,8]),(.truncated [11,9]),(.truncated [11,10]),(.truncated [11,11]),(.truncated [11,12]),(.truncated [12,9]),(.truncated [12,13]),(.truncated [12,14]),(.truncated [12,15]),(.truncated [12,16]),(.truncated [12,17]),(.truncated [12,18]),(.truncated [13,0]),(.truncated [13,1]),(.truncated [13,2]),(.truncated [13,3]),(.truncated [13,4]),(.truncated [13,5]),(.truncated [13,6]),(.truncated [13,7]),(.truncated [13,8]),(.truncated [13,9]),(.truncated [13,10]),(.truncated [13,11]),(.truncated [13,12]),(.truncated [13,13]),(.truncated [13,14]),(.truncated [17,1]),(.truncated [17,2]),(.truncated [17,3]),(.truncated [17,4])]

private theorem block_right_2_3_1_checked :
    sameViews (runViews 2 block_right_2_3_1 image_right_2_3_1) image_right_2_3_2 = true := by decide

private def block_right_2_3_2 : List Nat := [25,1,2,17,1,2,21,2]

private def image_right_2_3_3 : List CausalView := [(.truncated [15,0]),(.truncated [15,1]),(.truncated [15,2]),(.truncated [15,3]),(.truncated [15,4]),(.truncated [15,5]),(.truncated [15,6]),(.truncated [15,7]),(.truncated [15,8]),(.truncated [15,9]),(.truncated [15,10]),(.truncated [15,11]),(.truncated [15,12]),(.truncated [15,13]),(.truncated [15,14]),(.truncated [15,15]),(.truncated [15,16]),(.truncated [15,17]),(.truncated [15,18]),(.truncated [16,9]),(.truncated [17,4]),(.truncated [17,5]),(.truncated [17,6]),(.truncated [17,7])]

private theorem block_right_2_3_2_checked :
    sameViews (runViews 2 block_right_2_3_2 image_right_2_3_2) image_right_2_3_3 = true := by decide

private def block_right_2_3_3 : List Nat := [23,3,1,3,8,2,2,1]

private def image_right_2_3_4 : List CausalView := [(.truncated [9,0]),(.truncated [9,1]),(.truncated [9,2]),(.truncated [9,3]),(.truncated [9,4]),(.truncated [9,5]),(.truncated [9,6]),(.truncated [9,7]),(.truncated [9,8]),(.truncated [9,9]),(.truncated [9,10]),(.truncated [9,11]),(.truncated [9,12]),(.truncated [9,13]),(.truncated [9,14]),(.truncated [9,15]),(.truncated [9,16]),(.truncated [9,17])]

private theorem block_right_2_3_3_checked :
    sameViews (runViews 2 block_right_2_3_3 image_right_2_3_3) image_right_2_3_4 = true := by decide

private def block_right_2_3_4 : List Nat := [0,39,3,20,2,17,0,3]

private def image_right_2_3_5 : List CausalView := [(.truncated [5,9]),(.truncated [5,13]),(.truncated [5,14]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,5]),(.truncated [6,6]),(.truncated [6,7]),(.truncated [6,8]),(.truncated [6,9]),(.truncated [6,10]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [6,15]),(.truncated [6,16]),(.truncated [6,17]),(.truncated [6,18]),(.truncated [7,1]),(.truncated [7,2]),(.truncated [7,3]),(.truncated [7,4]),(.truncated [7,5]),(.truncated [7,6]),(.truncated [7,7]),(.truncated [7,8]),(.truncated [7,9]),(.truncated [7,10]),(.truncated [7,11]),(.truncated [7,12]),(.truncated [7,13]),(.truncated [7,14]),(.truncated [7,15]),(.truncated [7,16]),(.truncated [8,0]),(.truncated [9,9]),(.truncated [9,17]),(.truncated [9,18]),(.truncated [10,0]),(.truncated [10,1]),(.truncated [10,2]),(.truncated [10,3]),(.truncated [10,4]),(.truncated [10,5]),(.truncated [10,6]),(.truncated [10,7]),(.truncated [10,8])]

private theorem block_right_2_3_4_checked :
    sameViews (runViews 2 block_right_2_3_4 image_right_2_3_4) image_right_2_3_5 = true := by decide

private def block_right_2_3_5 : List Nat := [20,2,21,3,33,1,29,3]

private def image_right_2_3_6 : List CausalView := [(.truncated [1,9]),(.truncated [1,11]),(.truncated [1,12]),(.truncated [1,13]),(.truncated [1,14]),(.truncated [1,15]),(.truncated [1,16]),(.truncated [1,17]),(.truncated [1,18]),(.truncated [2,0]),(.truncated [2,1]),(.truncated [2,2]),(.truncated [2,3]),(.truncated [2,4]),(.truncated [2,5]),(.truncated [2,6]),(.truncated [2,7]),(.truncated [2,8]),(.truncated [2,9]),(.truncated [2,10]),(.truncated [3,11]),(.truncated [3,12]),(.truncated [3,13]),(.truncated [3,14]),(.truncated [3,15]),(.truncated [3,16]),(.truncated [5,9]),(.truncated [5,15]),(.truncated [5,16]),(.truncated [5,17]),(.truncated [5,18]),(.truncated [6,0]),(.truncated [6,1]),(.truncated [6,2]),(.truncated [6,3]),(.truncated [6,4]),(.truncated [6,11]),(.truncated [6,12]),(.truncated [6,13]),(.truncated [6,14]),(.truncated [8,5]),(.truncated [8,6]),(.truncated [8,7]),(.truncated [8,8]),(.truncated [8,9]),(.truncated [8,10]),(.truncated [8,11]),(.truncated [8,12])]

private theorem block_right_2_3_5_checked :
    sameViews (runViews 2 block_right_2_3_5 image_right_2_3_5) image_right_2_3_6 = true := by decide

private def block_right_2_3_6 : List Nat := [11,3,11,2]

private theorem block_right_2_3_6_checked :
    sameViews (runViews 2 block_right_2_3_6 image_right_2_3_6) finalGroup_2_3 = true := by decide

private theorem suffix_right_2_3 :
    ∀ b, b ∈ runViews 2 rightRest prefixGroup_2_3 ↔ b ∈ finalGroup_2_3 := by
  have h6 := (sameViews_exact _ _).mp block_right_2_3_6_checked
  have h5 := runViews_chain 2 block_right_2_3_5 [11,3,11,2]
    image_right_2_3_5 image_right_2_3_6 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_5_checked) h6
  have h4 := runViews_chain 2 block_right_2_3_4 [20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_3_4 image_right_2_3_5 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_4_checked) h5
  have h3 := runViews_chain 2 block_right_2_3_3 [0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_3_3 image_right_2_3_4 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_3_checked) h4
  have h2 := runViews_chain 2 block_right_2_3_2 [23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_3_2 image_right_2_3_3 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_2_checked) h3
  have h1 := runViews_chain 2 block_right_2_3_1 [25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    image_right_2_3_1 image_right_2_3_2 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_1_checked) h2
  have h0 := runViews_chain 2 block_right_2_3_0 [3,34,0,0,30,3,33,1,25,1,2,17,1,2,21,2,23,3,1,3,8,2,2,1,0,39,3,20,2,17,0,3,20,2,21,3,33,1,29,3,11,3,11,2]
    prefixGroup_2_3 image_right_2_3_1 finalGroup_2_3
    ((sameViews_exact _ _).mp block_right_2_3_0_checked) h1
  exact h0

theorem suffix_agreement_0 : prefixGroups_0.all (suffixAgrees 0) = true := by
  apply List.all_eq_true.mpr
  intro xs hx
  simp only [prefixGroups_0,List.mem_cons,List.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (sameViews_exact _ _).mpr (fun b => (suffix_left_0_0 b).trans (suffix_right_0_0 b).symm)
  · exact (sameViews_exact _ _).mpr (fun b => (suffix_left_0_1 b).trans (suffix_right_0_1 b).symm)

theorem suffix_agreement_1 : prefixGroups_1.all (suffixAgrees 1) = true := by
  apply List.all_eq_true.mpr
  intro xs hx
  simp only [prefixGroups_1,List.mem_cons,List.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact (sameViews_exact _ _).mpr (fun b => (suffix_left_1_0 b).trans (suffix_right_1_0 b).symm)
  · exact (sameViews_exact _ _).mpr (fun b => (suffix_left_1_1 b).trans (suffix_right_1_1 b).symm)

theorem suffix_agreement_2 : prefixGroups_2.all (suffixAgrees 2) = true := by
  apply List.all_eq_true.mpr
  intro xs hx
  simp only [prefixGroups_2,List.mem_cons,List.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact (sameViews_exact _ _).mpr (fun b => (suffix_left_2_0 b).trans (suffix_right_2_0 b).symm)
  · exact (sameViews_exact _ _).mpr (fun b => (suffix_left_2_1 b).trans (suffix_right_2_1 b).symm)
  · exact (sameViews_exact _ _).mpr (fun b => (suffix_left_2_2 b).trans (suffix_right_2_2 b).symm)
  · exact (sameViews_exact _ _).mpr (fun b => (suffix_left_2_3 b).trans (suffix_right_2_3 b).symm)

theorem complete_causal_relations_equal (k : Nat) (hk : k ≤ 2)
    (v : CausalView) (hv : CausalViewBound k v) (z : CausalView) :
    CausalTrace k leftPorts v z ↔ CausalTrace k rightPorts v z := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact causal_relation_of_coverage prefix_coverage_0 suffix_agreement_0 hv z
  · exact causal_relation_of_coverage prefix_coverage_1 suffix_agreement_1 hv z
  · exact causal_relation_of_coverage prefix_coverage_2 suffix_agreement_2 hv z

/- Literal D and H tables from the existing prebadge packet.
Zero denotes a dead transition; original state q is represented by q+1. -/
def rawTableD : Array (Array Nat) := #[
  #[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[24,25,26,27,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[24,25,26,27,0,7,8,9,10,11,12,13,14,15,16,0,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[24,25,26,27,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,0,21,22,17,7,8,9,18,19,12,20,0,23,23],
  #[24,25,26,27,6,7,8,9,10,11,12,13,14,28,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[2,29,30,31,32,33,34,35,36,37,38,39,40,41,42,32,33,34,35,36,37,38,39,40,43,0,0,0,0,0,0,0,0,44,45,43,0,0,0,0,0,0,0,0,23,0],
  #[46,29,30,31,0,33,34,35,36,37,38,39,40,41,42,0,33,34,35,36,37,38,39,40,43,33,0,0,0,0,0,0,0,44,45,43,33,0,0,0,0,0,0,0,23,0],
  #[46,29,30,31,0,0,34,35,36,37,38,39,40,41,42,0,0,34,35,36,37,38,39,40,43,33,34,0,0,0,0,0,0,44,45,43,33,34,0,0,0,0,0,0,23,0],
  #[46,29,30,31,0,0,0,35,36,37,38,39,40,41,42,0,0,0,35,36,37,38,39,40,43,33,34,35,0,0,0,0,0,44,45,43,33,34,35,0,0,0,0,0,23,0],
  #[46,29,30,31,0,0,0,0,36,37,38,39,40,41,42,0,0,0,0,36,37,38,39,40,43,33,34,35,47,0,0,0,0,44,45,43,33,34,35,47,0,0,0,0,23,0],
  #[48,3,4,31,0,0,0,0,0,37,38,39,40,41,42,0,0,0,0,0,37,38,39,40,43,33,34,35,47,49,0,0,0,44,45,43,33,34,35,47,49,0,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,38,39,40,41,42,0,0,0,0,0,0,38,39,40,43,33,34,35,47,49,38,0,0,44,45,43,33,34,35,47,49,38,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,39,40,41,42,0,0,0,0,0,0,0,39,40,43,33,34,35,47,49,38,50,0,44,45,43,33,34,35,47,49,38,50,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,0,40,51,42,0,0,0,0,0,0,0,0,40,43,33,34,35,47,49,38,50,40,44,45,43,33,34,35,47,49,38,50,40,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,0,0,51,42,0,0,0,0,0,0,0,0,0,43,33,34,35,47,49,38,50,40,44,45,43,33,34,35,47,49,38,50,40,23,0],
  #[0,0,30,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,43,33,34,35,47,49,38,50,40,44,45,43,33,34,35,47,49,38,50,40,0,0],
  #[46,29,30,31,32,33,34,35,36,37,38,39,40,41,42,32,33,34,35,36,37,38,39,40,43,0,0,0,0,0,0,0,0,44,45,43,0,0,0,0,0,0,0,0,23,0],
  #[46,3,4,31,0,0,0,0,36,37,38,39,40,41,42,0,0,0,0,36,37,38,39,40,43,33,34,35,47,0,0,0,0,44,45,43,33,34,35,47,0,0,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,37,38,39,40,41,42,0,0,0,0,0,37,38,39,40,43,33,34,35,47,49,0,0,0,44,45,43,33,34,35,47,49,0,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,39,40,51,42,0,0,0,0,0,0,0,39,40,43,33,34,35,47,49,38,50,0,44,45,43,33,34,35,47,49,38,50,0,23,0],
  #[46,29,0,0,32,33,34,35,36,37,38,39,40,51,42,32,33,34,35,36,37,38,39,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[2,29,30,31,32,33,34,35,36,37,38,39,40,41,42,32,33,34,35,36,37,38,39,40,0,0,0,0,0,0,0,0,0,44,45,0,0,0,0,0,0,0,0,0,23,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[52,53,54,55,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[52,53,54,55,0,7,8,9,10,11,12,13,14,15,16,0,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[52,53,54,55,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,0,21,22,17,7,8,9,18,19,12,20,0,23,23],
  #[52,53,54,55,6,7,8,9,10,11,12,13,14,28,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[48,29,30,31,0,0,0,0,0,0,0,0,0,51,42,0,0,0,0,0,0,0,0,0,43,33,34,35,47,49,38,50,40,44,45,43,33,34,35,47,49,38,50,40,0,0],
  #[24,25,26,27,0,7,8,9,10,11,12,13,14,15,16,0,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,0],
  #[24,25,26,27,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,0,21,22,17,7,8,9,18,19,12,20,0,23,0],
  #[24,25,26,27,6,7,8,9,10,11,12,13,14,28,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,0],
  #[56,57,57,57,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,59,0,0,0,0,0,0,0,0,64,58,59,0,0,0,0,0,0,0,0,23,0],
  #[57,57,57,57,0,59,59,59,59,60,61,61,61,62,63,0,59,59,59,59,60,61,61,61,59,59,0,0,0,0,0,0,0,64,58,59,59,0,0,0,0,0,0,0,23,0],
  #[57,57,57,57,0,0,59,59,59,60,61,61,61,62,63,0,0,59,59,59,60,61,61,61,59,59,59,0,0,0,0,0,0,64,58,59,59,59,0,0,0,0,0,0,23,0],
  #[57,57,57,57,0,0,0,59,59,60,61,61,61,62,63,0,0,0,59,59,60,61,61,61,59,59,59,59,0,0,0,0,0,64,58,59,59,59,59,0,0,0,0,0,23,0],
  #[57,57,57,57,0,0,0,0,59,60,61,61,61,62,63,0,0,0,0,59,60,61,61,61,59,59,59,59,65,0,0,0,0,64,58,59,59,59,59,65,0,0,0,0,23,0],
  #[66,56,56,57,0,0,0,0,0,60,61,61,61,62,63,0,0,0,0,0,60,61,61,61,59,59,59,59,65,61,0,0,0,64,58,59,59,59,59,65,61,0,0,0,23,0],
  #[66,57,57,57,0,0,0,0,0,0,61,61,61,62,63,0,0,0,0,0,0,61,61,61,59,59,59,59,65,61,61,0,0,64,58,59,59,59,59,65,61,61,0,0,23,0],
  #[66,57,57,57,0,0,0,0,0,0,0,61,61,62,63,0,0,0,0,0,0,0,61,61,59,59,59,59,65,61,61,61,0,64,58,59,59,59,59,65,61,61,61,0,23,0],
  #[66,57,57,57,0,0,0,0,0,0,0,0,61,61,63,0,0,0,0,0,0,0,0,61,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,23,0],
  #[66,57,57,57,0,0,0,0,0,0,0,0,0,61,63,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,0,0],
  #[0,0,57,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,0,0],
  #[57,57,57,57,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,59,0,0,0,0,0,0,0,0,64,58,59,0,0,0,0,0,0,0,0,23,0],
  #[57,57,0,0,58,59,59,59,59,60,61,61,61,61,63,58,59,59,59,59,60,61,61,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[56,57,57,57,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,0,0,0,0,0,0,0,0,0,64,58,0,0,0,0,0,0,0,0,0,23,0],
  #[24,25,26,27,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,0],
  #[57,56,56,57,0,0,0,0,59,60,61,61,61,62,63,0,0,0,0,59,60,61,61,61,59,59,59,59,65,0,0,0,0,64,58,59,59,59,59,65,0,0,0,0,23,0],
  #[24,25,26,27,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,0,0],
  #[66,57,57,57,0,0,0,0,0,60,61,61,61,62,63,0,0,0,0,0,60,61,61,61,59,59,59,59,65,61,0,0,0,64,58,59,59,59,59,65,61,0,0,0,23,0],
  #[66,57,57,57,0,0,0,0,0,0,0,61,61,61,63,0,0,0,0,0,0,0,61,61,59,59,59,59,65,61,61,61,0,64,58,59,59,59,59,65,61,61,61,0,23,0],
  #[66,57,57,57,0,0,0,0,0,0,0,0,0,61,63,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,23,0],
  #[67,68,69,70,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[67,68,69,70,0,7,8,9,10,11,12,13,14,15,16,0,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[67,68,69,70,6,7,8,9,10,11,12,13,14,15,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,0,21,22,17,7,8,9,18,19,12,20,0,23,23],
  #[67,68,69,70,6,7,8,9,10,11,12,13,14,28,16,6,7,8,9,10,11,12,13,14,17,7,8,9,18,19,12,20,14,21,22,17,7,8,9,18,19,12,20,14,23,23],
  #[71,71,71,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,23],
  #[71,71,71,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[56,57,57,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[57,57,57,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[66,56,56,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[66,57,57,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[66,57,57,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,57,56,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[57,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[57,56,56,57,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[71,71,71,71,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,72,73,74,75,76,77,78,79,80,81,82,72,73,74,75,76,77,78,79,80,83,73,74,75,84,85,78,86,80,87,88,83,73,74,75,84,85,78,86,80,23,23],
  #[0,0,0,0,0,73,74,75,76,77,78,79,80,81,82,0,73,74,75,76,77,78,79,80,83,73,74,75,84,85,78,86,80,87,88,83,73,74,75,84,85,78,86,80,23,23],
  #[0,0,0,0,72,73,74,75,76,77,78,79,80,81,82,72,73,74,75,76,77,78,79,80,83,73,74,75,84,85,78,86,0,87,88,83,73,74,75,84,85,78,86,0,23,23],
  #[0,0,0,0,72,73,74,75,76,77,78,79,80,89,82,72,73,74,75,76,77,78,79,80,83,73,74,75,84,85,78,86,80,87,88,83,73,74,75,84,85,78,86,80,23,23],
  #[90,91,92,93,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,23],
  #[94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,98,0,0,0,0,0,0,0,0,109,110,98,0,0,0,0,0,0,0,0,23,0],
  #[111,95,96,97,0,99,100,101,102,103,104,105,106,107,108,0,99,100,101,102,103,104,105,106,98,99,0,0,0,0,0,0,0,109,110,98,99,0,0,0,0,0,0,0,23,0],
  #[111,95,96,97,0,0,100,101,102,103,104,105,106,107,108,0,0,100,101,102,103,104,105,106,98,99,100,0,0,0,0,0,0,109,110,98,99,100,0,0,0,0,0,0,23,0],
  #[111,95,96,97,0,0,0,101,102,103,104,105,106,107,108,0,0,0,101,102,103,104,105,106,98,99,100,101,0,0,0,0,0,109,110,98,99,100,101,0,0,0,0,0,23,0],
  #[111,95,96,97,0,0,0,0,102,103,104,105,106,107,108,0,0,0,0,102,103,104,105,106,98,99,100,101,102,0,0,0,0,109,110,98,99,100,101,102,0,0,0,0,23,0],
  #[112,113,114,97,0,0,0,0,0,103,104,105,106,107,108,0,0,0,0,0,103,104,105,106,98,99,100,101,102,103,0,0,0,109,110,98,99,100,101,102,103,0,0,0,23,0],
  #[112,95,96,97,0,0,0,0,0,0,104,105,106,107,108,0,0,0,0,0,0,104,105,106,98,99,100,101,102,103,104,0,0,109,110,98,99,100,101,102,103,104,0,0,23,0],
  #[112,95,96,97,0,0,0,0,0,0,0,105,106,107,108,0,0,0,0,0,0,0,105,106,98,99,100,101,102,103,104,115,0,109,110,98,99,100,101,102,103,104,115,0,23,0],
  #[112,95,96,97,0,0,0,0,0,0,0,0,106,116,108,0,0,0,0,0,0,0,0,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[112,95,96,97,0,0,0,0,0,0,0,0,0,116,108,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[0,0,96,117,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,0,0],
  #[111,95,96,97,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,98,0,0,0,0,0,0,0,0,109,110,98,0,0,0,0,0,0,0,0,23,0],
  #[111,113,114,97,0,0,0,0,102,103,104,105,106,107,108,0,0,0,0,102,103,104,105,106,98,99,100,101,102,0,0,0,0,109,110,98,99,100,101,102,0,0,0,0,23,0],
  #[112,95,96,97,0,0,0,0,0,103,104,105,106,107,108,0,0,0,0,0,103,104,105,106,98,99,100,101,102,103,0,0,0,109,110,98,99,100,101,102,103,0,0,0,23,0],
  #[112,95,96,97,0,0,0,0,0,0,0,105,106,116,108,0,0,0,0,0,0,0,105,106,98,99,100,101,102,103,104,115,0,109,110,98,99,100,101,102,103,104,115,0,23,0],
  #[111,95,0,0,98,99,100,101,102,103,104,105,106,116,108,98,99,100,101,102,103,104,105,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[94,95,96,97,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,0,0,0,0,0,0,0,0,0,109,110,0,0,0,0,0,0,0,0,0,23,0],
  #[112,95,96,97,0,0,0,0,0,0,0,0,0,116,108,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,0,0],
  #[67,68,69,70,118,119,120,121,122,123,124,125,126,127,128,118,119,120,121,122,123,124,125,126,129,119,120,121,130,131,124,132,126,133,134,129,119,120,121,130,131,124,132,126,23,23],
  #[67,68,69,70,0,119,120,121,122,123,124,125,126,127,128,0,119,120,121,122,123,124,125,126,129,119,120,121,130,131,124,132,126,133,134,129,119,120,121,130,131,124,132,126,23,23],
  #[67,68,69,70,118,119,120,121,122,123,124,125,126,127,128,118,119,120,121,122,123,124,125,126,129,119,120,121,130,131,124,132,0,133,134,129,119,120,121,130,131,124,132,0,23,23],
  #[67,68,69,70,118,119,120,121,122,123,124,125,126,135,128,118,119,120,121,122,123,124,125,126,129,119,120,121,130,131,124,132,126,133,134,129,119,120,121,130,131,124,132,126,23,23],
  #[0,0,0,0,136,137,138,139,140,141,142,143,144,145,146,136,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,144,151,152,147,137,138,139,148,149,142,150,144,23,23],
  #[0,0,0,0,0,137,138,139,140,141,142,143,144,145,146,0,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,144,151,152,147,137,138,139,148,149,142,150,144,23,0],
  #[0,0,0,0,136,137,138,139,140,141,142,143,144,145,146,136,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,0,151,152,147,137,138,139,148,149,142,150,0,23,0],
  #[0,0,0,0,136,137,138,139,140,141,142,143,144,153,146,136,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,144,151,152,147,137,138,139,148,149,142,150,144,23,0],
  #[0,0,0,0,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,59,0,0,0,0,0,0,0,0,64,58,59,0,0,0,0,0,0,0,0,23,0],
  #[0,0,0,0,0,59,59,59,59,60,61,61,61,62,63,0,59,59,59,59,60,61,61,61,59,59,0,0,0,0,0,0,0,64,58,59,59,0,0,0,0,0,0,0,23,0],
  #[0,0,0,0,0,0,59,59,59,60,61,61,61,62,63,0,0,59,59,59,60,61,61,61,59,59,59,0,0,0,0,0,0,64,58,59,59,59,0,0,0,0,0,0,23,0],
  #[0,0,0,0,0,0,0,59,59,60,61,61,61,62,63,0,0,0,59,59,60,61,61,61,59,59,59,59,0,0,0,0,0,64,58,59,59,59,59,0,0,0,0,0,23,0],
  #[0,0,0,0,0,0,0,0,59,60,61,61,61,62,63,0,0,0,0,59,60,61,61,61,59,59,59,59,65,0,0,0,0,64,58,59,59,59,59,65,0,0,0,0,23,0],
  #[0,0,0,0,0,0,0,0,0,60,61,61,61,62,63,0,0,0,0,0,60,61,61,61,59,59,59,59,65,61,0,0,0,64,58,59,59,59,59,65,61,0,0,0,23,0],
  #[0,0,0,0,0,0,0,0,0,0,61,61,61,62,63,0,0,0,0,0,0,61,61,61,59,59,59,59,65,61,61,0,0,64,58,59,59,59,59,65,61,61,0,0,23,0],
  #[0,0,0,0,0,0,0,0,0,0,0,61,61,62,63,0,0,0,0,0,0,0,61,61,59,59,59,59,65,61,61,61,0,64,58,59,59,59,59,65,61,61,61,0,23,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,61,61,63,0,0,0,0,0,0,0,0,61,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,23,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,61,63,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,0,0],
  #[0,0,0,0,58,59,59,59,59,60,61,61,61,61,63,58,59,59,59,59,60,61,61,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[0,0,0,0,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,0,0,0,0,0,0,0,0,0,64,58,0,0,0,0,0,0,0,0,0,23,0],
  #[0,0,0,0,136,137,138,139,140,141,142,143,144,145,146,136,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,144,151,152,147,137,138,139,148,149,142,150,144,23,0],
  #[0,0,0,0,136,137,138,139,140,141,142,143,144,145,146,136,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,144,151,152,147,137,138,139,148,149,142,150,144,0,0],
  #[0,0,0,0,0,137,138,139,140,141,142,143,144,145,146,0,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,144,151,152,147,137,138,139,148,149,142,150,144,23,23],
  #[0,0,0,0,136,137,138,139,140,141,142,143,144,145,146,136,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,0,151,152,147,137,138,139,148,149,142,150,0,23,23],
  #[0,0,0,0,0,0,0,0,0,0,0,61,61,61,63,0,0,0,0,0,0,0,61,61,59,59,59,59,65,61,61,61,0,64,58,59,59,59,59,65,61,61,61,0,23,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,61,63,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,23,0],
  #[0,0,0,0,136,137,138,139,140,141,142,143,144,153,146,136,137,138,139,140,141,142,143,144,147,137,138,139,148,149,142,150,144,151,152,147,137,138,139,148,149,142,150,144,23,23],
  #[154,155,156,157,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,59,0,0,0,0,0,0,0,0,64,58,59,0,0,0,0,0,0,0,0,23,0],
  #[158,155,156,157,0,59,59,59,59,60,61,61,61,62,63,0,59,59,59,59,60,61,61,61,59,59,0,0,0,0,0,0,0,64,58,59,59,0,0,0,0,0,0,0,23,0],
  #[158,155,156,157,0,0,59,59,59,60,61,61,61,62,63,0,0,59,59,59,60,61,61,61,59,59,59,0,0,0,0,0,0,64,58,59,59,59,0,0,0,0,0,0,23,0],
  #[158,155,156,157,0,0,0,59,59,60,61,61,61,62,63,0,0,0,59,59,60,61,61,61,59,59,59,59,0,0,0,0,0,64,58,59,59,59,59,0,0,0,0,0,23,0],
  #[158,155,156,157,0,0,0,0,59,60,61,61,61,62,63,0,0,0,0,59,60,61,61,61,59,59,59,59,65,0,0,0,0,64,58,59,59,59,59,65,0,0,0,0,23,0],
  #[159,160,161,157,0,0,0,0,0,60,61,61,61,62,63,0,0,0,0,0,60,61,61,61,59,59,59,59,65,61,0,0,0,64,58,59,59,59,59,65,61,0,0,0,23,0],
  #[159,155,156,157,0,0,0,0,0,0,61,61,61,62,63,0,0,0,0,0,0,61,61,61,59,59,59,59,65,61,61,0,0,64,58,59,59,59,59,65,61,61,0,0,23,0],
  #[159,155,156,157,0,0,0,0,0,0,0,61,61,62,63,0,0,0,0,0,0,0,61,61,59,59,59,59,65,61,61,61,0,64,58,59,59,59,59,65,61,61,61,0,23,0],
  #[159,155,156,157,0,0,0,0,0,0,0,0,61,61,63,0,0,0,0,0,0,0,0,61,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,23,0],
  #[159,155,156,157,0,0,0,0,0,0,0,0,0,61,63,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,23,0],
  #[0,0,156,162,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,0,0],
  #[158,155,156,157,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,59,0,0,0,0,0,0,0,0,64,58,59,0,0,0,0,0,0,0,0,23,0],
  #[158,160,161,157,0,0,0,0,59,60,61,61,61,62,63,0,0,0,0,59,60,61,61,61,59,59,59,59,65,0,0,0,0,64,58,59,59,59,59,65,0,0,0,0,23,0],
  #[159,155,156,157,0,0,0,0,0,60,61,61,61,62,63,0,0,0,0,0,60,61,61,61,59,59,59,59,65,61,0,0,0,64,58,59,59,59,59,65,61,0,0,0,23,0],
  #[159,155,156,157,0,0,0,0,0,0,0,61,61,61,63,0,0,0,0,0,0,0,61,61,59,59,59,59,65,61,61,61,0,64,58,59,59,59,59,65,61,61,61,0,23,0],
  #[158,155,0,0,58,59,59,59,59,60,61,61,61,61,63,58,59,59,59,59,60,61,61,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[154,155,156,157,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,0,0,0,0,0,0,0,0,0,64,58,0,0,0,0,0,0,0,0,0,23,0],
  #[159,155,156,157,0,0,0,0,0,0,0,0,0,61,63,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,0,0],
  #[163,164,165,166,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,98,0,0,0,0,0,0,0,0,109,110,98,0,0,0,0,0,0,0,0,23,0],
  #[167,164,165,166,0,99,100,101,102,103,104,105,106,107,108,0,99,100,101,102,103,104,105,106,98,99,0,0,0,0,0,0,0,109,110,98,99,0,0,0,0,0,0,0,23,0],
  #[167,164,165,166,0,0,100,101,102,103,104,105,106,107,108,0,0,100,101,102,103,104,105,106,98,99,100,0,0,0,0,0,0,109,110,98,99,100,0,0,0,0,0,0,23,0],
  #[167,164,165,166,0,0,0,101,102,103,104,105,106,107,108,0,0,0,101,102,103,104,105,106,98,99,100,101,0,0,0,0,0,109,110,98,99,100,101,0,0,0,0,0,23,0],
  #[167,164,165,166,0,0,0,0,102,103,104,105,106,107,108,0,0,0,0,102,103,104,105,106,98,99,100,101,102,0,0,0,0,109,110,98,99,100,101,102,0,0,0,0,23,0],
  #[168,169,170,166,0,0,0,0,0,103,104,105,106,107,108,0,0,0,0,0,103,104,105,106,98,99,100,101,102,103,0,0,0,109,110,98,99,100,101,102,103,0,0,0,23,0],
  #[168,164,165,166,0,0,0,0,0,0,104,105,106,107,108,0,0,0,0,0,0,104,105,106,98,99,100,101,102,103,104,0,0,109,110,98,99,100,101,102,103,104,0,0,23,0],
  #[168,164,165,166,0,0,0,0,0,0,0,105,106,107,108,0,0,0,0,0,0,0,105,106,98,99,100,101,102,103,104,115,0,109,110,98,99,100,101,102,103,104,115,0,23,0],
  #[168,164,165,166,0,0,0,0,0,0,0,0,106,116,108,0,0,0,0,0,0,0,0,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[168,164,165,166,0,0,0,0,0,0,0,0,0,116,108,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[0,0,165,171,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,0,0],
  #[167,164,165,166,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,98,0,0,0,0,0,0,0,0,109,110,98,0,0,0,0,0,0,0,0,23,0],
  #[167,169,170,166,0,0,0,0,102,103,104,105,106,107,108,0,0,0,0,102,103,104,105,106,98,99,100,101,102,0,0,0,0,109,110,98,99,100,101,102,0,0,0,0,23,0],
  #[168,164,165,166,0,0,0,0,0,103,104,105,106,107,108,0,0,0,0,0,103,104,105,106,98,99,100,101,102,103,0,0,0,109,110,98,99,100,101,102,103,0,0,0,23,0],
  #[168,164,165,166,0,0,0,0,0,0,0,105,106,116,108,0,0,0,0,0,0,0,105,106,98,99,100,101,102,103,104,115,0,109,110,98,99,100,101,102,103,104,115,0,23,0],
  #[167,164,0,0,98,99,100,101,102,103,104,105,106,116,108,98,99,100,101,102,103,104,105,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[163,164,165,166,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,0,0,0,0,0,0,0,0,0,109,110,0,0,0,0,0,0,0,0,0,23,0],
  #[168,164,165,166,0,0,0,0,0,0,0,0,0,116,108,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,0,0],
  #[24,25,26,27,172,173,174,175,176,177,178,179,180,181,182,172,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,180,187,188,183,173,174,175,184,185,178,186,180,23,23],
  #[24,25,26,27,0,173,174,175,176,177,178,179,180,181,182,0,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,180,187,188,183,173,174,175,184,185,178,186,180,23,0],
  #[24,25,26,27,172,173,174,175,176,177,178,179,180,181,182,172,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,0,187,188,183,173,174,175,184,185,178,186,0,23,0],
  #[24,25,26,27,172,173,174,175,176,177,178,179,180,189,182,172,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,180,187,188,183,173,174,175,184,185,178,186,180,23,0],
  #[24,25,26,27,172,173,174,175,176,177,178,179,180,181,182,172,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,180,187,188,183,173,174,175,184,185,178,186,180,23,0],
  #[24,25,26,27,172,173,174,175,176,177,178,179,180,181,182,172,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,180,187,188,183,173,174,175,184,185,178,186,180,0,0],
  #[24,25,26,27,0,173,174,175,176,177,178,179,180,181,182,0,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,180,187,188,183,173,174,175,184,185,178,186,180,23,23],
  #[24,25,26,27,172,173,174,175,176,177,178,179,180,181,182,172,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,0,187,188,183,173,174,175,184,185,178,186,0,23,23],
  #[24,25,26,27,172,173,174,175,176,177,178,179,180,189,182,172,173,174,175,176,177,178,179,180,183,173,174,175,184,185,178,186,180,187,188,183,173,174,175,184,185,178,186,180,23,23],
  #[0,0,0,0,190,191,192,193,194,195,196,197,198,199,200,190,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,198,205,206,201,191,192,193,202,203,196,204,198,23,23],
  #[0,0,0,0,0,191,192,193,194,195,196,197,198,199,200,0,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,198,205,206,201,191,192,193,202,203,196,204,198,23,0],
  #[0,0,0,0,190,191,192,193,194,195,196,197,198,199,200,190,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,0,205,206,201,191,192,193,202,203,196,204,0,23,0],
  #[0,0,0,0,190,191,192,193,194,195,196,197,198,207,200,190,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,198,205,206,201,191,192,193,202,203,196,204,198,23,0],
  #[0,0,0,0,190,191,192,193,194,195,196,197,198,199,200,190,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,198,205,206,201,191,192,193,202,203,196,204,198,23,0],
  #[0,0,0,0,190,191,192,193,194,195,196,197,198,199,200,190,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,198,205,206,201,191,192,193,202,203,196,204,198,0,0],
  #[0,0,0,0,0,191,192,193,194,195,196,197,198,199,200,0,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,198,205,206,201,191,192,193,202,203,196,204,198,23,23],
  #[0,0,0,0,190,191,192,193,194,195,196,197,198,199,200,190,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,0,205,206,201,191,192,193,202,203,196,204,0,23,23],
  #[0,0,0,0,190,191,192,193,194,195,196,197,198,207,200,190,191,192,193,194,195,196,197,198,201,191,192,193,202,203,196,204,198,205,206,201,191,192,193,202,203,196,204,198,23,23],
  #[208,209,210,211,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,59,0,0,0,0,0,0,0,0,64,58,59,0,0,0,0,0,0,0,0,23,0],
  #[212,209,210,211,0,59,59,59,59,60,61,61,61,62,63,0,59,59,59,59,60,61,61,61,59,59,0,0,0,0,0,0,0,64,58,59,59,0,0,0,0,0,0,0,23,0],
  #[212,209,210,211,0,0,59,59,59,60,61,61,61,62,63,0,0,59,59,59,60,61,61,61,59,59,59,0,0,0,0,0,0,64,58,59,59,59,0,0,0,0,0,0,23,0],
  #[212,209,210,211,0,0,0,59,59,60,61,61,61,62,63,0,0,0,59,59,60,61,61,61,59,59,59,59,0,0,0,0,0,64,58,59,59,59,59,0,0,0,0,0,23,0],
  #[212,209,210,211,0,0,0,0,59,60,61,61,61,62,63,0,0,0,0,59,60,61,61,61,59,59,59,59,65,0,0,0,0,64,58,59,59,59,59,65,0,0,0,0,23,0],
  #[213,214,215,211,0,0,0,0,0,60,61,61,61,62,63,0,0,0,0,0,60,61,61,61,59,59,59,59,65,61,0,0,0,64,58,59,59,59,59,65,61,0,0,0,23,0],
  #[213,209,210,211,0,0,0,0,0,0,61,61,61,62,63,0,0,0,0,0,0,61,61,61,59,59,59,59,65,61,61,0,0,64,58,59,59,59,59,65,61,61,0,0,23,0],
  #[213,209,210,211,0,0,0,0,0,0,0,61,61,62,63,0,0,0,0,0,0,0,61,61,59,59,59,59,65,61,61,61,0,64,58,59,59,59,59,65,61,61,61,0,23,0],
  #[213,209,210,211,0,0,0,0,0,0,0,0,61,61,63,0,0,0,0,0,0,0,0,61,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,23,0],
  #[213,209,210,211,0,0,0,0,0,0,0,0,0,61,63,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,23,0],
  #[0,0,210,216,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,0,0],
  #[212,209,210,211,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,59,0,0,0,0,0,0,0,0,64,58,59,0,0,0,0,0,0,0,0,23,0],
  #[212,214,215,211,0,0,0,0,59,60,61,61,61,62,63,0,0,0,0,59,60,61,61,61,59,59,59,59,65,0,0,0,0,64,58,59,59,59,59,65,0,0,0,0,23,0],
  #[213,209,210,211,0,0,0,0,0,60,61,61,61,62,63,0,0,0,0,0,60,61,61,61,59,59,59,59,65,61,0,0,0,64,58,59,59,59,59,65,61,0,0,0,23,0],
  #[213,209,210,211,0,0,0,0,0,0,0,61,61,61,63,0,0,0,0,0,0,0,61,61,59,59,59,59,65,61,61,61,0,64,58,59,59,59,59,65,61,61,61,0,23,0],
  #[212,209,0,0,58,59,59,59,59,60,61,61,61,61,63,58,59,59,59,59,60,61,61,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[208,209,210,211,58,59,59,59,59,60,61,61,61,62,63,58,59,59,59,59,60,61,61,61,0,0,0,0,0,0,0,0,0,64,58,0,0,0,0,0,0,0,0,0,23,0],
  #[213,209,210,211,0,0,0,0,0,0,0,0,0,61,63,0,0,0,0,0,0,0,0,0,59,59,59,59,65,61,61,61,61,64,58,59,59,59,59,65,61,61,61,61,0,0],
  #[2,29,30,31,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,98,0,0,0,0,0,0,0,0,109,110,98,0,0,0,0,0,0,0,0,23,0],
  #[46,29,30,31,0,99,100,101,102,103,104,105,106,107,108,0,99,100,101,102,103,104,105,106,98,99,0,0,0,0,0,0,0,109,110,98,99,0,0,0,0,0,0,0,23,0],
  #[46,29,30,31,0,0,100,101,102,103,104,105,106,107,108,0,0,100,101,102,103,104,105,106,98,99,100,0,0,0,0,0,0,109,110,98,99,100,0,0,0,0,0,0,23,0],
  #[46,29,30,31,0,0,0,101,102,103,104,105,106,107,108,0,0,0,101,102,103,104,105,106,98,99,100,101,0,0,0,0,0,109,110,98,99,100,101,0,0,0,0,0,23,0],
  #[46,29,30,31,0,0,0,0,102,103,104,105,106,107,108,0,0,0,0,102,103,104,105,106,98,99,100,101,102,0,0,0,0,109,110,98,99,100,101,102,0,0,0,0,23,0],
  #[48,3,4,31,0,0,0,0,0,103,104,105,106,107,108,0,0,0,0,0,103,104,105,106,98,99,100,101,102,103,0,0,0,109,110,98,99,100,101,102,103,0,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,104,105,106,107,108,0,0,0,0,0,0,104,105,106,98,99,100,101,102,103,104,0,0,109,110,98,99,100,101,102,103,104,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,105,106,107,108,0,0,0,0,0,0,0,105,106,98,99,100,101,102,103,104,115,0,109,110,98,99,100,101,102,103,104,115,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,0,106,116,108,0,0,0,0,0,0,0,0,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,0,0,116,108,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[0,0,30,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,0,0],
  #[46,29,30,31,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,98,0,0,0,0,0,0,0,0,109,110,98,0,0,0,0,0,0,0,0,23,0],
  #[46,3,4,31,0,0,0,0,102,103,104,105,106,107,108,0,0,0,0,102,103,104,105,106,98,99,100,101,102,0,0,0,0,109,110,98,99,100,101,102,0,0,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,103,104,105,106,107,108,0,0,0,0,0,103,104,105,106,98,99,100,101,102,103,0,0,0,109,110,98,99,100,101,102,103,0,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,105,106,116,108,0,0,0,0,0,0,0,105,106,98,99,100,101,102,103,104,115,0,109,110,98,99,100,101,102,103,104,115,0,23,0],
  #[46,29,0,0,98,99,100,101,102,103,104,105,106,116,108,98,99,100,101,102,103,104,105,106,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,23,0],
  #[2,29,30,31,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,0,0,0,0,0,0,0,0,0,109,110,0,0,0,0,0,0,0,0,0,23,0],
  #[48,29,30,31,0,0,0,0,0,0,0,0,0,116,108,0,0,0,0,0,0,0,0,0,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,0,0],
  #[24,25,26,27,98,99,100,101,102,103,104,105,106,116,108,98,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,23],
  #[24,25,26,27,0,99,100,101,102,103,104,105,106,116,108,0,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[24,25,26,27,98,99,100,101,102,103,104,105,106,116,108,98,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,0,109,110,98,99,100,101,102,103,104,115,0,23,0],
  #[24,25,26,27,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[24,25,26,27,98,99,100,101,102,103,104,105,106,116,108,98,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,0],
  #[24,25,26,27,98,99,100,101,102,103,104,105,106,116,108,98,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,0,0],
  #[24,25,26,27,0,99,100,101,102,103,104,105,106,116,108,0,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,23],
  #[24,25,26,27,98,99,100,101,102,103,104,105,106,116,108,98,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,0,109,110,98,99,100,101,102,103,104,115,0,23,23],
  #[24,25,26,27,98,99,100,101,102,103,104,105,106,107,108,98,99,100,101,102,103,104,105,106,98,99,100,101,102,103,104,115,106,109,110,98,99,100,101,102,103,104,115,106,23,23]]

def rawTableH : Array (Array Nat) := #[
  #[2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4],
  #[5,5,5,5,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4],
  #[2,2,2,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,4],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[7,7,7,7,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4],
  #[8,8,8,8,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,4],
  #[10,10,10,10,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,4,4],
  #[11,11,11,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4],
  #[8,8,8,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4],
  #[0,0,0,0,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,4,4],
  #[13,13,13,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4,4],
  #[14,14,14,14,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,4,4],
  #[10,10,10,10,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,16,4,4],
  #[0,0,0,0,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,17,4,4],
  #[0,0,0,0,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,4],
  #[18,18,18,18,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,4],
  #[19,19,19,19,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,4,4],
  #[5,5,5,5,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,4,4],
  #[0,0,0,0,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,21,4,4],
  #[22,22,22,22,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,4,4],
  #[2,2,2,2,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,4,4],
  #[5,5,5,5,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,15,4,4]]

def rawStep (table : Array (Array Nat)) (q a : Nat) : Nat :=
  if q = 0 then 0 else
    let row := (table[q - 1]?).getD #[]
    (row[a]?).getD 0

def rawRun (table : Array (Array Nat)) : Nat → List Nat → Nat
  | q, [] => q
  | q, a :: xs => rawRun table (rawStep table q a) xs

def rawMap (table : Array (Array Nat)) (xs : List Nat) : List Nat :=
  (List.range table.size).map (fun q => rawRun table (q + 1) xs)

theorem raw_D_transform_equal : rawMap rawTableD leftCodes = rawMap rawTableD rightCodes := by decide
theorem raw_H_transform_equal : rawMap rawTableH leftCodes = rawMap rawTableH rightCodes := by decide

theorem proper_terminal_badge :
    rawRun rawTableD 1 (leftCodes ++ [44]) = 23 ∧
    rawRun rawTableD 1 (rightCodes ++ [44]) = 23 ∧
    rawRun rawTableH 1 (leftCodes ++ [44]) = 4 ∧
    rawRun rawTableH 1 (rightCodes ++ [44]) = 4 := by decide

def CurrentObserverEquivalent (xs ys : List Nat) (badgeX badgeY : Nat) : Prop :=
  badgeX = badgeY ∧
  rawMap rawTableD xs = rawMap rawTableD ys ∧
  rawMap rawTableH xs = rawMap rawTableH ys ∧
  (∀ k, k ≤ 2 → ∀ v, CausalViewBound k v → ∀ z,
    CausalTrace k (xs.map portCode) v z ↔ CausalTrace k (ys.map portCode) v z) ∧
  xs.length = ys.length ∧
  ((xs.map portCode).map State.overflow).sum = ((ys.map portCode).map State.overflow).sum ∧
  xs.take 18 = ys.take 18 ∧ xs.getLast? = ys.getLast?

theorem current_observer_equal :
    CurrentObserverEquivalent leftCodes rightCodes 44 44 := by
  refine ⟨rfl,raw_D_transform_equal,raw_H_transform_equal,
    complete_causal_relations_equal,?_,?_,?_,?_⟩
  · decide
  · decide
  · decide
  · decide

theorem left_input_depth_two :
    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) := by
  exact (complete_causal_relations_equal 2 (by decide) (.full [] none)
    (by simp [CausalViewBound,DigitBound,CenterBound]) (.truncated [9,5])).mpr right_input_depth_two

def HasSameTwoLowScans (ps : List State) : Prop :=
  ∃ rs ts a b xs,
    Scan (.center none) ps (.pair a) rs ∧
    Scan (.center none) rs (.pair b) ts ∧
    a ≤ 9 ∧ b ≤ 9 ∧ (∀ x ∈ xs, x ≤ 9) ∧
    CausalTrace 2 ts (.full [] none) (.truncated xs)

theorem right_has_same_two_low_scans : HasSameTwoLowScans rightPorts := by
  refine ⟨middlePorts,targetPorts,9,5,[2,0],right_first_scan,right_second_scan,
    by decide,by decide,low_suffix_digits.2,right_target_depth_two⟩

theorem left_lacks_same_two_low_scans : ¬ HasSameTwoLowScans leftPorts := by
  rintro ⟨rs,ts,a,b,xs,h1,h2,_,_,_,h3⟩
  exact left_has_no_same_macro h1 h2 h3

/-- The displayed equal observer values fail to determine this exact
SAME-trace successor property. This is not a safety, high-closure, low-exit,
or original196 counterexample. -/
theorem current_observer_loses_same_successor_correlation :
    CurrentObserverEquivalent leftCodes rightCodes 44 44 ∧
    (∃ ini ps, initStack ini ∧ Column ini 7 ps 9 ∧
      Scan (.center (some 18)) ps (.pair 2) leftPorts) ∧
    CausalTrace 2 leftPorts (.full [] none) (.truncated [9,5]) ∧
    CausalTrace 2 rightPorts (.full [] none) (.truncated [9,5]) ∧
    ¬ HasSameTwoLowScans leftPorts ∧ HasSameTwoLowScans rightPorts :=
  ⟨current_observer_equal,initialized_representative,left_input_depth_two,
    right_input_depth_two,left_lacks_same_two_low_scans,right_has_same_two_low_scans⟩

#print axioms complete_causal_relations_equal
#print axioms raw_D_transform_equal
#print axioms raw_H_transform_equal
#print axioms proper_terminal_badge
#print axioms current_observer_equal
#print axioms left_input_depth_two
#print axioms right_has_same_two_low_scans
#print axioms left_lacks_same_two_low_scans
#print axioms current_observer_loses_same_successor_correlation

end Fusion196.VerticalStack.PrebadgeMacroCorrelation
