import P196.W20ScalarT240.Terminal20TwelvePhase36FifteenForced
import P196.W20ScalarT240.PrefixTreeMembership

namespace W20ScalarT240.Terminal37N12FifteenTerminalProfile
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def label (d : Fin 5) : Nat := [6,7,8,9,11].getD d.val 0

def tree37 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node .empty [12,11,4,7,12,6] .empty)
  | 1 => (.node .empty [12,11,4,7,12,7] .empty)
  | 2 => (.node .empty [12,11,4,7,12,8] .empty)
  | 3 => (.node .empty [12,11,4,7,12,9] .empty)
  | 4 => (.node .empty [12,11,4,7,12,11] .empty)
  | _ => .empty
def at37 (d : Fin 5) : List (List Nat) := members (tree37 d)

def tree38 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node .empty [6,3,9,15,4,13] .empty) [6,3,9,15,4,14] .empty)
  | 1 => (.node (.node .empty [6,3,9,15,4,15] .empty) [6,3,9,15,4,16] .empty)
  | 2 => (.node (.node .empty [6,3,9,15,4,17] .empty) [6,3,9,15,4,18] .empty)
  | 3 => (.node (.node .empty [6,3,9,15,4,9] .empty) [6,3,9,15,5,0] .empty)
  | 4 => (.node (.node .empty [6,3,9,15,5,3] .empty) [6,3,9,15,5,4] .empty)
  | _ => .empty
def at38 (d : Fin 5) : List (List Nat) := members (tree38 d)

def tree39 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node .empty [10,9,13,5,10,8] .empty) [10,9,13,5,10,9] .empty)
  | 1 => (.node (.node .empty [10,9,13,5,10,10] .empty) [10,9,13,5,10,11] .empty)
  | 2 => (.node (.node .empty [10,9,13,5,10,12] .empty) [10,9,13,5,10,13] .empty)
  | 3 => (.node (.node .empty [10,9,13,5,10,13] .empty) [10,9,13,5,10,14] (.node .empty [10,9,13,5,11,5] .empty))
  | 4 => (.node (.node .empty [10,9,13,5,11,8] .empty) [10,9,13,5,11,9] .empty)
  | _ => .empty
def at39 (d : Fin 5) : List (List Nat) := members (tree39 d)

def tree40 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node .empty [2,0,7,12,0,9] .empty) [2,0,7,12,0,17] .empty) [2,0,7,12,0,18] (.node .empty [2,0,7,12,1,0] .empty))
  | 1 => (.node (.node (.node .empty [2,0,7,12,1,1] .empty) [2,0,7,12,1,2] .empty) [2,0,7,12,1,3] (.node .empty [2,0,7,12,1,4] .empty))
  | 2 => (.node (.node (.node .empty [2,0,7,12,1,5] .empty) [2,0,7,12,1,6] .empty) [2,0,7,12,1,7] (.node .empty [2,0,7,12,1,8] .empty))
  | 3 => (.node (.node (.node .empty [2,0,7,12,1,7] .empty) [2,0,7,12,1,8] (.node .empty [2,0,7,12,1,9] .empty)) [2,0,7,12,1,10] (.node (.node .empty [2,0,7,12,2,11] .empty) [2,0,7,12,2,12] .empty))
  | 4 => (.node (.node (.node .empty [2,0,7,12,2,9] .empty) [2,0,7,12,2,17] .empty) [2,0,7,12,2,18] (.node .empty [2,0,7,12,3,0] .empty))
  | _ => .empty
def at40 (d : Fin 5) : List (List Nat) := members (tree40 d)

def tree41 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node .empty [2,7,10,3,8] .empty) [2,7,10,3,9] .empty) [2,7,10,3,10] (.node .empty [2,7,10,4,1] .empty))
  | 1 => (.node (.node (.node .empty [2,7,10,4,2] .empty) [2,7,10,4,3] .empty) [2,7,10,4,4] (.node .empty [2,7,10,4,5] .empty))
  | 2 => (.node (.node (.node .empty [2,7,10,4,6] .empty) [2,7,10,4,7] .empty) [2,7,10,4,8] (.node .empty [2,7,10,4,9] .empty))
  | 3 => (.node (.node (.node .empty [2,7,10,4,2] .empty) [2,7,10,4,8] (.node .empty [2,7,10,4,9] .empty)) [2,7,10,4,10] (.node (.node .empty [2,7,10,4,11] .empty) [2,7,10,5,4] (.node .empty [2,7,10,5,5] .empty)))
  | 4 => (.node (.node (.node .empty [2,7,10,5,10] .empty) [2,7,10,5,11] .empty) [2,7,10,5,12] (.node .empty [2,7,10,6,3] .empty))
  | _ => .empty
def at41 (d : Fin 5) : List (List Nat) := members (tree41 d)

def tree42 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [4,15,0,7,16] .empty) [4,15,0,7,17] .empty) [4,15,0,7,18] (.node .empty [4,15,0,8,0] .empty)) [4,15,0,8,1] (.node (.node .empty [4,15,0,8,9] .empty) [4,15,0,9,2] (.node .empty [4,15,0,9,3] .empty)))
  | 1 => (.node (.node (.node (.node .empty [4,15,0,9,4] .empty) [4,15,0,9,5] .empty) [4,15,0,9,6] (.node .empty [4,15,0,9,7] .empty)) [4,15,0,9,8] (.node (.node .empty [4,15,0,9,9] .empty) [4,15,0,9,10] (.node .empty [4,15,0,9,11] .empty)))
  | 2 => (.node (.node (.node (.node .empty [4,15,0,9,12] .empty) [4,15,0,9,13] .empty) [4,15,0,9,14] (.node .empty [4,15,0,9,15] .empty)) [4,15,0,9,16] (.node (.node .empty [4,15,0,9,17] .empty) [4,15,0,9,18] (.node .empty [4,15,0,10,9] .empty)))
  | 3 => (.node (.node (.node (.node .empty [4,15,0,9,4] .empty) [4,15,0,9,5] (.node .empty [4,15,0,9,16] .empty)) [4,15,0,9,17] (.node (.node .empty [4,15,0,9,18] .empty) [4,15,0,10,0] (.node .empty [4,15,0,10,1] .empty))) [4,15,0,10,2] (.node (.node (.node .empty [4,15,0,10,3] .empty) [4,15,0,10,9] (.node .empty [4,15,0,11,8] .empty)) [4,15,0,11,9] (.node (.node .empty [4,15,0,11,10] .empty) [4,15,0,11,11] .empty)))
  | 4 => (.node (.node (.node (.node .empty [4,15,0,12,0] .empty) [4,15,0,12,1] .empty) [4,15,0,12,2] (.node .empty [4,15,0,12,3] .empty)) [4,15,0,12,4] (.node (.node .empty [4,15,0,12,5] .empty) [4,15,0,13,6] (.node .empty [4,15,0,13,7] .empty)))
  | _ => .empty
def at42 (d : Fin 5) : List (List Nat) := members (tree42 d)

def tree43 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node .empty [11,10,6,7,14] .empty) [11,10,6,7,15] .empty) [11,10,6,7,16] (.node .empty [11,10,6,8,8] .empty)) [11,10,6,8,9] (.node (.node (.node .empty [11,10,6,8,17] .empty) [11,10,6,8,18] .empty) [11,10,6,9,11] (.node .empty [11,10,6,9,12] .empty)))
  | 1 => (.node (.node (.node (.node .empty [11,10,6,9,13] .empty) [11,10,6,9,14] .empty) [11,10,6,9,15] (.node .empty [11,10,6,9,16] .empty)) [11,10,6,9,17] (.node (.node (.node .empty [11,10,6,9,18] .empty) [11,10,6,10,0] .empty) [11,10,6,10,1] (.node .empty [11,10,6,10,9] .empty)))
  | 2 => (.node (.node (.node (.node .empty [11,10,6,1,0] .empty) [11,10,6,1,1] .empty) [11,10,6,10,2] (.node .empty [11,10,6,10,3] .empty)) [11,10,6,10,4] (.node (.node (.node .empty [11,10,6,10,5] .empty) [11,10,6,10,6] .empty) [11,10,6,10,7] (.node .empty [11,10,6,10,8] .empty)))
  | 3 => (.node (.node (.node (.node .empty [11,10,6,1,0] .empty) [11,10,6,1,1] (.node .empty [11,10,6,1,2] .empty)) [11,10,6,1,3] (.node (.node .empty [11,10,6,1,4] .empty) [11,10,6,2,1] (.node .empty [11,10,6,2,2] .empty))) [11,10,6,2,3] (.node (.node (.node .empty [11,10,6,2,4] .empty) [11,10,6,2,10] (.node .empty [11,10,6,9,13] .empty)) [11,10,6,9,14] (.node (.node .empty [11,10,6,10,6] .empty) [11,10,6,10,7] (.node .empty [11,10,6,10,8] .empty))))
  | 4 => (.node (.node (.node (.node .empty [11,10,6,3,3] .empty) [11,10,6,3,4] .empty) [11,10,6,3,5] (.node .empty [11,10,6,3,6] .empty)) [11,10,6,3,7] (.node (.node .empty [11,10,6,3,8] .empty) [11,10,6,4,10] (.node .empty [11,10,6,4,11] .empty)))
  | _ => .empty
def at43 (d : Fin 5) : List (List Nat) := members (tree43 d)

def tree44 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node (.node .empty [3,1,13,15,8] .empty) [3,1,13,15,9] .empty) [3,1,13,15,10] (.node .empty [3,1,13,15,11] .empty)) [3,1,13,15,12] (.node (.node (.node .empty [3,1,13,15,13] .empty) [3,1,13,16,16] .empty) [3,1,13,16,17] (.node .empty [3,1,13,16,18] .empty))) [3,1,13,17,9] (.node (.node (.node (.node .empty [3,1,13,17,14] .empty) [3,1,13,17,15] .empty) [3,1,13,17,16] (.node .empty [3,1,13,17,17] .empty)) [3,1,14,9,2] (.node (.node .empty [3,1,14,9,3] .empty) [3,1,14,9,4] (.node .empty [3,1,14,9,5] .empty))))
  | 1 => (.node (.node (.node (.node (.node .empty [3,1,14,0,1] .empty) [3,1,14,0,2] .empty) [3,1,14,0,3] (.node .empty [3,1,14,0,4] .empty)) [3,1,14,0,9] (.node (.node (.node .empty [3,1,14,1,0] .empty) [3,1,14,9,6] .empty) [3,1,14,9,7] (.node .empty [3,1,14,9,8] .empty))) [3,1,14,9,9] (.node (.node (.node (.node .empty [3,1,14,9,10] .empty) [3,1,14,9,11] .empty) [3,1,14,9,12] (.node .empty [3,1,14,9,13] .empty)) [3,1,14,9,14] (.node (.node .empty [3,1,14,9,15] .empty) [3,1,14,9,16] (.node .empty [3,1,14,9,17] .empty))))
  | 2 => (.node (.node (.node (.node (.node .empty [3,1,13,2,0] .empty) [3,1,13,2,1] .empty) [3,1,13,2,2] (.node .empty [3,1,13,2,3] .empty)) [3,1,14,0,5] (.node (.node (.node .empty [3,1,14,0,6] .empty) [3,1,14,0,7] .empty) [3,1,14,0,8] (.node .empty [3,1,14,0,9] .empty))) [3,1,14,0,10] (.node (.node (.node (.node .empty [3,1,14,0,11] .empty) [3,1,14,0,12] .empty) [3,1,14,0,13] (.node .empty [3,1,14,0,14] .empty)) [3,1,14,0,15] (.node (.node .empty [3,1,14,0,16] .empty) [3,1,14,0,17] (.node .empty [3,1,14,0,18] .empty))))
  | 3 => (.node (.node (.node (.node (.node .empty [3,1,13,2,0] .empty) [3,1,13,2,1] (.node .empty [3,1,13,2,2] .empty)) [3,1,13,2,3] (.node (.node .empty [3,1,13,2,4] .empty) [3,1,13,2,5] (.node .empty [3,1,13,2,6] .empty))) [3,1,13,2,7] (.node (.node (.node .empty [3,1,13,2,8] .empty) [3,1,13,2,9] (.node .empty [3,1,13,4,2] .empty)) [3,1,13,4,3] (.node (.node .empty [3,1,13,4,4] .empty) [3,1,13,4,5] (.node .empty [3,1,13,4,6] .empty)))) [3,1,13,4,7] (.node (.node (.node (.node .empty [3,1,13,4,8] .empty) [3,1,13,4,9] (.node .empty [3,1,13,5,0] .empty)) [3,1,13,5,1] (.node (.node .empty [3,1,14,0,13] .empty) [3,1,14,0,14] (.node .empty [3,1,14,0,15] .empty))) [3,1,14,0,16] (.node (.node (.node .empty [3,1,14,0,17] .empty) [3,1,14,0,18] (.node .empty [3,1,14,9,6] .empty)) [3,1,14,9,7] (.node (.node .empty [3,1,14,9,8] .empty) [3,1,14,9,9] .empty))))
  | 4 => (.node (.node (.node (.node (.node .empty [3,1,13,6,6] .empty) [3,1,13,6,7] .empty) [3,1,13,6,8] (.node .empty [3,1,13,6,9] .empty)) [3,1,13,6,10] (.node (.node .empty [3,1,13,6,11] .empty) [3,1,13,6,12] (.node .empty [3,1,13,6,13] .empty))) [3,1,13,6,14] (.node (.node (.node .empty [3,1,13,6,15] .empty) [3,1,13,6,16] (.node .empty [3,1,13,6,17] .empty)) [3,1,13,9,0] (.node (.node .empty [3,1,13,9,1] .empty) [3,1,13,9,2] (.node .empty [3,1,13,9,3] .empty))))
  | _ => .empty
def at44 (d : Fin 5) : List (List Nat) := members (tree44 d)

def tree45 (d : Fin 5) : PrefixTree :=
  match d.val with
  | 0 => (.node (.node (.node (.node (.node .empty [4,5,10,5] .empty) [4,5,10,6] .empty) [4,5,10,7] (.node (.node .empty [4,5,10,8] .empty) [4,5,10,9] .empty)) [4,5,10,10] (.node (.node (.node .empty [4,5,10,14] .empty) [4,5,11,14] .empty) [4,5,11,15] (.node .empty [4,5,11,16] .empty))) [4,5,12,7] (.node (.node (.node (.node .empty [4,5,12,8] .empty) [4,5,12,13] .empty) [4,5,12,14] (.node .empty [4,5,12,15] .empty)) [4,5,12,16] (.node (.node (.node .empty [4,6,4,12] .empty) [4,6,4,13] .empty) [4,6,4,14] (.node .empty [4,6,4,15] .empty))))
  | 1 => (.node (.node (.node (.node (.node .empty [4,6,4,9] .empty) [4,6,4,16] .empty) [4,6,4,17] (.node .empty [4,6,4,18] .empty)) [4,6,5,0] (.node (.node .empty [4,6,5,1] .empty) [4,6,5,2] (.node .empty [4,6,5,3] .empty))) [4,6,5,4] (.node (.node (.node .empty [4,6,5,5] .empty) [4,6,5,6] (.node .empty [4,6,5,7] .empty)) [4,6,5,8] (.node (.node .empty [4,6,5,9] .empty) [4,6,5,10] (.node .empty [4,6,6,1] .empty))))
  | 2 => (.node (.node (.node (.node .empty [4,5,6,2] .empty) [4,5,6,3] (.node .empty [4,5,6,4] .empty)) [4,5,6,5] (.node (.node .empty [4,6,5,1] .empty) [4,6,5,2] (.node .empty [4,6,5,3] .empty))) [4,6,5,4] (.node (.node (.node .empty [4,6,5,5] .empty) [4,6,5,6] (.node .empty [4,6,5,7] .empty)) [4,6,5,8] (.node (.node .empty [4,6,5,9] .empty) [4,6,5,10] .empty)))
  | 3 => (.node (.node (.node (.node (.node (.node .empty [4,5,6,2] .empty) [4,5,6,3] .empty) [4,5,6,4] (.node .empty [4,5,6,5] .empty)) [4,5,6,6] (.node (.node .empty [4,5,6,7] .empty) [4,5,6,8] (.node .empty [4,5,6,9] .empty))) [4,5,6,10] (.node (.node (.node .empty [4,5,6,11] .empty) [4,5,6,12] (.node .empty [4,5,8,6] .empty)) [4,5,8,7] (.node (.node .empty [4,5,8,8] .empty) [4,5,8,9] (.node .empty [4,5,8,10] .empty)))) [4,5,8,11] (.node (.node (.node (.node (.node .empty [4,5,8,12] .empty) [4,5,8,13] .empty) [4,5,8,14] (.node .empty [4,5,9,5] .empty)) [4,5,9,6] (.node (.node .empty [4,6,4,9] .empty) [4,6,4,16] (.node .empty [4,6,4,17] .empty))) [4,6,4,18] (.node (.node (.node .empty [4,6,5,0] .empty) [4,6,5,4] (.node .empty [4,6,5,5] .empty)) [4,6,5,6] (.node (.node .empty [4,6,5,7] .empty) [4,6,5,8] (.node .empty [4,6,5,9] .empty)))))
  | 4 => (.node (.node (.node (.node .empty [4,5,3,10] .empty) [4,5,3,11] (.node .empty [4,5,3,12] .empty)) [4,5,3,13] (.node (.node .empty [4,5,10,7] .empty) [4,5,10,8] (.node .empty [4,5,10,9] .empty))) [4,5,10,10] (.node (.node (.node .empty [4,5,10,11] .empty) [4,5,10,12] (.node .empty [4,5,10,13] .empty)) [4,5,10,14] (.node (.node .empty [4,5,10,15] .empty) [4,5,10,16] .empty)))
  | _ => .empty
def at45 (d : Fin 5) : List (List Nat) := members (tree45 d)

theorem seedCover : ∀ d : Fin 5, contains [12,11,4,7,12,label d] (tree37 d)=true := by
  decide +kernel

theorem offsetCover : ∀ T : Fin 19, T.val∈[0,1,2,3,5] → ∃ d : Fin 5, label d=T.val+6 := by
  intro T h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · exact ⟨0, by simp [label, h]⟩
  · exact ⟨1, by simp [label, h]⟩
  · exact ⟨2, by simp [label, h]⟩
  · exact ⟨3, by simp [label, h]⟩
  · exact ⟨4, by simp [label, h]⟩

theorem step37 : ∀ d : Fin 5, treeStepClaim 37 (at37 d) (tree38 d) (fun _ => true) := by
  unfold treeStepClaim
  decide +kernel

theorem step38 : ∀ d : Fin 5, treeStepClaim 38 (at38 d) (tree39 d) (fun _ => true) := by
  unfold treeStepClaim
  decide +kernel

theorem step39 : ∀ d : Fin 5, treeStepClaim 39 (at39 d) (tree40 d) (fun _ => true) := by
  unfold treeStepClaim
  decide +kernel

theorem step40 : ∀ d : Fin 5, treeStepClaim 40 (at40 d) (tree41 d) (fun _ => true) := by
  unfold treeStepClaim
  decide +kernel

theorem step41 : ∀ d : Fin 5, treeStepClaim 41 (at41 d) (tree42 d) (fun _ => true) := by
  unfold treeStepClaim
  decide +kernel

theorem step42 : ∀ d : Fin 5, treeStepClaim 42 (at42 d) (tree43 d) (fun _ => true) := by
  unfold treeStepClaim
  decide +kernel

theorem step43 : ∀ d : Fin 5, treeStepClaim 43 (at43 d) (tree44 d) (fun _ => true) := by
  unfold treeStepClaim
  decide +kernel

theorem step44 : ∀ d : Fin 5, treeStepClaim 44 (at44 d) (tree45 d) (fun _ => true) := by
  unfold treeStepClaim
  decide +kernel

theorem finalProfile : ∀ d : Fin 5,
    (at45 d).all (fun q => decide (q∈Terminal53.terminalDomain 45 →
      (label d=6 ∧ q∈[[4,5,10,9],[4,5,12,14]]) ∨
      (label d=11 ∧ q=[4,5,10,9])))=true := by
  decide +kernel

theorem caps_phase37_labeled_terminal_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw6 : 6≤width)
    (d : Fin 5)
    (h37 : (rows.getD (b+37) []).take 6=[12,11,4,7,12,label d]) :
    (label d=6 ∧ (rows.getD (b+45) []).take 4∈[[4,5,10,9],[4,5,12,14]]) ∨
    (label d=11 ∧ (rows.getD (b+45) []).take 4=[4,5,10,9]) := by
  have reach37 : (rows.getD (b+37) []).take 6∈at37 d := by
    rw [h37]
    exact contains_mem _ _ (seedCover d)
  have reach38 : (rows.getD (b+38) []).take 6∈at38 d := by
    exact caps_tree_forward_mem width rows hc b hb 37 (by decide)
      6 (by decide) (by omega) (at37 d) (tree38 d) (fun _ => true)
      reach37 (by rfl) (step37 d)
  have reach39 : (rows.getD (b+39) []).take 6∈at39 d := by
    exact caps_tree_forward_mem width rows hc b hb 38 (by decide)
      6 (by decide) (by omega) (at38 d) (tree39 d) (fun _ => true)
      reach38 (by rfl) (step38 d)
  have reach40 : (rows.getD (b+40) []).take 6∈at40 d := by
    exact caps_tree_forward_mem width rows hc b hb 39 (by decide)
      6 (by decide) (by omega) (at39 d) (tree40 d) (fun _ => true)
      reach39 (by rfl) (step39 d)
  have reach41 : (rows.getD (b+41) []).take 5∈at41 d := by
    exact caps_tree_forward_mem width rows hc b hb 40 (by decide)
      6 (by decide) (by omega) (at40 d) (tree41 d) (fun _ => true)
      reach40 (by rfl) (step40 d)
  have reach42 : (rows.getD (b+42) []).take 5∈at42 d := by
    exact caps_tree_forward_mem width rows hc b hb 41 (by decide)
      5 (by decide) (by omega) (at41 d) (tree42 d) (fun _ => true)
      reach41 (by rfl) (step41 d)
  have reach43 : (rows.getD (b+43) []).take 5∈at43 d := by
    exact caps_tree_forward_mem width rows hc b hb 42 (by decide)
      5 (by decide) (by omega) (at42 d) (tree43 d) (fun _ => true)
      reach42 (by rfl) (step42 d)
  have reach44 : (rows.getD (b+44) []).take 5∈at44 d := by
    exact caps_tree_forward_mem width rows hc b hb 43 (by decide)
      5 (by decide) (by omega) (at43 d) (tree44 d) (fun _ => true)
      reach43 (by rfl) (step43 d)
  have reach45 : (rows.getD (b+45) []).take 4∈at45 d := by
    exact caps_tree_forward_mem width rows hc b hb 44 (by decide)
      5 (by decide) (by omega) (at44 d) (tree45 d) (fun _ => true)
      reach44 (by rfl) (step44 d)
  have profile := of_decide_eq_true (List.all_eq_true.mp (finalProfile d) _ reach45)
  have terminal := Terminal53Caps.caps_offset_terminal_profile width rows hc b hb
    45 (by decide) (by decide)
  exact profile terminal

theorem caps_phase20_low_twelve_phase45_correlated_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw11 : 11≤width)
    (h20 : (rows.getD (b+20) []).take 4=[12,15,9,3])
    (hA : (rows.getD (b+20) []).getD 4 0=3)
    (hB : (rows.getD (b+20) []).getD 5 0=5 ∨
      (rows.getD (b+20) []).getD 5 0=14)
    (hC : (rows.getD (b+20) []).getD 6 0=2 ∨
      (rows.getD (b+20) []).getD 6 0=11)
    (hD : (rows.getD (b+20) []).getD 7 0=7 ∨
      (rows.getD (b+20) []).getD 7 0=16)
    (h18 : (rows.getD (b+18) []).take 4=[1,15,12,8])
    (hN : (rows.getD (b+20) []).getD 8 0=15)
    (h21 : (rows.getD (b+21) []).getD 8 0=12)
    (h27 : (rows.getD (b+27) []).getD 6 0≠10)
    (h36 : (rows.getD (b+36) []).getD 4 0=15) :
    ((rows.getD (b+36) []).getD 6 0=0 ∧
      (rows.getD (b+45) []).take 4∈[[4,5,10,9],[4,5,12,14]]) ∨
    ((rows.getD (b+36) []).getD 6 0=5 ∧
      (rows.getD (b+45) []).take 4=[4,5,10,9]) := by
  have prior := Terminal20TwelvePhase36FifteenForced.caps_phase20_low_twelve_phase36_fifteen_forced
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  rcases prior with ⟨_,_,_,_,_,_,hT,h37⟩
  let T := (rows.getD (b+36) []).getD 6 0
  change T∈[0,1,2,3,5] at hT
  have tb : T<19 := by
    have hh := hT
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hh
    omega
  obtain ⟨d,hd⟩ := offsetCover ⟨T,tb⟩ hT
  change label d=T+6 at hd
  have p37 : (rows.getD (b+37) []).take 6=[12,11,4,7,12,label d] := by
    rw [hd]
    exact h37
  have result := caps_phase37_labeled_terminal_profile width rows hc b hb (by omega) d p37
  rw [hd] at result
  rcases result with ⟨ht,h45⟩ | ⟨ht,h45⟩
  · exact Or.inl ⟨by change T=0; omega,h45⟩
  · exact Or.inr ⟨by change T=5; omega,h45⟩

#print axioms seedCover
#print axioms offsetCover
#print axioms step37
#print axioms step38
#print axioms step39
#print axioms step40
#print axioms step41
#print axioms step42
#print axioms step43
#print axioms step44
#print axioms finalProfile
#print axioms caps_phase37_labeled_terminal_profile
#print axioms caps_phase20_low_twelve_phase45_correlated_profile
end W20ScalarT240.Terminal37N12FifteenTerminalProfile
