import P196.UniformCapPrefixGraph.Data
import Init.Data.List.Nat.Range
import Init.Data.List.Lemmas
import Init.Data.Nat.Bitwise.Basic

namespace N76UniformCapPrefixGraph
namespace Six
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def RowEdge (source target a b y z : Nat) : Prop :=
  (0<rowRank source a b → rowIncoming source a b=false →
    0<rowRank target y z ∧ rowRank target y z<rowRank source a b) ∧
  (0<rowRank target y z → rowIncoming target y z=true →
    0<rowRank source a b ∧ rowRank source a b<rowRank target y z)

/-- Use the proven division formula during Boolean certificate reduction. -/
def rowCodeDiv (row a b : Nat) : Nat :=
  ((packedRows.getD row 0) / 2^(5*(a+19*b)))%32

theorem rowCode_eq_div (row a b : Nat) : rowCode row a b=rowCodeDiv row a b := by
  unfold rowCode rowCodeDiv
  rw [Nat.shiftRight_eq_div_pow]

def RowEdgeDiv (source target a b y z : Nat) : Prop :=
  (0<rowCodeDiv source a b/2 → decide (rowCodeDiv source a b%2=1)=false →
    0<rowCodeDiv target y z/2 ∧ rowCodeDiv target y z/2<rowCodeDiv source a b/2) ∧
  (0<rowCodeDiv target y z/2 → decide (rowCodeDiv target y z%2=1)=true →
    0<rowCodeDiv source a b/2 ∧ rowCodeDiv source a b/2<rowCodeDiv target y z/2)

instance (source target a b y z : Nat) : Decidable (RowEdgeDiv source target a b y z) := by
  unfold RowEdgeDiv
  infer_instance

theorem rowEdge_iff_div (source target a b y z : Nat) :
    RowEdge source target a b y z ↔ RowEdgeDiv source target a b y z := by
  unfold RowEdge RowEdgeDiv rowRank rowIncoming
  simp only [rowCode_eq_div]

instance (source target a b y z : Nat) : Decidable (RowEdge source target a b y z) :=
  match inferInstanceAs (Decidable (RowEdgeDiv source target a b y z)) with
  | isTrue h => isTrue ((rowEdge_iff_div source target a b y z).mpr h)
  | isFalse h => isFalse (fun hp => h ((rowEdge_iff_div source target a b y z).mp hp))

def KindStep (k : Kind) (a b e beta : Nat) : Prop :=
  match localStep k.high k.moving k.value a b e beta with
  | none => True
  | some (y,z) => RowEdge k.source k.target a b y z

instance (k : Kind) (a b e beta : Nat) : Decidable (KindStep k a b e beta) := by
  unfold KindStep
  cases localStep k.high k.moving k.value a b e beta with
  | none => infer_instance
  | some yz => cases yz; infer_instance

def KindChecked (k : Kind) : Prop :=
  ∀ (a b : Fin 19) (e : Fin (if k.moving then 19 else 1)) (beta : Fin 2),
    KindStep k a b e beta

/-- A bounded Boolean evaluator avoids constructing a universal Decidable proof. -/
def kindCheckB (k : Kind) : Bool :=
  (List.range 19).all fun a =>
    (List.range 19).all fun b =>
      (List.range (if k.moving then 19 else 1)).all fun e =>
        (List.range 2).all fun beta => decide (KindStep k a b e beta)

theorem kindCheckB_sound (k : Kind) (h : kindCheckB k=true) : KindChecked k := by
  unfold kindCheckB at h
  intro a b e beta
  have ha := List.all_eq_true.mp h a.val (List.mem_range.mpr a.isLt)
  have hb := List.all_eq_true.mp ha b.val (List.mem_range.mpr b.isLt)
  have he := List.all_eq_true.mp hb e.val (List.mem_range.mpr e.isLt)
  have hc := List.all_eq_true.mp he beta.val (List.mem_range.mpr beta.isLt)
  exact of_decide_eq_true hc

def kindBlockB (start count : Nat) : Bool :=
  (List.range count).all fun k => kindCheckB (kindAt (start+k))

theorem kindBlockB_sound (start count : Nat) (h : kindBlockB start count=true) :
    ∀ k : Fin count, KindChecked (kindAt (start+k.val)) := by
  unfold kindBlockB at h
  intro k
  apply kindCheckB_sound
  exact List.all_eq_true.mp h k.val (List.mem_range.mpr k.isLt)

def PhaseChecked (r : Fin 2) (t : Fin 228) : Prop :=
  kindIndex r t<175 ∧
  kindAt (kindIndex r t)=
    ⟨value r t,high t,moving t,rowIndex r t,rowIndex r (cycNext 228 (by decide) t)⟩

instance (r : Fin 2) (t : Fin 228) : Decidable (PhaseChecked r t) := by
  unfold PhaseChecked
  infer_instance

def phaseCheckB (r t : Nat) : Bool :=
  decide (PhaseChecked
    ⟨r%2,Nat.mod_lt _ (by decide)⟩
    ⟨t%228,Nat.mod_lt _ (by decide)⟩)

def phaseBlockB (start count : Nat) : Bool :=
  (List.range 2).all fun r =>
    (List.range count).all fun t => phaseCheckB r (start+t)

theorem phaseBlockB_sound (start count : Nat) (h : phaseBlockB start count=true)
    (r : Fin 2) (t : Fin 228) (hlo : start≤t.val) (hhi : t.val<start+count) :
    PhaseChecked r t := by
  unfold phaseBlockB at h
  have hr := List.all_eq_true.mp h r.val (List.mem_range.mpr r.isLt)
  have hi : t.val-start<count := by omega
  have ht := List.all_eq_true.mp hr (t.val-start) (List.mem_range.mpr hi)
  have heq : start+(t.val-start)=t.val := by omega
  rw [heq] at ht
  have hp : PhaseChecked
      ⟨r.val%2,Nat.mod_lt _ (by decide)⟩
      ⟨t.val%228,Nat.mod_lt _ (by decide)⟩ := of_decide_eq_true ht
  have hrr : (⟨r.val%2,Nat.mod_lt _ (by decide)⟩ : Fin 2)=r := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt r.isLt
  have htt : (⟨t.val%228,Nat.mod_lt _ (by decide)⟩ : Fin 228)=t := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt t.isLt
  rw [hrr,htt] at hp
  exact hp

#print axioms rowCode_eq_div
#print axioms rowEdge_iff_div
#print axioms kindCheckB_sound
#print axioms phaseBlockB_sound
end Six
end N76UniformCapPrefixGraph
