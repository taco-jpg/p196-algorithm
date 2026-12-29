import GreatestFinals
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
open Agent107.FoldedTransducer Agent107.FoldedDFA FinitePrefixCertificate Fusion196.Forward
open ProductTest
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {K : Nat}
def preRead (P : DFA K) (s : Fin (count K)) (a : PreCell K) : Bool :=
  read P s (.row a.1 a.2)
def moved (P : DFA K) (s : Fin (count K)) (q : Nat) (b : PreCell K) : Bool :=
  (nodes K).any fun u => match u with
    | .row i a => read P s u && decide (b ∈ preMove P (i,a) q)
    | _ => false
def maskStep (P : DFA K) (s : Fin (count K)) (q : Nat) : Fin (count K) :=
  index fun b => match b with
    | .row i a => moved P s q (i,a)
    | _ => false
def hasBadEnd (P : DFA K) (s : Fin (count K)) (c : Option Nat) : Bool :=
  (nodes K).any fun u => match u with
    | .row i a => read P s u && preFinal P (i,a) c
    | _ => false
def maskFilter (P : DFA K) : DFA (count K) where
  positive := Nat.succ_pos _
  step := maskStep P
  final s c := !(hasBadEnd P s c)
theorem maskStep_iff (P : DFA K) (s : Fin (count K)) (q : Nat) (b : PreCell K) :
    preRead P (maskStep P s q) b = true ↔ ∃ a, preRead P s a = true ∧ b ∈ preMove P a q := by
  simp only [preRead,maskStep,read_index,moved,List.any_eq_true]
  constructor
  · rintro ⟨u,_,hu⟩
    cases u with
    | row i a =>
      obtain ⟨hr,he⟩ := Bool.and_eq_true_iff.mp hu
      exact ⟨(i,a),hr,of_decide_eq_true he⟩
    | extra => contradiction
    | seven => contradiction
  · rintro ⟨⟨i,a⟩,hr,hm⟩
    exact ⟨.row i a,all_nodes _,Bool.and_eq_true_iff.mpr ⟨hr,decide_eq_true hm⟩⟩
theorem hasBadEnd_iff (P : DFA K) (s : Fin (count K)) (c : Option Nat) :
    hasBadEnd P s c = true ↔ ∃ a, preRead P s a = true ∧ preFinal P a c = true := by
  unfold hasBadEnd
  constructor
  · intro h
    obtain ⟨u,_,hu⟩ := List.any_eq_true.mp h
    cases u with
    | row i a => exact ⟨(i,a),Bool.and_eq_true_iff.mp hu⟩
    | extra => contradiction
    | seven => contradiction
  · rintro ⟨⟨i,a⟩,hr,hf⟩
    exact List.any_eq_true.mpr ⟨.row i a,all_nodes _,Bool.and_eq_true_iff.mpr ⟨hr,hf⟩⟩
theorem mask_reject (P : DFA K) (s : Fin (count K)) (xs : List Nat) (c : Option Nat) :
    (maskFilter P).final ((maskFilter P).run s xs) c = false ↔
      ∃ a, preRead P s a = true ∧ PreTail P a xs c := by
  induction xs generalizing s with
  | nil =>
    change (!(hasBadEnd P s c)) = false ↔ _
    exact (by cases hasBadEnd P s c <;> simp : (!(hasBadEnd P s c)) = false ↔ hasBadEnd P s c = true).trans
      (hasBadEnd_iff P s c)
  | cons q qs ih =>
    rw [DFA.run_cons,ih]
    change (∃ b, preRead P (maskStep P s q) b = true ∧ PreTail P b qs c) ↔ _
    simp only [maskStep_iff,PreTail]
    constructor
    · rintro ⟨b,⟨a,ha,hm⟩,hb⟩
      exact ⟨a,ha,b,hm,hb⟩
    · rintro ⟨a,ha,b,hm,hb⟩
      exact ⟨b,⟨a,ha,hm⟩,hb⟩
theorem preRead_init (P : DFA K) (a : PreCell K) :
    preRead P (maskFilter P).start a = true ↔ a = init P := by
  rcases a with ⟨i,a⟩
  simp only [preRead,maskFilter,DFA.start,read,if_pos rfl,if_true,decide_eq_true_eq,Node.row.injEq,init,Prod.mk.injEq]
theorem mask_reject_iff (P : DFA K) (w : Word) :
    ¬ (maskFilter P).accepts w ↔ ∃ v, Link w v ∧ ¬ P.accepts v := by
  have h := mask_reject P (maskFilter P).start w.pairs w.center
  simp only [preRead_init] at h
  change ¬ ((maskFilter P).final ((maskFilter P).run (maskFilter P).start w.pairs) w.center = true) ↔ _
  rw [show (¬ ((maskFilter P).final ((maskFilter P).run (maskFilter P).start w.pairs) w.center = true)) ↔
      (maskFilter P).final ((maskFilter P).run (maskFilter P).start w.pairs) w.center = false from Bool.eq_false_iff.symm,h]
  constructor
  · rintro ⟨a,rfl,ha⟩
    exact (preTail_init_iff P w).1 ha
  · intro hw
    exact ⟨_,rfl,(preTail_init_iff P w).2 hw⟩
theorem mask_accept_iff (P : DFA K) (w : Word) :
    (maskFilter P).accepts w ↔ ∀ v, Link w v → P.accepts v := by
  classical
  constructor
  · intro hw v hl
    apply Classical.byContradiction
    intro hn
    exact ((mask_reject_iff P w).2 ⟨v,hl,hn⟩) hw
  · intro hw
    apply Classical.byContradiction
    intro hn
    obtain ⟨v,hl,hv⟩ := (mask_reject_iff P w).1 hn
    exact hv (hw v hl)
theorem canonical_output_split (P : DFA K) (u w v z : Word)
    (hc : u.center = w.center) (hu : Link u v) (hw : Link w z)
    (hv : ¬ P.accepts v) (hz : P.accepts z) :
    (maskFilter P).run (maskFilter P).start u.pairs ≠ (maskFilter P).run (maskFilter P).start w.pairs := by
  have hneg := (mask_reject_iff P u).2 ⟨v,hu,hv⟩
  have hpos : (maskFilter P).accepts w := (mask_accept_iff P w).2
    (fun v' h' => (link_deterministic hw h') ▸ hz)
  intro he
  apply hneg
  change (maskFilter P).final ((maskFilter P).run (maskFilter P).start u.pairs) u.center = true
  rwa [he,hc]
#print axioms maskStep_iff
#print axioms hasBadEnd_iff
#print axioms mask_reject
#print axioms preRead_init
#print axioms mask_reject_iff
#print axioms mask_accept_iff
#print axioms canonical_output_split
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage
