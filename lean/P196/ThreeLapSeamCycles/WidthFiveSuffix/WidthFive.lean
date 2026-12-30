import P196.ThreeLapSeamCycles.ClosingRootSuffixes.RootSuffixThird
import P196.ThreeLapSeamCycles.ReturningRootPairs.OpeningHeads
import P196.SeamPeriod76.DeterministicSuccessor.WidthControl

/-!
Finite exclusion of original full-word width five. The executable step
checks the complete existing literal Accept predicate, including the exact
left and right borders. Cropping alone is never treated as acceptance.
The original First228 consumer retains all three independent roots and
the actual closing edge227->0.
-/
namespace N228WidthFiveSuffix
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76Construction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

instance (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (Q Z : List Nat) : Decidable (Accept f Q Z) := by
  unfold Accept bounded
  infer_instance

def crop (t : Nat) (Q : List Nat) : List Nat :=
  ((frameWindow (tableFrame t) Q).drop (tableFrame t).targetLeft.length).take Q.length

def step (t : Nat) (Q : List Nat) : Option (List Nat) :=
  if Accept (tableFrame t) Q (crop t Q) then some (crop t Q) else none

private theorem crop_of_accept (t : Nat) (ht : t<76) (Q Z : List Nat)
    (h : Accept (tableFrame t) Q Z) : crop t Q=Z := by
  have ho := (table_accept_iff_original t ht Q Z).mp h
  have hz : Z.length=Q.length := accepted_width_eq t (by omega) Q Z ho
  unfold crop
  rw [h.2.2.1,←hz]
  simp only [List.append_assoc,List.drop_left,List.take_left]

/-- Every actual accepted original edge follows the complete literal step. -/
theorem step_of_accept (t : Nat) (ht : t<76) (Q Z : List Nat)
    (h : Accept (tableFrame t) Q Z) : step t Q=some Z := by
  have hz := crop_of_accept t ht Q Z h
  simp only [step,hz,if_pos h]

def execute : Nat → Nat → List Nat → Option (List Nat)
  | _,0,Q => some Q
  | t,n+1,Q =>
    match step t Q with
    | none => none
    | some Z => execute (t+1) n Z

/-- No source width or free carry is assumed in this soundness implication. -/
theorem execute_follows (n : Nat) : ∀ (t : Nat), t+n≤76 →
    ∀ Q : Nat → List Nat,
    (∀ i, t≤i → i<t+n → Accept (tableFrame i) (Q i) (Q (i+1))) →
    execute t n (Q t)=some (Q (t+n)) := by
  induction n with
  | zero =>
    intro t ht Q he
    simp only [execute,Nat.add_zero]
  | succ n ih =>
    intro t ht Q he
    have hs := step_of_accept t (by omega) (Q t) (Q (t+1))
      (he t (by omega) (by omega))
    simp only [execute,hs]
    have hr := ih (t+1) (by omega) Q
      (fun i hi hi' => he i (by omega) (by omega))
    simpa only [Nat.add_assoc,Nat.add_comm 1 n] using hr

/-- All684 roots allowed by the accepted original head and three-cell
suffix necessities fail within the first eight literal edges. -/
theorem all_candidates_rejected :
    ∀ a∈([8,17,18] : List Nat), ∀ b : Fin 19,
    ∀ d∈([1,3,5,10,12,14] : List Nat),
    ∀ u∈([1,10] : List Nat),
    execute 0 8 [a,b.val,d,u,4]=none := by
  decide +kernel

private theorem two_coefficients (A : List Nat) (h : A.length=2) :
    ∃ a b, A=[a,b] := by
  cases A with
  | nil => simp at h
  | cons a A =>
    cases A with
    | nil => simp at h
    | cons b T =>
      have ht : T=[] := List.length_eq_zero.mp (by
        simp only [List.length_cons] at h
        omega)
      exact ⟨a,b,by rw [ht]⟩

/-- Original First228 has no five-cell root at any independent lap root.
The proof uses the real incoming closing edge through RootSuffixThird,
then checks the same outgoing physical word through its first eight edges. -/
theorem first228_no_width_five_root (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3)
    (hw : (Q (76*k.val)).length=5) : False := by
  have hk : 76*k.val<228 := by omega
  obtain ⟨A,d,u,hu,hd,hQ⟩ := N228ClosingTail.first228_root_third_last
    Q h k (by omega)
  have hA : A.length=2 := by
    rw [hQ] at hw
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨a,b,hA⟩ := two_coefficients A hA
  have hword : Q (76*k.val)=[a,b,d,u,4] := by
    simpa only [hA,List.cons_append,List.nil_append] using hQ
  have hh := N228ReturningRootPairs.OpeningHeads.first228_root_head
    Q h k a [b,d,u,4] hword
  have hb : b<19 := by
    have hz := N228Construction.first228_seams_bounded Q h
      (76*k.val) hk b (by rw [hword]; simp)
    omega
  have haMem : a∈([8,17,18] : List Nat) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hh
  have hdMem : d∈([1,3,5,10,12,14] : List Nat) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hd
  have huMem : u∈([1,10] : List Nat) := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using hu
  have hn := all_candidates_rejected a haMem ⟨b,hb⟩ d hdMem u huMem
  let Qk : Nat → List Nat := fun t => Q ((76*k.val+t)%228)
  have hl := (literal_first228_iff_original Q).mpr h
  have he : ∀ t, t<76 → Accept (tableFrame t) (Qk t) (Qk (t+1)) := by
    intro t ht
    have ht' : 76*k.val+t<228 := by omega
    have hm : (76*k.val+t)%76=t := by omega
    have hv := hl (76*k.val+t) ht'
    simpa only [Qk,hm,Nat.add_assoc] using hv
  have hf := execute_follows 8 0 (by decide) Qk
    (fun t _ ht => he t (by omega))
  have hr : Qk 0=[a,b,d,u,4] := by
    simpa only [Qk,Nat.add_zero,Nat.mod_eq_of_lt hk] using hword
  rw [hr,hn] at hf
  contradiction

#print axioms step_of_accept
#print axioms execute_follows
#print axioms all_candidates_rejected
#print axioms first228_no_width_five_root
end N228WidthFiveSuffix
