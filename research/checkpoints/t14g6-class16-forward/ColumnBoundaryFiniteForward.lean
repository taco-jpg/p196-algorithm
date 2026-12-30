import Class16OneSeed
import ColumnBoundaryPairClosure
namespace Fusion196.ColumnBoundaryFiniteForward
open Fusion196.ColumnBoundarySignature
open Fusion196.ColumnBoundaryRing
open Fusion196.ColumnBoundaryTwoSupport
open Fusion196.ColumnBoundarySupportChain
open Fusion196.ColumnBoundaryStackCycle (timeIter stackLive)
open Fusion196.ColumnBoundaryAppend (appendDigit)
open Fusion196.ColumnBoundaryPairClosure (sigEq sigEq_iff)
set_option autoImplicit false
set_option Elab.async false

/-- Exact original local two-candidate test with duplicates removed. -/
def uniqueNext (g : Nat) (s : Sig) (a : Nat) : List Nat :=
  let v0:=appendDigit g s.f s.z a 0
  let v1:=appendDigit g s.f s.z a 1
  (if v0=v1 then [v0] else [v0,v1]).filter
    (fun v=>decide (v≤18) && (advance g s a v).live)

theorem unique_next_complete (g : Nat) (s : Sig) (a v : Nat)
    (hv : v≤18) (h : (advance g s a v).live=true) : v∈uniqueNext g s a := by
  have hm := fastNext_complete g s a v hv h
  unfold uniqueNext fastNext at *
  obtain ⟨hmem,hcond⟩ := List.mem_filter.mp hm
  apply List.mem_filter.mpr
  refine ⟨?_,hcond⟩
  split
  · rename_i he
    simp [he] at hmem ⊢
    exact hmem
  · exact hmem

def walkDigits {T : Nat} (z : Fin T→Nat) (i : Fin T) : Nat→List Nat
  | 0=>[]
  | n+1=>z i::walkDigits z (next i) n

/-- A local temporal walk, retaining exact cyclic terminal digit. -/
def walkClosed {T : Nat} (g : Fin T→Nat) (s : Boundary T) (i : Fin T)
    (anchor a : Nat) : Nat→List (List Nat)
  | 0=>if a=anchor then [[]] else []
  | n+1=>(uniqueNext (g i) (s i) a).flatMap fun v=>
      (walkClosed g s (next i) anchor v n).map (a::·)

theorem walk_complete {T : Nat} (g : Fin T→Nat) (s : Boundary T) (a : Col T)
    (i : Fin T) (anchor n : Nat) (hl : Live (step g s a))
    (hend : (a (timeIter i n)).val=anchor) :
    walkDigits (fun j=>(a j).val) i n∈walkClosed g s i anchor (a i).val n := by
  induction n generalizing i with
  | zero => simp [walkDigits,walkClosed,timeIter] at hend ⊢;exact hend
  | succ n ih =>
    exact List.mem_flatMap.mpr ⟨_,unique_next_complete _ _ _ _ (by have := (a (next i)).isLt;omega) (hl i),
      List.mem_map.mpr ⟨_,ih (next i) hend,rfl⟩⟩

theorem walk_length {T : Nat} (z : Fin T→Nat) (i : Fin T) (n : Nat) :
    (walkDigits z i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [walkDigits,ih]

theorem walk_lookup {T : Nat} (z : Fin T→Nat) (i : Fin T) (n k : Nat) (hk : k<n) :
    (walkDigits z i n)[k]! = z (timeIter i k) := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (walkDigits z (next i) n)[k]! = z (timeIter (next i) k)
      exact ih (next i) k (by omega)

theorem time_close14 (i : Fin 14) : timeIter i 14=i := by revert i;decide +kernel
def slotFrom (i j : Fin 14) : Nat := (j.val+14-i.val)%14
theorem slot_from_time (i j : Fin 14) : timeIter i (slotFrom i j)=j := by
  revert i j
  decide +kernel

theorem walk_digits_injective (a b : Fin 14→Nat) (i : Fin 14)
    (h : walkDigits a i 14=walkDigits b i 14) : ∀ j,a j=b j := by
  intro j
  have hk : slotFrom i j<14 := by unfold slotFrom;omega
  have ha := walk_lookup a i 14 (slotFrom i j) hk
  have hb := walk_lookup b i 14 (slotFrom i j) hk
  rw [slot_from_time] at ha hb
  rw [←ha,←hb,h]

def checkChild (g : Fin 14→Nat) (s t : Boundary 14) : Bool :=
  (List.finRange 14).all (fun i=>sigEq (advance (g i) (s i) (t i).z (t (next i)).z) (t i))

theorem child_sound (g : Fin 14→Nat) (s t : Boundary 14) (a : Col 14)
    (i : Fin 14) (h : checkChild g s t=true)
    (he : walkDigits (fun j=>(a j).val) i 14=walkDigits (fun j=>(t j).z) i 14) :
    step g s a=t := by
  have hz := walk_digits_injective _ _ i he
  funext j
  have hj : j∈List.finRange 14 := by
    have hk : j.val<(List.finRange 14).length := by rw [List.length_finRange];exact j.isLt
    apply List.mem_iff_getElem.mpr
    refine ⟨j.val,hk,?_⟩
    apply Fin.ext
    simp
  change advance (g j) (s j) (a j).val (a (next j)).val=t j
  rw [hz j,hz (next j)]
  exact (sigEq_iff _ _).mp (List.all_eq_true.mp h _ hj)

structure ChildCert (N : Nat) where
  start : Fin 14
  support : List (List Nat)
  kids : List (Fin N)
  deriving Repr

/-- Local complete one-step closure certificate with strict rank
increase. Only the anchor digits allowed by the original local
support chain need be considered. -/
def checkForward {N : Nat} (g : Fin 14→Nat) (states : Fin N→Boundary 14)
    (rank : Fin N→Nat) (i : Fin N) (cert : ChildCert N) : Bool :=
  checkChain g (states i) cert.start cert.support &&
  cert.kids.all (fun k=>checkChild g (states i) (states k) && decide (rank i<rank k)) &&
  (cert.support.headD []).all (fun a=>
    (walkClosed g (states i) cert.start a a 14).all (fun p=>
      cert.kids.any (fun k=>p==walkDigits (fun j=>(states k j).z) cert.start 14)))

theorem forward_sound {N : Nat} (g : Fin 14→Nat) (states : Fin N→Boundary 14)
    (rank : Fin N→Nat) (i : Fin N) (cert : ChildCert N)
    (h : checkForward g states rank i cert=true) (a : Col 14) (hl : Live (step g (states i) a)) :
    ∃ j : Fin N,step g (states i) a=states j ∧ rank i<rank j := by
  unfold checkForward at h
  simp only [Bool.and_eq_true_iff] at h
  obtain ⟨⟨hchain,hkids⟩,hwalk⟩ := h
  obtain ⟨D,hd,hm⟩ := chain_sound g (states i) a cert.start cert.support hl hchain
  have he : D=cert.support.headD [] := by
    cases hds : cert.support with
    | nil => simp [hds] at hd
    | cons d ds => simp [hds] at hd ⊢; exact hd.symm
  rw [he] at hm
  have hclose : (a (timeIter cert.start 14)).val=(a cert.start).val := by rw [time_close14]
  have hp := walk_complete g (states i) a cert.start _ 14 hl hclose
  have hkw := List.all_eq_true.mp (List.all_eq_true.mp hwalk _ hm) _ hp
  obtain ⟨j,hj,hdig⟩ := List.any_eq_true.mp hkw
  obtain ⟨hc,hr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hkids _ hj)
  exact ⟨j,child_sound g (states i) (states j) a cert.start hc (beq_iff_eq.mp hdig),decide_eq_true_eq.mp hr⟩

/-- Strict rank increases on each actual live spatial step, so no
arbitrarily long continuation can start in the finite certificate. -/
theorem rank_stack_bound {N : Nat} (g : Fin 14→Nat) (states : Fin N→Boundary 14)
    (rank : Fin N→Nat) (H : Nat)
    (hr : ∀ i,rank i≤H)
    (hc : ∀ i,∀ a : Col 14,Live (step g (states i) a)→
      ∃ j,step g (states i) a=states j∧rank i<rank j)
    (i : Fin N) (cs : List (Col 14)) (hs : stackLive g (states i) cs) :
    rank i+cs.length≤H := by
  induction cs generalizing i with
  | nil => simpa using hr i
  | cons a as ih =>
    obtain ⟨ha,hrest⟩ := hs
    obtain ⟨j,he,hlt⟩ := hc i a ha
    rw [he] at hrest
    have hlen := ih j hrest
    simp only [List.length_cons]
    omega

#print axioms unique_next_complete
#print axioms walk_complete
#print axioms walk_digits_injective
#print axioms child_sound
#print axioms forward_sound
#print axioms rank_stack_bound
end Fusion196.ColumnBoundaryFiniteForward
