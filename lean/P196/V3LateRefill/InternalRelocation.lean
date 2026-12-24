import P196.V3SourceConnection.Stock

/-! Internal RIGHT-channel relocation strictly spends conserved reserve.
Other frame changes and a later cycle without relocation remain open. -/
namespace V3LateRefill.InternalRelocation
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3SourceConnection.Regroup
open V3SourceConnection.Stock
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def relocatedPrefix (P R W : List Nat) (q : Nat) : List Nat :=
  (P++dual R)++List.replicate q 9++W

theorem whole_word_reframe (P R W S : List Nat) (q j : Nat)
    (hR : R=W++(dual S++(List.replicate j 9++S))) :
    correlated P q R=correlated (relocatedPrefix P R W q) j S := by
  simp only [correlated,word,relocatedPrefix]
  rw [hR]
  simp only [List.append_assoc]

theorem reserve_cost (t q j k : Nat) (R W S : List Nat)
    (hR : R=W++(dual S++(List.replicate j 9++S))) :
    reserve t R q k=reserve t S j k+(2*W.length+2*S.length+j+q) := by
  have hl := congrArg List.length hR
  simp only [List.length_append,List.length_replicate,dual,
    V3ComplementBuffer.Transport.flip,List.length_map,List.length_reverse] at hl
  unfold reserve
  omega

theorem reserve_spent (t q j k : Nat) (R W S : List Nat)
    (hR : R=W++(dual S++(List.replicate j 9++S)))
    (hS : S≠[]) (hj : 1≤j) :
    reserve t S j k+3≤reserve t R q k := by
  have hc := reserve_cost t q j k R W S hR
  have hs : 1≤S.length := by
    cases S with
    | nil => exact False.elim (hS rfl)
    | cons x T => simp
  omega

structure Frame where
  time : Nat
  cap : List Nat
  neutral : Nat
  inner : Nat

def fuel (a : Frame) : Nat := reserve a.time a.cap a.neutral a.inner

/-- Necessary accounting with actual complete cap and port outputs.
This predicate is not sufficient for a complete physical splice. -/
def Regular (a b : Frame) : Prop :=
  b.time=a.time+1 ∧ a.cap≠[] ∧
  ∃ j p : Nat,
    capNext a.time a.cap++capPort a.time a.cap=
      List.replicate j 9++(b.cap++rp (V (a.time+1)) p) ∧
    b.neutral+growth a.time=a.neutral+2*j ∧
    b.inner+2=a.inner+p+pC a.time

def Relocated (a b : Frame) : Prop :=
  b.time=a.time ∧ b.inner=a.inner ∧ b.cap≠[] ∧ 1≤b.neutral ∧
  ∃ W : List Nat,
    a.cap=W++(dual b.cap++(List.replicate b.neutral 9++b.cap))

theorem regular_fuel (a b : Frame) (h : Regular a b) : fuel b=fuel a := by
  obtain ⟨ht,hn,j,p,hfactor,hneutral,hinner⟩ := h
  have hc := conserved_step a.time j p a.neutral b.neutral a.inner b.inner
    a.cap b.cap hn hfactor hneutral hinner
  simpa only [fuel,ht] using hc

theorem relocated_fuel (a b : Frame) (h : Relocated a b) :
    fuel b+3≤fuel a := by
  obtain ⟨ht,hk,hs,hj,W,hfactor⟩ := h
  have hc := reserve_spent a.time a.neutral b.neutral a.inner a.cap W b.cap
    hfactor hs hj
  simpa only [fuel,ht,hk] using hc

def Accounted (a b : Frame) (relocate : Bool) : Prop :=
  if relocate then Relocated a b else Regular a b

def count (r : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count r n+(if r n then 1 else 0)

theorem step_budget (a b : Frame) (r : Bool) (h : Accounted a b r) :
    fuel b+3*(if r then 1 else 0)≤fuel a := by
  cases r with
  | false =>
    change fuel b≤fuel a
    have he := regular_fuel a b h
    omega
  | true =>
    change fuel b+3≤fuel a
    exact relocated_fuel a b h

theorem chain_budget (a : Nat → Frame) (r : Nat → Bool)
    (h : ∀ i : Nat,Accounted (a i) (a (i+1)) (r i)) (n : Nat) :
    fuel (a n)+3*count r n≤fuel (a 0) := by
  induction n with
  | zero => simp only [count,Nat.mul_zero,Nat.add_zero,Nat.le_refl]
  | succ n ih =>
    have hs := step_budget (a n) (a (n+1)) (r n) (h n)
    simp only [count]
    omega

/-- Every finite prefix contains at most initial-reserve/3 relocations.
This does not exclude a later cycle requiring no further relocation. -/
theorem relocation_count_bound (a : Nat → Frame) (r : Nat → Bool)
    (h : ∀ i : Nat,Accounted (a i) (a (i+1)) (r i)) (n : Nat) :
    count r n≤fuel (a 0)/3 := by
  have hb := chain_budget a r h n
  omega

#print axioms whole_word_reframe
#print axioms reserve_cost
#print axioms reserve_spent
#print axioms regular_fuel
#print axioms relocated_fuel
#print axioms chain_budget
#print axioms relocation_count_bound
end V3LateRefill.InternalRelocation
