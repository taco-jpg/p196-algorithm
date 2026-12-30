import P196.MovingWallRegeneration.RefillSources.Terminal13
import P196.MovingWallRegeneration.CoefficientNineRefill.Ordinary

/-! A concrete actual LEFT interface into the existing refill producer.
The arbitrary earlier prefix is retained. A final coefficient in15..18
forces the required low exit before and after the odd producer, while one
original U tile supplies the actual outer reverse port. No source renewal
or closed cycle is asserted. -/
namespace V3RefillIncoming
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3RefillSources V3NineRefill
open V3MovingRecharge.Ordinary

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def sourceLeft (t : Nat) (P : List Nat) (x : Nat) : List Nat :=
  (U t ++ P) ++ [x]

def middleLeft (t : Nat) (P : List Nat) (x : Nat) : List Nat :=
  leftOdd t (sourceLeft t P x) 0

def targetLeft (t : Nat) (P : List Nat) (x : Nat) : List Nat :=
  leftEven (t+1) (middleLeft t P x) 1 0

def sourceJ (t r q : Nat) (P : List Nat) (x : Nat) : List Nat :=
  word (sourceLeft t P x) (q+1) (refillPredecessor r)

def middleJ (t r q : Nat) (P : List Nat) (x : Nat) : List Nat :=
  word (middleLeft t P x) (q+1) (nineRefillSource (2*r+1))

def targetJ (t r q : Nat) (P : List Nat) (x : Nat) : List Nat :=
  word (targetLeft t P x) q (nineEntryTarget (2*r+1))

private theorem prepend_bounded (t : Nat) (P : List Nat)
    (hP : ∀ v ∈ P, v ≤ 18) : ∀ v ∈ U t ++ P, v ≤ 18 := by
  intro v hv
  rcases List.mem_append.mp hv with hu | hp
  · exact P8UniversalPump.tile_bounded (phase t) v hu
  · exact hP v hp

theorem source_left_bounded (t x : Nat) (P : List Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hx : x ≤ 18) :
    ∀ v ∈ sourceLeft t P x, v ≤ 18 := by
  intro v hv
  rcases List.mem_append.mp hv with hp | hxv
  · exact prepend_bounded t P hP v hp
  · have hvx : v=x := List.mem_singleton.mp hxv
    simpa only [hvx] using hx

private theorem odd_bounded (t d : Nat) (A : List Nat) :
    ∀ v ∈ leftOdd t A d, v ≤ 18 := by
  apply Agent2Exterior.zip_digit_bound
  · intro v hv
    have h := norm_digit_lt 10 (by decide) A (mwcU 10 (B t) (U t)) v hv
    omega
  · intro v hv
    have h := norm_digit_lt 10 (by decide) A.reverse d v (List.mem_reverse.mp hv)
    omega

private theorem low_le (t : Nat) (A : List Nat)
    (hA : ∀ v ∈ A, v ≤ 18) : lowCarry t A ≤ 1 :=
  norm_carry_le_one 10 (by decide) A _ hA (background_hyp t A hA).cU_le

private theorem odd_terminal_shape (t x : Nat) (A : List Nat)
    (hA : ∀ v ∈ A, v ≤ 18) (hx0 : 15 ≤ x) (hx1 : x ≤ 18) :
    leftOdd t (A ++ [x]) 0 =
      leftOdd t A 1 ++ [2*(x-10)+lowCarry t A] := by
  have hc := low_le t A hA
  have hxdiv : x/10=1 := by omega
  have hxmod : x%10=x-10 := by omega
  have hxc : (x+lowCarry t A)%10=x-10+lowCarry t A := by omega
  change (x+(norm 10 A (mwcU 10 (B t) (U t))).2)%10 =
    x-10+(norm 10 A (mwcU 10 (B t) (U t))).2 at hxc
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁ := (norm 10 A (mwcU 10 (B t) (U t))).1)
    (l₂ := (norm 10 A.reverse 1).1.reverse)
    (l₁' := [(x+lowCarry t A)%10]) (l₂' := [x%10])
    (by simp [norm_length])
  simpa [leftOdd,lowCarry,norm_append,norm_cons,norm_nil,
    List.reverse_append,List.reverse_cons,hxdiv,hxmod,hxc,
    Nat.two_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hz

/-- The incoming producer and its complete odd LEFT successor both have
actual low exit one, for every bounded earlier prefix. -/
theorem producer_two_low_exits (t s x : Nat) (P : List Nat)
    (hP : ∀ v ∈ P, v ≤ 18) (hx0 : 15 ≤ x) (hx1 : x ≤ 18) :
    lowCarry t (sourceLeft t P x)=1 ∧
      lowCarry s (middleLeft t P x)=1 := by
  have hA := prepend_bounded t P hP
  have hc := low_le t (U t ++ P) hA
  have hs := low_le s (leftOdd t (U t ++ P) 1) (odd_bounded _ _ _)
  constructor
  · change (norm 10 ((U t ++ P) ++ [x]) (mwcU 10 (B t) (U t))).2=1
    rw [norm_append]
    simp only [norm_cons,norm_nil]
    change (x+lowCarry t (U t ++ P))/10=1
    omega
  · unfold middleLeft sourceLeft
    rw [odd_terminal_shape t x (U t ++ P) hA hx0 hx1]
    change (norm 10 (leftOdd t (U t ++ P) 1 ++ [2*(x-10)+lowCarry t (U t ++ P)])
      (mwcU 10 (B s) (U s))).2=1
    rw [norm_append]
    simp only [norm_cons,norm_nil]
    change (2*(x-10)+lowCarry t (U t ++ P)+lowCarry s (leftOdd t (U t ++ P) 1))/10=1
    omega

/-- One existing U tile resets the actual reverse carry at the outside
port. It is a literal part of the source, not a freely assigned carry. -/
theorem producer_outer_port (t x : Nat) (P : List Nat)
    (ht : t%2=1) (hP : ∀ v ∈ P, v ≤ 18) (hx : x ≤ 18) :
    leftPort t (norm 10 (sourceLeft t P x).reverse 0).2=U (t+1) := by
  have hb : ∀ v ∈ P++[x], v≤18 := by
    intro v hv
    rcases List.mem_append.mp hv with hp | he
    · exact hP v hp
    · have hvx : v=x := List.mem_singleton.mp he
      simpa only [hvx] using hx
  have hc := norm_carry_le_one 10 (by decide) (P++[x]).reverse 0
    (by simpa only [List.mem_reverse] using hb) (by decide)
  obtain ⟨_,_,_,_,h0,h1,_⟩ := P8UniversalPump.finite_phase_identities (phase t)
  have hreset : (norm 10 (U t).reverse (norm 10 (P++[x]).reverse 0).2).2 =
      P8UniversalPump.highCarry (phase t) := by
    rcases (by omega : (norm 10 (P++[x]).reverse 0).2=0 ∨
      (norm 10 (P++[x]).reverse 0).2=1) with he | he
    · rw [he]; exact h0
    · rw [he]; exact h1
  have hactual : (norm 10 (sourceLeft t P x).reverse 0).2 =
      P8UniversalPump.highCarry (phase t) := by
    simpa only [sourceLeft,List.append_assoc,List.reverse_append,norm_append] using hreset
  have hh := norm_carry_le_one 10 (by decide) (sourceLeft t P x).reverse 0
    (by simpa only [List.mem_reverse] using source_left_bounded t x P hP hx) (by decide)
  exact (odd_port_arithmetic t 0 _ ht (by decide) hh).1.mpr hactual

/-- Both original junction splices hold for the same actual LEFT family.
The producer enters the old refill target; its next step emits two V tiles. -/
theorem incoming_refill_splices (t r q x : Nat) (P : List Nat)
    (ht : t%6=5) (hr : r≤3) (hP : ∀ v ∈ P, v≤18)
    (hx0 : 15≤x) (hx1 : x≤18) :
    mwNextJ 10 (B t) (U t) (sourceJ t r q P x) (V t) (C t) =
      U (t+1) ++ (middleJ t r q P x ++ V (t+1)) ∧
    mwNextJ 10 (B (t+1)) (U (t+1)) (middleJ t r q P x) (V (t+1)) (C (t+1)) =
      U (t+2) ++ (targetJ t r q P x ++ rp (V (t+2)) 2) := by
  have hR : ∀ v ∈ refillPredecessor r, v≤18 := by
    intro v hv
    simp only [refillPredecessor,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals omega
  have hJ := V3MovingRecharge.word_bound (sourceLeft t P x) (refillPredecessor r)
    (q+1) (source_left_bounded t x P hP hx1) hR
  have hc := producer_two_low_exits t (t+1) x P hP hx0 hx1
  constructor
  · exact refill_predecessor_complete_splice t r (q+1) (sourceLeft t P x)
      ht hr hJ hc.1 (producer_outer_port t x P (by omega) hP hx1)
  · have hRF : ∀ v ∈ nineRefillSource (2*r+1), v≤18 := by
      intro v hv
      simp only [nineRefillSource,nineEntrySource,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals omega
    have hM := V3MovingRecharge.word_bound (middleLeft t P x)
      (nineRefillSource (2*r+1)) (q+1) (odd_bounded _ _ _) hRF
    simpa only [middleJ,targetJ,targetLeft,Nat.add_assoc] using
      nine_refill_complete_splice (t+1) (2*r+1) q (middleLeft t P x)
        (by omega) (by omega) hM hc.2

#print axioms source_left_bounded
#print axioms producer_two_low_exits
#print axioms producer_outer_port
#print axioms incoming_refill_splices
end V3RefillIncoming
