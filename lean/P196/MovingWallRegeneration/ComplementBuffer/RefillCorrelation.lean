import P196.MovingWallRegeneration.NeutralChannel.Recharge
import P196.MovingWallRegeneration.CoefficientNineRefill.Refill

/-! A concrete correlated LEFT cap derived from the exact RIGHT refill.
The coefficient complement itself is the existing carry symmetry. These
identities concern the displayed refill family and retain all upstream
coefficients. They supply neither outer-port closure nor a returning cap. -/
namespace V3ComplementBuffer.RefillCorrelation
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
open V3NeutralChannel.Recharge
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def source (P : List Nat) (a : Nat) : List Nat :=
  P ++ [5,8,8,14,17,15,10,17,18-a]

def middlePrefix (t : Nat) (P : List Nat) : List Nat :=
  leftPrefix t P 5 ++ [13,16,13]

def first (t : Nat) (P : List Nat) (a : Nat) : List Nat :=
  middlePrefix t P ++ [13,14,7,9,17-a,8-a]

def second (t : Nat) (P : List Nat) (a : Nat) : List Nat :=
  leftOdd (t+1) (middlePrefix t P) 1 ++ [8,9,16,9,14-2*a,18-2*a]

private theorem low_le (t : Nat) (P : List Nat)
    (hP : ∀ v ∈ P, v ≤ 18) : lowCarry t P ≤ 1 :=
  norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le

private theorem arithmetic (a : Nat) (ha : a ≤ 7) :
    (18-a)/10=1 ∧ (18-a)%10=8-a ∧
    (18-a+1)/10=1 ∧ (18-a+1)%10=9-a ∧
    (17-a)/10=1 ∧ (17-a)%10=7-a ∧
    (8-a+1)/10=0 ∧ (8-a+1)%10=9-a ∧
    (9-a)+8=17-a ∧ (7-a)+(7-a)=14-2*a ∧
    (9-a)+(9-a)=18-2*a := by omega

theorem source_reflection (P : List Nat) (a : Nat) :
    source P a = P ++ (nineRefillSource a).reverse.map (fun x => 18-x) := by
  simp [source,nineRefillSource,nineEntrySource]

theorem source_low (t a : Nat) (P : List Nat)
    (ha : a ≤ 7) (hP : ∀ v ∈ P, v ≤ 18) : lowCarry t (source P a)=1 := by
  have hc := low_le t P hP
  obtain ⟨_,_,hdiv,_,_⟩ := arithmetic a ha
  rcases (by omega : lowCarry t P=0 ∨ lowCarry t P=1) with hc | hc
  all_goals
    change (norm 10 P (mwcU 10 (B t) (U t))).2 = _ at hc
    simp [lowCarry,source,norm_append,norm_cons,norm_nil,hc,hdiv]

theorem even_shape (t a : Nat) (P : List Nat)
    (ha : a ≤ 7) (hP : ∀ v ∈ P, v ≤ 18) :
    leftEven t (source P a) 1 0 = first t P a := by
  have hc := low_le t P hP
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := arithmetic a ha
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        [(5 + (norm 10 P (mwcU 10 (B t) (U t))).2)%10]).length =
      ((norm 10 (U t).reverse (norm 10 P.reverse 0).2).1.headD 0 ::
        (norm 10 P.reverse 0).1.reverse).length := by
    simp [norm_length,Nat.add_comm]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁' := [8,8,4,8,6,1,8,9-a,0])
    (l₂' := [5,8,9,5,8,6,1,8,8-a]) hlen
  rcases (by omega : lowCarry t P=0 ∨ lowCarry t P=1) with hc | hc
  all_goals
    change (norm 10 P (mwcU 10 (B t) (U t))).2 = _ at hc
    simpa [leftEven,source,first,middlePrefix,leftPrefix,lowCarry,
      norm_append,norm_cons,norm_nil,List.reverse_append,List.reverse_cons,
      List.append_assoc,hc,h0,h1,h2,h3,h8] using hz

private theorem middle_bounded (t : Nat) (P : List Nat) :
    ∀ v ∈ middlePrefix t P, v ≤ 18 := by
  intro v hv
  simp only [middlePrefix,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with hv | rfl | rfl | rfl
  · exact leftPrefix_bounded t P 5 v hv
  all_goals decide

private theorem middle_low (t s : Nat) (P : List Nat) :
    lowCarry s (middlePrefix t P)=1 := by
  have hc := low_le s (leftPrefix t P 5) (leftPrefix_bounded t P 5)
  rcases (by omega : lowCarry s (leftPrefix t P 5)=0 ∨
      lowCarry s (leftPrefix t P 5)=1) with hc | hc
  all_goals
    change (norm 10 (leftPrefix t P 5) (mwcU 10 (B s) (U s))).2 = _ at hc
    simp [lowCarry,middlePrefix,norm_append,norm_cons,norm_nil,hc]

theorem first_low (t s a : Nat) (P : List Nat) (ha : a ≤ 7) :
    lowCarry s (first t P a)=0 := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := arithmetic a ha
  have hc := middle_low t s P
  change (norm 10 (middlePrefix t P) (mwcU 10 (B s) (U s))).2 = 1 at hc
  simp [lowCarry,first,norm_append,norm_cons,norm_nil,hc,h4,h6]

theorem odd_shape (t a : Nat) (P : List Nat) (ha : a ≤ 7) :
    leftOdd (t+1) (first t P a) 1 = second t P a := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := arithmetic a ha
  have hc := middle_low t (t+1) P
  change (norm 10 (middlePrefix t P) (mwcU 10 (B (t+1)) (U (t+1)))).2 = 1 at hc
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := (norm 10 (middlePrefix t P) (mwcU 10 (B (t+1)) (U (t+1)))).1)
    (l₂ := (norm 10 (middlePrefix t P).reverse 1).1.reverse)
    (l₁' := [4,5,8,9,7-a,9-a]) (l₂' := [4,4,8,0,7-a,9-a])
    (by simp [norm_length])
  simpa [leftOdd,first,second,norm_append,norm_cons,norm_nil,
    List.reverse_append,List.reverse_cons,hc,h4,h5,h6,h7,h9,h10] using hz

/-- The two displayed source caps and their complete computed successors
have actual opposite exits. No independent port-bit history is assumed. -/
theorem first_two_opposition (t a : Nat) (P : List Nat)
    (ht : t%6=0) (ha : a≤7) (hP : ∀ v ∈ P, v≤18) :
    lowCarry t (source P a) + highCarry t (nineRefillSource a)=1 ∧
    lowCarry (t+1) (leftEven t (source P a) 1 0) +
      highCarry (t+1) (nineEntryTarget a)=1 := by
  constructor
  · rw [source_low t a P ha hP,(nine_refill_cap t a ht ha).1]
  · rw [even_shape t a P ha hP,first_low t (t+1) a P ha,
      (nine_entry_phase1 t a ht ha).1]

#print axioms source_reflection
#print axioms source_low
#print axioms even_shape
#print axioms first_low
#print axioms odd_shape
#print axioms first_two_opposition
end V3ComplementBuffer.RefillCorrelation
