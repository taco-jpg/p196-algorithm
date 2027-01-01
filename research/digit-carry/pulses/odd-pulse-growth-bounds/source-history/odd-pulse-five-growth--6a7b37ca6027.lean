import P196.FoldedCarryTransducer.Definitions
namespace Fusion196.OddPulseFiveGrowth
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Cell := Fin 9
abbrev Pair := Cell × Cell

def v (a : Cell) : Int := Int.ofNat a.val - 4
def raw (a : Cell) : Nat := 2*a.val+1
def sign (x : Int) : Int := if x<0 then -1 else if x=0 then 0 else 1
def flat (x : Int) : Int := 2*x-5*sign x
def shift (x : Int) : Int := x-5*sign x

def valid (s : Pair) : Prop := s.1.val ≠ 4
def opposite (s : Pair) : Prop :=
  s.2.val=4 ∨ (s.1.val<4 ∧ 4<s.2.val) ∨ (4<s.1.val ∧ s.2.val<4)

def Step (g : Bool) (s t : Pair) : Prop :=
  valid s ∧ valid t ∧
    if g then opposite s ∧ v t.1=shift (v s.1) ∧ v t.2=shift (v s.1)+shift (v s.2)
    else v t.1=flat (v s.1) ∧ v t.2=flat (v s.2)

instance (s : Pair) : Decidable (valid s) := by unfold valid; infer_instance
instance (s : Pair) : Decidable (opposite s) := by unfold opposite; infer_instance
instance (g : Bool) (s t : Pair) : Decidable (Step g s t) := by
  unfold Step
  cases g <;> infer_instance

def residue (a : Cell) : Nat := ((v a)%5).toNat
def inv (r : Nat) : Nat := if r=1 then 1 else if r=2 then 3 else if r=3 then 2 else if r=4 then 4 else 0
def budget (s : Pair) : Nat :=
  if s.1=s.2 then 0 else 1 + (5 - (residue s.2 * inv (residue s.1))%5)%5

theorem budget_bound : ∀ a b : Cell, budget (a,b) ≤ 5 := by decide

theorem budget_step_flat : ∀ a b c d : Cell,
    Step false (a,b) (c,d) → budget (c,d) ≤ budget (a,b) := by
  decide

theorem budget_step_growth : ∀ a b c d : Cell,
    Step true (a,b) (c,d) → budget (c,d)+1 ≤ budget (a,b) := by
  decide

def count (g : Nat → Bool) : Nat → Nat
| 0 => 0
| n+1 => count g n + if g n then 1 else 0

theorem pulse_bound (s : Nat → Pair) (g : Nat → Bool)
    (h : ∀ n, Step (g n) (s n) (s (n+1))) :
    ∀ n, count g n + budget (s n) ≤ budget (s 0) := by
  intro n
  induction n with
  | zero => simp [count]
  | succ n ih =>
    have hs := h n
    cases hg : g n with
    | false =>
      rw [hg] at hs
      have hk := budget_step_flat (s n).1 (s n).2 (s (n+1)).1 (s (n+1)).2 hs
      change budget (s (n+1)) ≤ budget (s n) at hk
      simp [count,hg]
      omega
    | true =>
      rw [hg] at hs
      have hk := budget_step_growth (s n).1 (s n).2 (s (n+1)).1 (s (n+1)).2 hs
      change budget (s (n+1))+1 ≤ budget (s n) at hk
      simp [count,hg]
      omega

theorem at_most_five (s : Nat → Pair) (g : Nat → Bool)
    (h : ∀ n, Step (g n) (s n) (s (n+1))) (n : Nat) :
    count g n ≤ 5 := by
  have hb := pulse_bound s g h n
  have hc := budget_bound (s 0).1 (s 0).2
  change budget (s 0) ≤ 5 at hc
  omega


def bit (b : Bool) : Nat := if b then 1 else 0

def legal (a : Cell) (l r : Bool) : Prop :=
  (raw a + bit l)/10 = bit r ∧ (raw a + bit (!r))/10 = bit (!l)

instance (a : Cell) (l r : Bool) : Decidable (legal a l r) := by
  unfold legal
  infer_instance

theorem raw_dev (a : Cell) : Int.ofNat (raw a) = 9+2*v a := by
  simp [raw,v]
  omega

theorem flat_formula : ∀ (a : Cell) (l h : Bool), l ≠ h →
    Int.ofNat ((raw a+bit l)%10+(raw a+bit h)%10) = 9+2*flat (v a) := by
  decide

theorem growth_formula : ∀ (a b : Cell) (l m r : Bool),
    legal a l m → legal b m r →
    Int.ofNat ((raw b+bit m)%10+(raw a+bit (!m))%10) =
      9+2*(shift (v a)+shift (v b)) := by
  decide

theorem opposite_formula : ∀ (a b : Cell) (l m r : Bool),
    legal a l m → legal b m r → valid (a,b) → opposite (a,b) := by
  decide

theorem legal_of_transition (a : Cell) (s t : State) (l r : Bool)
    (hs : Transition s (raw a) t)
    (hsl : s.low=bit l) (hsh : s.high=bit (!l))
    (htl : t.low=bit r) (hth : t.high=bit (!r)) : legal a l r := by
  have hL:=congrArg State.low hs.2.2.2.2
  change t.low=(raw a+s.low)/10 at hL
  constructor
  · simpa [hsl,htl] using hL.symm
  · simpa [hsh,hth] using hs.2.2.2.1

theorem actual_flat_cell (a b : Cell) (s t : State) (l h : Bool)
    (hg : s.overflow=0) (hl : s.low=bit l) (hh : t.high=bit h)
    (hop : l≠h) (he : emit s (raw a) t.high=raw b) :
    v b=flat (v a) := by
  have hf:=flat_formula a l h hop
  simp [emit,hg,hl,hh] at he
  rw [he,raw_dev] at hf
  omega

theorem actual_growth_cell (a b c : Cell) (s t u : State) (l m r : Bool)
    (hg : s.overflow=1)
    (hs : Transition s (raw a) t) (ht : Transition t (raw b) u)
    (hsl : s.low=bit l) (hsh : s.high=bit (!l))
    (htl : t.low=bit m) (hth : t.high=bit (!m))
    (hul : u.low=bit r) (huh : u.high=bit (!r))
    (he : emit t (raw b) u.high=raw c) :
    v c=shift (v a)+shift (v b) := by
  have ha:=legal_of_transition a s t l m hs hsl hsh htl hth
  have hb:=legal_of_transition b t u m r ht htl hth hul huh
  have hf:=growth_formula a b l m r ha hb
  have ho:=congrArg State.overflow hs.2.2.2.2
  change t.overflow=s.overflow at ho
  have hd:=congrArg State.delay hs.2.2.2.2
  change t.delay=(if s.overflow=0 then -1 else Int.ofNat ((raw a+t.high)%10)) at hd
  simp only [hg,Nat.one_ne_zero,if_false,hth] at hd
  have htG : t.overflow=1 := ho.trans hg
  simp only [emit,htG,Nat.one_ne_zero,if_false,htl,hd,Int.toNat_ofNat] at he
  change (raw b+bit m)%10+(raw a+bit (!m))%10=raw c at he
  rw [he,raw_dev] at hf
  omega

#print axioms actual_flat_cell
#print axioms actual_growth_cell
#print axioms opposite_formula


theorem flat_valid : ∀ a c : Cell, a.val≠4 → v c=flat (v a) → c.val≠4 := by decide
theorem shift_valid : ∀ a c : Cell, a.val≠4 → v c=shift (v a) → c.val≠4 := by decide

def zeroCell : Cell := ⟨4,by decide⟩
theorem zero_shift : shift (v zeroCell)=0 := by decide

theorem actual_growth_step (a b c d : Cell) (s0 s1 s2 s3 : State)
    (l0 l1 l2 l3 : Bool) (hV : valid (a,b))
    (hG : s0.overflow=1)
    (h0 : Transition s0 (raw zeroCell) s1)
    (h1 : Transition s1 (raw a) s2)
    (h2 : Transition s2 (raw b) s3)
    (hl0 : s0.low=bit l0) (hh0 : s0.high=bit (!l0))
    (hl1 : s1.low=bit l1) (hh1 : s1.high=bit (!l1))
    (hl2 : s2.low=bit l2) (hh2 : s2.high=bit (!l2))
    (hl3 : s3.low=bit l3) (hh3 : s3.high=bit (!l3))
    (he1 : emit s1 (raw a) s2.high=raw c)
    (he2 : emit s2 (raw b) s3.high=raw d) :
    Step true (a,b) (c,d) := by
  have hg1:=congrArg State.overflow h0.2.2.2.2
  change s1.overflow=s0.overflow at hg1
  have hG1 : s1.overflow=1:=hg1.trans hG
  have e1:=actual_growth_cell zeroCell a c s0 s1 s2 l0 l1 l2 hG
    h0 h1 hl0 hh0 hl1 hh1 hl2 hh2 he1
  rw [zero_shift,Int.zero_add] at e1
  have e2:=actual_growth_cell a b d s1 s2 s3 l1 l2 l3 hG1
    h1 h2 hl1 hh1 hl2 hh2 hl3 hh3 he2
  have ha:=legal_of_transition a s1 s2 l1 l2 h1 hl1 hh1 hl2 hh2
  have hb:=legal_of_transition b s2 s3 l2 l3 h2 hl2 hh2 hl3 hh3
  have hop:=opposite_formula a b l1 l2 l3 ha hb hV
  have hv : valid (c,d):=shift_valid a c hV e1
  exact ⟨hV,hv,hop,e1,e2⟩

theorem actual_flat_step (a b c d : Cell) (s0 s1 s2 : State)
    (l0 h1 l1 h2 : Bool) (hV : valid (a,b))
    (hg0 : s0.overflow=0) (hg1 : s1.overflow=0)
    (hl0 : s0.low=bit l0) (hh1 : s1.high=bit h1)
    (hl1 : s1.low=bit l1) (hh2 : s2.high=bit h2)
    (hop0 : l0≠h1) (hop1 : l1≠h2)
    (he0 : emit s0 (raw a) s1.high=raw c)
    (he1 : emit s1 (raw b) s2.high=raw d) :
    Step false (a,b) (c,d) := by
  have e1:=actual_flat_cell a c s0 s1 l0 h1 hg0 hl0 hh1 hop0 he0
  have e2:=actual_flat_cell b d s1 s2 l1 h2 hg1 hl1 hh2 hop1 he1
  exact ⟨hV,flat_valid a c hV e1,e1,e2⟩

#print axioms actual_growth_step
#print axioms actual_flat_step

#print axioms at_most_five
end Fusion196.OddPulseFiveGrowth
