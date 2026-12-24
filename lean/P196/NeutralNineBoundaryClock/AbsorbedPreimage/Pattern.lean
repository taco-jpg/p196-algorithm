import Lean.Elab.Tactic.Basic
import P196.NeutralNineBoundaryClock.GainThree
import P196.NeutralNineBoundaryClock.AbsorbedPreimage.Raw

/-! Symbolic predecessor language for an arbitrarily long absorbed block.
The numerical special cases reuse the existing GainTwo/GainThree scalars.
Neutral9 holds are retained, and all ports remain those of the raw walk. -/
namespace NeutralNineBoundaryClock.AbsorbedPreimage
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineTailBudget
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem preceding_scalar :
    ∀ (w x a e c : Nat), w≤18 → (x=4 ∨ x=14) → a≤1 → e≤1 → c≤1 →
      c=1-e → oppositeBand x=4+10*c →
      4+10*c=(x+(w+a)/10)%10+(w+e)%10 → w=9 ∧ a=c := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.GainTwo
      `NeutralNineBoundaryClock.GainTwo.preceding_scalar
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem third_ports_scalar :
    ∀ (y a c : Nat), y≤18 → a≤1 → c≤1 →
      (y+a)/10=1-c → (y+a)%10+(y+c)%10=9 →
      y=9 ∨ y=4+10*(1-c) := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.GainThree
      `NeutralNineBoundaryClock.GainThree.third_ports_scalar
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

private theorem predecessor_choice :
    ∀ (u a c : Nat), u≤18 → a≤1 → c≤1 → (u+a)/10=c →
      (9*(1-c)+(u+(1-c))%10=9 ∨
        9*(1-c)+(u+(1-c))%10=4+10*(1-c)) →
      u=9 ∨ u=4+10*c := by
  run_tac
    let n := Lean.mkPrivateNameCore `P196.NeutralNineBoundaryClock.GainThree
      `NeutralNineBoundaryClock.GainThree.predecessor_choice
    Lean.Elab.Tactic.evalTactic (← `(tactic| exact $(Lean.mkIdent n)))

def seed (c : Nat) : Port := ⟨1-c,c,9*c,c,1-c⟩
def aPort (c b : Nat) : Port := ⟨b,1-c,4+b,c,c⟩
def bPort (c : Nat) : Port := ⟨c,1-c,9*(1-c),1-c,c⟩

private theorem middle_scalar (y p c : Nat) (hy : y≤18)
    (hp : p≤1) (hc : c≤1) (hout : (y+p)/10=c)
    (hn : (y+p)%10+(y+c)%10=9) :
    y=4+10*c ∧ p=1-c := by
  have hc01 : c=0 ∨ c=1 := by omega
  rcases hc01 with rfl|rfl <;> omega

theorem seed_step (c : Nat) (t : Port) (hc : c≤1)
    (hs : Step (seed c) (4+10*(1-c)) t) :
    t=aPort c t.lo := by
  rcases hs with ⟨hx,hl,hp,hlo,hhi,hd,hol,hoh,hn⟩
  have hc01 : c=0 ∨ c=1 := by omega
  rcases hc01 with rfl|rfl <;> cases t <;>
    dsimp [seed,aPort,emitted] at * <;> congr 1 <;> omega

theorem a_step (c b x : Nat) (t : Port) (hc : c≤1) (hb : b≤1)
    (hs : Step (aPort c b) x t) :
    x=9 ∧ b=c ∧ t=bPort c := by
  let y := emitted (aPort c b) x
  have hy : y≤18 := by dsimp [y,emitted,aPort]; omega
  have hp := hs.odd_low_in_bound
  have hl := hs.low_in_bound
  have hout : (y+t.oddLo)/10=c := hs.odd_low_eq
  have hn : (y+t.oddLo)%10+(y+c)%10=9 := hs.neutral_eq
  have hv := middle_scalar y t.oddLo c hy hp hc hout hn
  let z := 4+10*(1-c)
  have hz : z=4 ∨ z=14 := by dsimp [z]; omega
  have hzb : oppositeBand z=4+10*c := by
    have h01 : c=0 ∨ c=1 := by omega
    rcases h01 with rfl|rfl <;> decide
  have hlow : (x+t.lo)/10=b := hs.low_eq
  have hval : 4+10*c=(z+(x+t.lo)/10)%10+(x+(1-c))%10 := by
    rw [hlow]
    dsimp [y,emitted,aPort] at hv
    dsimp [z]
    have h01 : c=0 ∨ c=1 := by omega
    rcases h01 with rfl|rfl <;> omega
  obtain ⟨hx,ha⟩ := preceding_scalar x z t.lo (1-c) c
    hs.coefficient_bound hz hl (by omega) hc (by omega) hzb hval
  subst x
  have hbc : b=c := by rw [ha] at hlow; omega
  refine ⟨rfl,hbc,?_⟩
  subst b
  rcases hs with ⟨hx,hl,hp,hlo,hhi,hd,hol,hoh,hn⟩
  have h01 : c=0 ∨ c=1 := by omega
  rcases h01 with rfl|rfl <;> cases t <;>
    dsimp [aPort,bPort,emitted] at * <;> congr 1 <;> omega

theorem b_step (c x : Nat) (t : Port) (hc : c≤1)
    (hs : Step (bPort c) x t) :
    (x=9 ∧ t=bPort c) ∨ (x=4+10*c ∧ t=aPort (1-c) t.lo) := by
  let y := emitted (bPort c) x
  have hy : y≤18 := by dsimp [y,emitted,bPort]; omega
  have hout : (y+t.oddLo)/10=1-c := hs.odd_low_eq
  have hn : (y+t.oddLo)%10+(y+c)%10=9 := hs.neutral_eq
  have hv := third_ports_scalar y t.oddLo c hy hs.odd_low_in_bound hc hout hn
  have hlow : (x+t.lo)/10=c := hs.low_eq
  have hx := predecessor_choice x t.lo c hs.coefficient_bound hs.low_in_bound hc
    hlow (by simpa only [y,emitted,bPort] using hv)
  rcases hx with hx|hx
  · left
    refine ⟨hx,?_⟩
    subst x
    rcases hs with ⟨hx,hl,hp,hlo,hhi,hd,hol,hoh,hn⟩
    have h01 : c=0 ∨ c=1 := by omega
    rcases h01 with rfl|rfl <;> cases t <;>
      dsimp [aPort,bPort,emitted] at * <;> congr 1 <;> omega
  · right
    refine ⟨hx,?_⟩
    subst x
    rcases hs with ⟨hx,hl,hp,hlo,hhi,hd,hol,hoh,hn⟩
    have h01 : c=0 ∨ c=1 := by omega
    rcases h01 with rfl|rfl <;> cases t <;>
      dsimp [aPort,bPort,emitted] at * <;> congr 1 <;> omega

/-- Reading original predecessors from right to left: modefalse requires9;
modetrue permits9 holds or the indicated special4/14, then flips the
carry and requires another9. No neutral hold is deleted. -/
def Word : Bool → Nat → List Nat → Prop
  | _, _, [] => True
  | false, c, x::X => x=9 ∧ Word true c X
  | true, c, x::X =>
      (x=9 ∧ Word true c X) ∨ (x=4+10*c ∧ Word false (1-c) X)

private theorem words_of_walks (X : List Nat) :
    (∀ c b t, c≤1 → b≤1 → Walk (aPort c b) X t → Word false c X) ∧
    (∀ c t, c≤1 → Walk (bPort c) X t → Word true c X) := by
  induction X with
  | nil => constructor <;> intros <;> trivial
  | cons x X ih =>
    constructor
    · intro c b t hc hb hw
      cases hw with
      | cons hs hr =>
        obtain ⟨hx,_,ht⟩ := a_step c b x _ hc hb hs
        rw [ht] at hr
        exact ⟨hx,ih.2 c t hc hr⟩
    · intro c t hc hw
      cases hw with
      | cons hs hr =>
        rcases b_step c x _ hc hs with ⟨hx,ht⟩|⟨hx,ht⟩
        · rw [ht] at hr
          exact Or.inl ⟨hx,ih.2 c t hc hr⟩
        · have hb := hs.low_in_bound
          rw [ht] at hr
          exact Or.inr ⟨hx,ih.1 (1-c) _ t (by omega) hb hr⟩

/-- The entire original predecessor block obeys one symbolic language,
with both its actual source and emitted-word endpoint carry values fixed. -/
theorem inner_predecessor_word (U : List Nat) (c l a : Nat)
    (hc : c≤1) (hl : l≤1) (ha : a≤1)
    (hU : bounded (U++[4+10*(1-c)]))
    (hY : bounded (inner (U++[4+10*(1-c)]) l c (9*c)))
    (he : exitCarry (U++[4+10*(1-c)]) l=1-c)
    (ho : exitCarry (inner (U++[4+10*(1-c)]) l c (9*c)) a=c)
    (hn : NeutralRunInverse.aligned
      (inner (U++[4+10*(1-c)]) l c (9*c)) a (1-c)=
        List.replicate (U.length+1) 9) :
    Word false c U.reverse := by
  obtain ⟨t,hw,_,_,_,_⟩ := actual_inner_walk (U++[4+10*(1-c)]) l c (9*c)
    a (1-c) hl hc (by omega) ha (by omega) hU hY
      (by simpa only [List.length_append,List.length_singleton] using hn)
  rw [he,ho,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append] at hw
  change Walk (seed c) ((4+10*(1-c))::U.reverse) t at hw
  cases hw with
  | cons hs hr =>
    have hb := hs.low_in_bound
    have ht := seed_step c _ hc hs
    rw [ht] at hr
    exact (words_of_walks U.reverse).1 c _ t hc hb hr

end NeutralNineBoundaryClock.AbsorbedPreimage
