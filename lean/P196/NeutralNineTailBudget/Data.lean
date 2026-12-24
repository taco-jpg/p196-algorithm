import P196.NeutralNineTailBudget.Normalize

/-! Actual table facts for the neutral LEFT tail projection.
The sole possible nonmoving pure-nine stasis is ruled out by the already
verified LEFT20 charge theorem. This draft awaits compilation and replay. -/
namespace NeutralNineTailBudget

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76LiteralBridge.AlternatingCharge
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def highPrefix (f : PeriodicCapGluing.CapFrame) (h : Nat) : List Nat :=
  if h=0 then f.highLeft0 else f.highLeft1

def TableFacts (t : Nat) : Prop :=
  let f := tableFrame t
  f.move≤1 ∧
  f.highLeft0.length=(if t%2=0 then 1 else 0) ∧
  f.targetLeft.length=f.move ∧ f.targetRight.length=1-f.move ∧
  (t%2=1 → f.move=1 → f.targetLeft≠[9]) ∧
  (t%2=0 → f.move=0 → highGuard f (1-f.lowIn)=true →
    highPrefix f (1-f.lowIn)=[9*f.lowIn] → t=26)

private theorem checked_table : ∀ t : Fin 76, TableFacts t.val := by
  unfold TableFacts
  decide +kernel

theorem table_facts (t : Nat) : TableFacts (t%76) :=
  checked_table ⟨t%76,Nat.mod_lt _ (by decide)⟩

theorem parity76 (t : Nat) : (t%76)%2=t%2 := by omega

def move (t : Nat) : Nat := (tableFrame (t%76)).move

theorem move_bound (t : Nat) : move t≤1 := (table_facts t).1

theorem high_prefix_length (t h : Nat) :
    (highPrefix (tableFrame (t%76)) h).length=
      if t%2=0 then 1 else 0 := by
  have hs := N76UniformCapGluing.table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hf := (table_facts t).2.1
  unfold highPrefix
  split
  · simpa only [parity76] using hf
  · rw [hs.highLeft]
    simpa only [parity76] using hf

theorem moving_odd_target (t : Nat) (ho : t%2=1) (hm : move t=1) :
    (tableFrame (t%76)).targetLeft≠[9] :=
  (table_facts t).2.2.2.2.1 (by simpa only [parity76] using ho) hm

theorem all_nine_stasis_phase (t : Nat) (he : t%2=0) (hm : move t=0)
    (hg : highGuard (tableFrame (t%76)) (1-(tableFrame (t%76)).lowIn)=true)
    (hh : highPrefix (tableFrame (t%76)) (1-(tableFrame (t%76)).lowIn)=
      [9*(tableFrame (t%76)).lowIn]) : t%76=26 :=
  (table_facts t).2.2.2.2.2 (by simpa only [parity76] using he) hm hg hh

theorem all_nine_charge : alternatingSum (List.replicate 20 9)=0 := by decide +kernel

theorem no_all_nine_at26 (P : Nat → List Nat)
    (hw : ∀ t, t<228 → (P t).length=20)
    (hc : NeutralNineLeftCharge.LeftCaps228 P)
    (t : Nat) (ht : t<228) (hp : t%76=26) :
    P t≠List.replicate 20 9 := by
  intro he
  have h := NeutralNineLeftCharge.left20_charge_rows P hw hc t ht
  have hr : NeutralNineLeftCharge.rho t=3 := by
    change NeutralNineLeftCharge.residues.getD (t%76) 0=3
    rw [hp]
    rfl
  rw [he,all_nine_charge,hr] at h
  omega

def pairMoves (k : Nat) : Int := (move (2*k):Int)+(move (2*k+1):Int)

theorem move_total228 : ((List.range 114).map pairMoves).sum=30 := by
  decide +kernel

#print axioms table_facts
#print axioms no_all_nine_at26
#print axioms move_total228
end NeutralNineTailBudget
