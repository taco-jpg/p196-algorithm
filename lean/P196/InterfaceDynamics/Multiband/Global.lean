import P196.InterfaceDynamics.Multiband.Trimming

/-! Global centered spans and weighted charges. The span change is derived
from literal whole-word trims; the resulting modular identity needs no
invertibility hypothesis on an adjacent difference. -/

namespace PaperMultiBand

open Agent109

def span (l : Layer) (ls : List Layer) (C : Word) : Int :=
  ((source (l :: ls) C).length : Int) - l.block.length

def interfaceWeight (a : Nat) (l : Layer) (ls : List Layer) (C : Word) : Int :=
  interfaceCharge a l.symbol l.block - ((a : Int) - l.symbol) * span l ls C

theorem literal_span_change (g a α β κ : Nat) (l l' : Layer)
    (ls ls' : List Layer) (C C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (hg : g ≤ 1)
    (ht : rawInterior a l.symbol l.block g =
      List.replicate α (phase a) ++ l'.block ++ List.replicate β (phase l.symbol))
    (hs : l'.symbol = phase l.symbol)
    (hn : l'.extra + 2 = l.extra + g + β + κ)
    (hi : CoreTrim g C C' l.symbol ls ls' κ) :
    span l' ls' C' = span l ls C - (α : Int) + β := by
  have hw := (CoreTrim.layer a α β κ l l' ls ls' ht hs hn hi).length_identity hl hC hg
  have hb := literal_interface_length a l.symbol g α β l.block l'.block hg ht
  unfold span
  omega

theorem interface_weight_step (g a α β κ : Nat) (l l' : Layer)
    (ls ls' : List Layer) (C C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (hg : g ≤ 1)
    (ht : rawInterior a l.symbol l.block g =
      List.replicate α (phase a) ++ l'.block ++ List.replicate β (phase l.symbol))
    (hs : l'.symbol = phase l.symbol)
    (hn : l'.extra + 2 = l.extra + g + β + κ)
    (hi : CoreTrim g C C' l.symbol ls ls' κ) :
    interfaceWeight (phase a) l' ls' C' = 2 * interfaceWeight a l ls C +
      18 * (((kOf a : Int) + kOf l.symbol) * (l.block.length : Int) -
        carryMass l.block (kOf a) - carryMass l.block.reverse (kOf l.symbol) +
        ((kOf a : Int) - kOf l.symbol) * span l ls C) := by
  have hspan := literal_span_change g a α β κ l l' ls ls' C C' hl hC hg ht hs hn hi
  have htrim := interface_charge_trim (phase a) (phase l.symbol) α β
    (rawInterior a l.symbol l.block g) l'.block ht
  have hraw := interface_charge_raw a l.symbol l.block g hg
  have he : interfaceWeight (phase a) l' ls' C' =
      interfaceCharge (phase a) (phase l.symbol) (rawInterior a l.symbol l.block g) -
        ((phase a : Int) - phase l.symbol) * span l ls C := by
    unfold interfaceWeight
    rw [hs,hspan]
    simp only [Int.mul_add,Int.mul_sub] at *
    omega
  rw [he,hraw]
  simp only [interfaceWeight,phase_int,Int.add_mul,Int.sub_mul,
    Int.mul_add,Int.mul_sub,Int.mul_assoc]
  omega

theorem interface_weight_step_mod (g a α β κ : Nat) (l l' : Layer)
    (ls ls' : List Layer) (C C' : Word)
    (hl : ValidLayers (l :: ls)) (hC : Bounded C) (hg : g ≤ 1)
    (ht : rawInterior a l.symbol l.block g =
      List.replicate α (phase a) ++ l'.block ++ List.replicate β (phase l.symbol))
    (hs : l'.symbol = phase l.symbol)
    (hn : l'.extra + 2 = l.extra + g + β + κ)
    (hi : CoreTrim g C C' l.symbol ls ls' κ) :
    interfaceWeight (phase a) l' ls' C' % 9 = (2 * interfaceWeight a l ls C) % 9 := by
  rw [interface_weight_step g a α β κ l l' ls ls' C C' hl hC hg ht hs hn hi]
  omega

def weightAt (a : Nat) : List Layer → Word → Nat → Int
  | [],_,_ => 0
  | l :: ls,C,0 => interfaceWeight a l ls C
  | l :: ls,C,j+1 => weightAt l.symbol ls C j

theorem CoreTrim.weights_step {g a α : Nat} {C C' : Word} {ls ls' : List Layer}
    (h : CoreTrim g C C' a ls ls' α) (hl : ValidLayers ls) (hC : Bounded C) (hg : g ≤ 1)
    (j : Nat) : weightAt (phase a) ls' C' j % 9 = (2 * weightAt a ls C j) % 9 := by
  induction h generalizing j with
  | center a κ ht => simp [weightAt]
  | layer a α β κ l l' ls ls' ht hs hn hi ih =>
    cases j with
    | zero => exact interface_weight_step_mod g a α β κ l l' ls ls' C C' hl hC hg ht hs hn hi
    | succ j =>
      simp only [weightAt,hs]
      exact ih (valid_tail l ls hl).2 j

end PaperMultiBand

#print axioms PaperMultiBand.literal_span_change
#print axioms PaperMultiBand.interface_weight_step
#print axioms PaperMultiBand.CoreTrim.weights_step
