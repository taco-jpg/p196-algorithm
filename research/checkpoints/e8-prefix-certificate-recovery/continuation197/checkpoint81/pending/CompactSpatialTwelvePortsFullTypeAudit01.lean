import CompactSpatialTwelvePorts
open W20Spatial Rec0Rotation
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveInner
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false

example (t : Nat) (p : Port) :
    (Valid t p ∧ compactOK t p (terminalRow t)=true ∧
      compactStep t p (terminalRow t)=terminalRow (t+1)) ↔
    ∃ e : Fin 2, p=portFamily t e :=
  terminal_port_iff t p

example (p : Profile) :
    (∀ i : Time,
      Valid i.val (p i) ∧
      compactOK i.val (p i) (terminalRow i.val)=true ∧
      compactStep i.val (p i) (terminalRow i.val)=terminalRow (tick i).val) ↔
    ∃ e : Time → Fin 2, ∀ i, p i=portFamily i.val (e i) :=
  terminal_profile_iff p

example :
    (∀ i : Time,
      Valid i.val (portFamily i.val 0) ∧
      compactOK i.val (portFamily i.val 0) (terminalRow i.val)=true ∧
      compactStep i.val (portFamily i.val 0) (terminalRow i.val)=
        terminalRow (tick i).val) ∧
    (fun i : Time => portFamily i.val 0)≠ringProfile 0 :=
  zero_bits_alternative

#print Rec0Rotation.CompactSpatialTwelvePorts.terminal_port_iff
#print Rec0Rotation.CompactSpatialTwelvePorts.terminal_profile_iff
#print Rec0Rotation.CompactSpatialTwelvePorts.zero_bits_alternative
#print axioms Rec0Rotation.CompactSpatialTwelvePorts.terminal_port_iff
#print axioms Rec0Rotation.CompactSpatialTwelvePorts.terminal_profile_iff
#print axioms Rec0Rotation.CompactSpatialTwelvePorts.zero_bits_alternative
