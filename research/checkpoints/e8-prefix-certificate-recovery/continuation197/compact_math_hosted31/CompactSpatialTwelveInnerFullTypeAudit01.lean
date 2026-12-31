import CompactSpatialTwelveInner
open Agent120.Neutral W20Spatial Rec0Rotation
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveInner
set_option autoImplicit false
set_option Elab.async false

example :
    (List.finRange 12).map (fun i => terminalRow i.val) =
      [[4,4],[8],[16],[12,12],[5,5],[10],[2],[10,10],[2,2],[4],[10],[2,2]] ∧
    (List.finRange 12).map (fun i => terminalPort i.val) =
      [⟨1,0,5⟩,⟨0,0,0⟩,⟨1,1,5⟩,⟨0,1,0⟩,
       ⟨1,0,6⟩,⟨1,1,0⟩,⟨0,0,8⟩,⟨1,1,0⟩,
       ⟨0,0,2⟩,⟨1,0,0⟩,⟨0,1,2⟩,⟨0,0,0⟩] ∧
    (fun i : Time => terminalPort i.val) = ringProfile 0 :=
  terminal_data

example (t : Nat) :
    Valid t (terminalPort t) ∧
    compactOK t (terminalPort t) (terminalRow t) = true ∧
    compactStep t (terminalPort t) (terminalRow t) = terminalRow (t+1) ∧
    (norm 10 (terminalRow t) (terminalPort t).lo).2 = (terminalPort t).hi ∧
    (norm 10 (terminalRow t) (terminalPort t).lo).1 ++
        OddReturn.push t (terminalPort t).delay =
      OddReturn.pull t (terminalPort t).delay ++
        OddReturn.payload t (terminalPort t) (terminalRow t) ∧
    pairs (OddReturn.payload t (terminalPort t) (terminalRow t)) =
      terminalRow (t+1) ∧
    (terminalRow t).reverse = terminalRow t ∧
    (terminalRow t).length = terminalWidth t ∧
    (terminalRow t).all (fun x => decide (x ≤ 18)) = true :=
  terminal_physical t

example (n : Nat) (hn : n=3 ∨ n=7) (t : Nat) :
    compactOK t (outerPort t) (innerRow n t) = true ∧
    compactStep t (outerPort t) (innerRow n t) = innerRow n (t+1) ∧
    (innerRow n t).reverse = innerRow n t ∧
    (innerRow n t).length = 2*n+terminalWidth t ∧
    (innerRow n t).head? = some (ringRow (phase12 t) 1) ∧
    (innerRow n t).all (fun x => decide (x ≤ 18)) = true ∧
    innerRow n t = ringSlice (2*n+terminalWidth t) t :=
  three_seven_physical n hn t

example (n t : Nat) :
    terminalRow (t+12)=terminalRow t ∧
    terminalPort (t+12)=terminalPort t ∧
    innerRow n (t+12)=innerRow n t ∧
    outerPort (t+12)=outerPort t :=
  inner_period n t

example (p : Nat) (hp : 0<p) (hbound : p<12) :
    terminalRow p≠terminalRow 0 :=
  terminal_no_short_return p hp hbound

example (site : Time → Site4) :
    ¬ ∃ C : Time → List Nat,
      OddReturn.Closes
        (fun i => ringPort (phase12 i.val) (site i)) C :=
  no_free_odd_terminal site

#print Rec0Rotation.CompactSpatialTwelveInner.terminal_data
#print Rec0Rotation.CompactSpatialTwelveInner.terminal_physical
#print Rec0Rotation.CompactSpatialTwelveInner.three_seven_physical
#print Rec0Rotation.CompactSpatialTwelveInner.inner_period
#print Rec0Rotation.CompactSpatialTwelveInner.terminal_no_short_return
#print Rec0Rotation.CompactSpatialTwelveInner.no_free_odd_terminal
#print axioms Rec0Rotation.CompactSpatialTwelveInner.terminal_data
#print axioms Rec0Rotation.CompactSpatialTwelveInner.terminal_physical
#print axioms Rec0Rotation.CompactSpatialTwelveInner.three_seven_physical
#print axioms Rec0Rotation.CompactSpatialTwelveInner.inner_period
#print axioms Rec0Rotation.CompactSpatialTwelveInner.terminal_no_short_return
#print axioms Rec0Rotation.CompactSpatialTwelveInner.no_free_odd_terminal
