import P196.NeutralNineCap.EightBulkTwoColumnGraph
import Lean

/-! Computational export for the reserved full-clock prefix diagnostic.
This file exports definitions; it does not assert a graph census theorem. -/
open Lean
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private def frameKey (t : Nat) : List (List Nat) :=
  let f := rightFrameAt t
  [word t, word (NeutralNineCap.EightBulkRotation.next t), [f.lowIn,f.highIn],
    f.highLeft0, f.highLeft1, f.targetLeft]

private def representatives : List Nat :=
  (List.range 304).foldl (fun used t =>
    if used.any (fun r => frameKey r == frameKey t) then used else used++[t]) []

private def rawRows (t : Nat) : List (List Nat) :=
  (List.range 722).map (fun i =>
    prefixFrame (rightFrameAt t) (word t++[i/38,(i/2)%19]) (i%2))

private def reference : List (List Nat) :=
  (List.range 304).map (fun t =>
    [t,(word t).getD 0 0,(word t).getD 1 0,
      exitCarry ((word t).drop 2).reverse (NeutralNineCap.EightBulkRotation.highIn t)])

private def exportedFrames : Json :=
  Json.mkObj [
    ("schema",toJson (1:Nat)),
    ("clock",toJson ((List.range 304).map (fun t => [t]::frameKey t))),
    ("representatives",toJson representatives),
    ("tables",toJson (representatives.map rawRows)),
    ("reference",toJson reference)]

#eval IO.println exportedFrames.compress
