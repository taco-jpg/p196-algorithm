import CompactCheck
open Rec0Rotation
#eval IO.println <| String.intercalate "\n" ((List.range 20).map fun u =>
  String.intercalate " " ((List.range 80).map fun t =>
    let p := donorPort u t
    s!"{p.lo},{p.hi},{p.delay}"))
