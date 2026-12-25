import P196.N228RootPrefix1741518Positive.Path
import P196.N228RootPrefix1741518Positive.Seed04
import P196.N228RootPrefix1741518Positive.Seed23

/-! Saved relaxed path for [17,4,15,18,16,8].
Only recorded adjacent states are certified. No actual First228 existence
or compatibility of a single physical suffix across these choices is claimed. -/
namespace N228RootPrefix1741518Positive
open N228RootPrefix17415
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seed27_edge0 :
    [12,12,10,15,16,15] ∈ candidates (tableFrame 0) [17,4,15,18,16,8] := by
  decide +kernel

theorem seed27_edge1 :
    [6,6,2,12,14,12] ∈ candidates (tableFrame 1) [12,12,10,15,16,15] := by
  decide +kernel

theorem seed27_edge2 :
    [10,12,8,5,8,8] ∈ candidates (tableFrame 2) [6,6,2,12,14,12] := by
  decide +kernel

theorem seed27_relaxed_endpoint :
    [6] ∈ layers [[17,4,15,18,16,8]] 45 := by
  have h0 : [17,4,15,18,16,8] ∈ layers [[17,4,15,18,16,8]] 0 := by
    change [17,4,15,18,16,8] ∈ [[17,4,15,18,16,8]]
    exact List.mem_cons.mpr (Or.inl rfl)
  have h1 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 0) h0 seed27_edge0
  have h2 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 1) h1 seed27_edge1
  have h3 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 2) h2 seed27_edge2
  have h4 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 3) h3 seed23_edge3
  have h5 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 4) h4 seed23_edge4
  have h6 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 5) h5 seed23_edge5
  have h7 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 6) h6 seed23_edge6
  have h8 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 7) h7 seed23_edge7
  have h9 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 8) h8 seed23_edge8
  have h10 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 9) h9 seed23_edge9
  have h11 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 10) h10 seed23_edge10
  have h12 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 11) h11 seed23_edge11
  have h13 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 12) h12 seed23_edge12
  have h14 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 13) h13 seed23_edge13
  have h15 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 14) h14 seed23_edge14
  have h16 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 15) h15 seed23_edge15
  have h17 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 16) h16 seed23_edge16
  have h18 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 17) h17 seed23_edge17
  have h19 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 18) h18 seed23_edge18
  have h20 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 19) h19 seed23_edge19
  have h21 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 20) h20 seed4_edge20
  have h22 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 21) h21 seed4_edge21
  have h23 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 22) h22 seed4_edge22
  have h24 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 23) h23 seed4_edge23
  have h25 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 24) h24 seed4_edge24
  have h26 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 25) h25 seed4_edge25
  have h27 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 26) h26 seed4_edge26
  have h28 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 27) h27 seed4_edge27
  have h29 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 28) h28 seed4_edge28
  have h30 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 29) h29 seed4_edge29
  have h31 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 30) h30 seed4_edge30
  have h32 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 31) h31 seed4_edge31
  have h33 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 32) h32 seed4_edge32
  have h34 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 33) h33 seed4_edge33
  have h35 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 34) h34 seed4_edge34
  have h36 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 35) h35 seed4_edge35
  have h37 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 36) h36 seed4_edge36
  have h38 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 37) h37 seed4_edge37
  have h39 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 38) h38 seed4_edge38
  have h40 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 39) h39 seed4_edge39
  have h41 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 40) h40 seed4_edge40
  have h42 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 41) h41 seed4_edge41
  have h43 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 42) h42 seed4_edge42
  have h44 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 43) h43 seed4_edge43
  have h45 := layers_mem_succ (S := [[17,4,15,18,16,8]]) (n := 44) h44 seed4_edge44
  exact h45

theorem seed27_relaxed_nonempty :
    layers [[17,4,15,18,16,8]] 45 ≠ [] :=
  layers_ne_nil_of_mem seed27_relaxed_endpoint

#print axioms seed27_relaxed_endpoint
#print axioms seed27_relaxed_nonempty
end N228RootPrefix1741518Positive
