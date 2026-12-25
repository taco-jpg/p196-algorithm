import P196.FoldedDFAMonitor.Native22Refutation.SavedRup20283Literal
import P196.FoldedDFAMonitor.Native22Refutation.SavedLocalBindings

/-! Exact binding for original saved action20283, learned index820.
The accepted donor transport for20283 is reused by fixed variable labels.
All186 ordered hints are original compactCore clauses. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20283Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def donorRename (v : Nat) : Nat :=
  v

def savedIndex : Fin 11649 := ⟨820, by decide⟩

theorem formula_exact :
    SavedLocalBindings.localFormula savedIndex =
      CNF.relabel donorRename SavedRup20283Literal.literalFormula := by
  decide +kernel

theorem local_unsat :
    CNF.Unsat (SavedLocalBindings.localFormula savedIndex) := by
  rw [formula_exact]
  exact CNF.unsat_relabel donorRename SavedRup20283Literal.literal_unsat

theorem hint_indices_exact :
    savedHintIndices savedIndex = [271, 5759, 9576, 9582, 9584, 9585, 9592, 10605, 5758, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 25, 18, 104, 125, 10648, 10649, 15814, 15815, 18212] := by
  decide +kernel

theorem hint_indices_initial :
    ∀ k ∈ savedHintIndices savedIndex, k < 19462 := by
  rw [hint_indices_exact]
  decide +kernel

theorem compactCore_entails :
    EntailsClause compactCore (learnedClause savedIndex) := by
  apply entails_of_local_unsat
    (hints := (savedHintIndices savedIndex).map savedClause)
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    exact savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩
  · exact local_unsat

#print axioms formula_exact
#print axioms local_unsat
#print axioms hint_indices_exact
#print axioms hint_indices_initial
#print axioms compactCore_entails
end Agent104.DFASafety.Native22Refutation.SavedRup20283Original

/-! Exact binding for original saved action20284, learned index821.
The accepted donor transport for20283 is reused by fixed variable labels.
All186 ordered hints are original compactCore clauses. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20284Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def donorRename (v : Nat) : Nat :=
  if v = 3837 then 3838 else if v = 5020 then 5021 else if v = 5384 then 5363 else if v = 8058 then 8009 else v

def savedIndex : Fin 11649 := ⟨821, by decide⟩

theorem formula_exact :
    SavedLocalBindings.localFormula savedIndex =
      CNF.relabel donorRename SavedRup20283Literal.literalFormula := by
  decide +kernel

theorem local_unsat :
    CNF.Unsat (SavedLocalBindings.localFormula savedIndex) := by
  rw [formula_exact]
  exact CNF.unsat_relabel donorRename SavedRup20283Literal.literal_unsat

theorem hint_indices_exact :
    savedHintIndices savedIndex = [271, 5675, 9577, 9582, 9584, 9585, 9592, 10605, 5674, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 25, 18, 104, 125, 10648, 10649, 15814, 15815, 18213] := by
  decide +kernel

theorem hint_indices_initial :
    ∀ k ∈ savedHintIndices savedIndex, k < 19462 := by
  rw [hint_indices_exact]
  decide +kernel

theorem compactCore_entails :
    EntailsClause compactCore (learnedClause savedIndex) := by
  apply entails_of_local_unsat
    (hints := (savedHintIndices savedIndex).map savedClause)
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    exact savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩
  · exact local_unsat

#print axioms formula_exact
#print axioms local_unsat
#print axioms hint_indices_exact
#print axioms hint_indices_initial
#print axioms compactCore_entails
end Agent104.DFASafety.Native22Refutation.SavedRup20284Original

/-! Exact binding for original saved action20285, learned index822.
The accepted donor transport for20283 is reused by fixed variable labels.
All186 ordered hints are original compactCore clauses. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20285Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def donorRename (v : Nat) : Nat :=
  if v = 3837 then 3839 else if v = 5020 then 5022 else if v = 5384 then 4982 else if v = 8058 then 6850 else v

def savedIndex : Fin 11649 := ⟨822, by decide⟩

theorem formula_exact :
    SavedLocalBindings.localFormula savedIndex =
      CNF.relabel donorRename SavedRup20283Literal.literalFormula := by
  decide +kernel

theorem local_unsat :
    CNF.Unsat (SavedLocalBindings.localFormula savedIndex) := by
  rw [formula_exact]
  exact CNF.unsat_relabel donorRename SavedRup20283Literal.literal_unsat

theorem hint_indices_exact :
    savedHintIndices savedIndex = [271, 3676, 9578, 9582, 9584, 9585, 9592, 10605, 3675, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 25, 18, 104, 125, 10648, 10649, 15814, 15815, 18214] := by
  decide +kernel

theorem hint_indices_initial :
    ∀ k ∈ savedHintIndices savedIndex, k < 19462 := by
  rw [hint_indices_exact]
  decide +kernel

theorem compactCore_entails :
    EntailsClause compactCore (learnedClause savedIndex) := by
  apply entails_of_local_unsat
    (hints := (savedHintIndices savedIndex).map savedClause)
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    exact savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩
  · exact local_unsat

#print axioms formula_exact
#print axioms local_unsat
#print axioms hint_indices_exact
#print axioms hint_indices_initial
#print axioms compactCore_entails
end Agent104.DFASafety.Native22Refutation.SavedRup20285Original

/-! Exact binding for original saved action20286, learned index823.
The accepted donor transport for20283 is reused by fixed variable labels.
All186 ordered hints are original compactCore clauses. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20286Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def donorRename (v : Nat) : Nat :=
  if v = 3837 then 3840 else if v = 5020 then 5023 else if v = 5384 then 4961 else if v = 8058 then 6813 else v

def savedIndex : Fin 11649 := ⟨823, by decide⟩

theorem formula_exact :
    SavedLocalBindings.localFormula savedIndex =
      CNF.relabel donorRename SavedRup20283Literal.literalFormula := by
  decide +kernel

theorem local_unsat :
    CNF.Unsat (SavedLocalBindings.localFormula savedIndex) := by
  rw [formula_exact]
  exact CNF.unsat_relabel donorRename SavedRup20283Literal.literal_unsat

theorem hint_indices_exact :
    savedHintIndices savedIndex = [271, 3607, 9579, 9582, 9584, 9585, 9592, 10605, 3606, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 25, 18, 104, 125, 10648, 10649, 15814, 15815, 18215] := by
  decide +kernel

theorem hint_indices_initial :
    ∀ k ∈ savedHintIndices savedIndex, k < 19462 := by
  rw [hint_indices_exact]
  decide +kernel

theorem compactCore_entails :
    EntailsClause compactCore (learnedClause savedIndex) := by
  apply entails_of_local_unsat
    (hints := (savedHintIndices savedIndex).map savedClause)
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    exact savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩
  · exact local_unsat

#print axioms formula_exact
#print axioms local_unsat
#print axioms hint_indices_exact
#print axioms hint_indices_initial
#print axioms compactCore_entails
end Agent104.DFASafety.Native22Refutation.SavedRup20286Original

/-! Exact binding for original saved action20287, learned index824.
The accepted donor transport for20283 is reused by fixed variable labels.
All186 ordered hints are original compactCore clauses. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20287Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def donorRename (v : Nat) : Nat :=
  if v = 3837 then 3841 else if v = 5020 then 5024 else if v = 5384 then 5081 else if v = 8058 then 7236 else v

def savedIndex : Fin 11649 := ⟨824, by decide⟩

theorem formula_exact :
    SavedLocalBindings.localFormula savedIndex =
      CNF.relabel donorRename SavedRup20283Literal.literalFormula := by
  decide +kernel

theorem local_unsat :
    CNF.Unsat (SavedLocalBindings.localFormula savedIndex) := by
  rw [formula_exact]
  exact CNF.unsat_relabel donorRename SavedRup20283Literal.literal_unsat

theorem hint_indices_exact :
    savedHintIndices savedIndex = [271, 4356, 9580, 9582, 9584, 9585, 9592, 10605, 4355, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 25, 18, 104, 125, 10648, 10649, 15814, 15815, 18216] := by
  decide +kernel

theorem hint_indices_initial :
    ∀ k ∈ savedHintIndices savedIndex, k < 19462 := by
  rw [hint_indices_exact]
  decide +kernel

theorem compactCore_entails :
    EntailsClause compactCore (learnedClause savedIndex) := by
  apply entails_of_local_unsat
    (hints := (savedHintIndices savedIndex).map savedClause)
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    exact savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩
  · exact local_unsat

#print axioms formula_exact
#print axioms local_unsat
#print axioms hint_indices_exact
#print axioms hint_indices_initial
#print axioms compactCore_entails
end Agent104.DFASafety.Native22Refutation.SavedRup20287Original

/-! Exact binding for original saved action20288, learned index825.
The accepted donor transport for20283 is reused by fixed variable labels.
All186 ordered hints are original compactCore clauses. -/
namespace Agent104.DFASafety.Native22Refutation.SavedRup20288Original
open Std.Sat
open RupComposition SavedTraceAccess SavedTraceAssembly
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def donorRename (v : Nat) : Nat :=
  if v = 3837 then 3842 else if v = 5020 then 5025 else if v = 5384 then 5047 else if v = 8058 then 7338 else v

def savedIndex : Fin 11649 := ⟨825, by decide⟩

theorem formula_exact :
    SavedLocalBindings.localFormula savedIndex =
      CNF.relabel donorRename SavedRup20283Literal.literalFormula := by
  decide +kernel

theorem local_unsat :
    CNF.Unsat (SavedLocalBindings.localFormula savedIndex) := by
  rw [formula_exact]
  exact CNF.unsat_relabel donorRename SavedRup20283Literal.literal_unsat

theorem hint_indices_exact :
    savedHintIndices savedIndex = [271, 4536, 9581, 9582, 9584, 9585, 9592, 10605, 4535, 896, 897, 898, 899, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 2162, 2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 938, 939, 940, 941, 942, 943, 944, 945, 946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 917, 918, 919, 920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 2199, 2200, 2201, 2202, 2203, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 25, 18, 104, 125, 10648, 10649, 15814, 15815, 18217] := by
  decide +kernel

theorem hint_indices_initial :
    ∀ k ∈ savedHintIndices savedIndex, k < 19462 := by
  rw [hint_indices_exact]
  decide +kernel

theorem compactCore_entails :
    EntailsClause compactCore (learnedClause savedIndex) := by
  apply entails_of_local_unsat
    (hints := (savedHintIndices savedIndex).map savedClause)
  · intro d hd
    rcases List.mem_map.mp hd with ⟨k, hk, rfl⟩
    exact savedClause_initial_entailed ⟨k, hint_indices_initial k hk⟩
  · exact local_unsat

#print axioms formula_exact
#print axioms local_unsat
#print axioms hint_indices_exact
#print axioms hint_indices_initial
#print axioms compactCore_entails
end Agent104.DFASafety.Native22Refutation.SavedRup20288Original
