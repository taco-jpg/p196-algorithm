import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveAnnotatedFiniteCoverage

/-! One complete empty Q5 inverse query from an existing saved DAG.
The saved row count is only a generation guard: each proof uses exact
one-cell transition completeness and earlier child coverage.
No recursive inverse reduction or new inverse query is performed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open EarlyOddCarryAnnotatedPredecessors PhaseFiveAnnotatedFiniteCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q5SavedAnnotatedEmptyQuery10

theorem local_edges_0 :
    prefixPortTransitions 0 [] 1 0 0 0 1=[] := by
  decide +kernel

theorem local_edges_1 :
    prefixPortTransitions 0 [] 1 0 0 1 2=[] := by
  decide +kernel

theorem local_edges_2 :
    prefixPortTransitions 0 [] 0 0 0 0 1=[] := by
  decide +kernel

theorem local_edges_3 :
    prefixPortTransitions 0 [] 0 0 0 1 2=[] := by
  decide +kernel

theorem local_edges_4 :
    prefixPortTransitions 0 [] 1 0 1 0 1=[] := by
  decide +kernel

theorem local_edges_5 :
    prefixPortTransitions 0 [] 1 0 1 1 2=[] := by
  decide +kernel

theorem local_edges_6 :
    prefixPortTransitions 0 [] 0 0 1 0 1=[] := by
  decide +kernel

theorem local_edges_7 :
    prefixPortTransitions 0 [] 0 0 1 1 2=[] := by
  decide +kernel

theorem local_edges_8 :
    prefixPortTransitions 16 [] 0 0 0 0 6=[] := by
  decide +kernel

theorem local_edges_9 :
    prefixPortTransitions 8 [] 0 0 1 1 0=[] := by
  decide +kernel

theorem local_edges_10 :
    prefixPortTransitions 16 [] 0 0 0 1 7=[(4,1,1)] := by
  decide +kernel

theorem local_edges_11 :
    prefixPortTransitions 12 [] 0 0 0 0 6=[(3,0,0),(3,0,1)] := by
  decide +kernel

theorem local_edges_12 :
    prefixPortTransitions 16 [] 0 1 1 0 5=[] := by
  decide +kernel

theorem local_edges_13 :
    prefixPortTransitions 16 [] 0 1 1 1 6=[] := by
  decide +kernel

theorem local_edges_14 :
    prefixPortTransitions 12 [] 0 0 0 1 7=[(7,1,0),(7,1,1)] := by
  decide +kernel

theorem local_edges_15 :
    prefixPortTransitions 13 [] 0 0 0 0 7=[(3,0,0),(3,0,1)] := by
  decide +kernel

theorem local_edges_16 :
    prefixPortTransitions 16 [] 1 0 0 0 6=[] := by
  decide +kernel

theorem local_edges_17 :
    prefixPortTransitions 1 [] 0 0 0 0 2=[] := by
  decide +kernel

theorem local_edges_18 :
    prefixPortTransitions 1 [] 0 0 0 1 3=[] := by
  decide +kernel

theorem local_edges_19 :
    prefixPortTransitions 2 [] 0 0 0 0 0=[(1,0,0),(1,0,1)] := by
  decide +kernel

theorem local_edges_20 :
    prefixPortTransitions 11 [] 0 1 1 0 9=[(10,1,0),(10,1,1)] := by
  decide +kernel

theorem local_edges_21 :
    prefixPortTransitions 11 [] 1 1 1 0 9=[(10,0,0),(10,0,1)] := by
  decide +kernel

theorem local_edges_22 :
    prefixPortTransitions 1 [] 0 1 1 0 1=[(9,1,0),(14,1,0)] := by
  decide +kernel

theorem local_edges_23 :
    prefixPortTransitions 1 [] 0 1 1 1 2=[] := by
  decide +kernel

theorem local_edges_24 :
    prefixPortTransitions 2 [] 0 0 0 1 1=[(5,1,0),(5,1,1)] := by
  decide +kernel

theorem local_edges_25 :
    prefixPortTransitions 9 [] 0 1 0 0 8=[(0,0,0),(0,0,1)] := by
  decide +kernel

theorem local_edges_26 :
    prefixPortTransitions 11 [] 1 1 0 0 9=[(0,0,0),(0,0,1)] := by
  decide +kernel

theorem local_edges_27 :
    prefixPortTransitions 1 [] 1 1 1 0 1=[(14,0,0)] := by
  decide +kernel

theorem local_edges_28 :
    prefixPortTransitions 1 [] 1 1 1 1 2=[] := by
  decide +kernel

theorem local_edges_29 :
    prefixPortTransitions 2 [] 0 1 1 1 0=[(15,1,0),(15,1,1)] := by
  decide +kernel

theorem local_edges_30 :
    prefixPortTransitions 9 [] 0 1 0 1 9=[(4,1,1)] := by
  decide +kernel

theorem local_edges_31 :
    prefixPortTransitions 8 [] 0 0 0 1 0=[(9,0,0),(9,0,1)] := by
  decide +kernel

theorem local_edges_32 :
    prefixPortTransitions 1 [] 0 0 1 0 2=[] := by
  decide +kernel

theorem local_edges_33 :
    prefixPortTransitions 1 [] 0 0 1 1 3=[] := by
  decide +kernel

theorem local_edges_34 :
    prefixPortTransitions 2 [] 1 0 0 0 0=[(0,1,0),(0,1,1)] := by
  decide +kernel

theorem local_edges_35 :
    prefixPortTransitions 1 [] 0 1 0 0 1=[(4,1,0)] := by
  decide +kernel

theorem local_edges_36 :
    prefixPortTransitions 1 [] 0 1 0 1 2=[] := by
  decide +kernel

theorem local_edges_37 :
    prefixPortTransitions 2 [] 1 0 0 1 1=[(5,0,0),(5,0,1)] := by
  decide +kernel

theorem local_edges_38 :
    prefixPortTransitions 9 [] 0 1 1 0 8=[(10,0,0),(10,0,1)] := by
  decide +kernel

theorem local_edges_39 :
    prefixPortTransitions 11 [] 0 1 0 0 9=[(0,1,0),(0,1,1)] := by
  decide +kernel

theorem local_edges_40 :
    prefixPortTransitions 1 [] 1 1 0 0 1=[(4,0,0),(9,0,0)] := by
  decide +kernel

theorem local_edges_41 :
    prefixPortTransitions 1 [] 1 1 0 1 2=[] := by
  decide +kernel

theorem local_edges_42 :
    prefixPortTransitions 2 [] 1 1 1 1 0=[(15,0,0),(15,0,1)] := by
  decide +kernel

theorem local_edges_43 :
    prefixPortTransitions 9 [] 0 1 1 1 9=[(9,1,1),(14,1,1)] := by
  decide +kernel

theorem local_edges_44 :
    prefixPortTransitions 8 [] 1 0 0 1 0=[(8,1,0),(8,1,1)] := by
  decide +kernel

theorem local_edges_45 :
    prefixPortTransitions 16 [] 1 0 0 1 7=[(4,0,1),(9,0,1)] := by
  decide +kernel

theorem local_edges_46 :
    prefixPortTransitions 12 [] 0 1 1 0 5=[(13,0,0),(13,0,1)] := by
  decide +kernel

theorem local_edges_47 :
    prefixPortTransitions 16 [] 1 1 1 0 5=[] := by
  decide +kernel

theorem local_edges_48 :
    prefixPortTransitions 16 [] 1 1 1 1 6=[] := by
  decide +kernel

theorem local_edges_49 :
    prefixPortTransitions 12 [] 0 1 1 1 6=[(17,1,0),(17,1,1)] := by
  decide +kernel

theorem local_edges_50 :
    prefixPortTransitions 13 [] 0 0 0 1 8=[(7,1,0),(7,1,1)] := by
  decide +kernel

theorem local_edges_51 :
    prefixPortTransitions 8 [] 1 0 0 0 1=[(3,0,0),(3,0,1)] := by
  decide +kernel

theorem local_edges_52 :
    prefixPortTransitions 16 [] 0 0 1 0 6=[] := by
  decide +kernel

theorem local_edges_53 :
    prefixPortTransitions 1 [] 1 0 1 0 2=[] := by
  decide +kernel

theorem local_edges_54 :
    prefixPortTransitions 1 [] 1 0 1 1 3=[] := by
  decide +kernel

theorem local_edges_55 :
    prefixPortTransitions 2 [] 1 0 1 0 0=[(10,1,0),(10,1,1)] := by
  decide +kernel

theorem local_edges_56 :
    prefixPortTransitions 2 [] 1 0 1 1 1=[(15,0,0),(15,0,1)] := by
  decide +kernel

theorem local_edges_57 :
    prefixPortTransitions 9 [] 1 1 1 0 8=[(9,1,0),(9,1,1)] := by
  decide +kernel

theorem local_edges_58 :
    prefixPortTransitions 2 [] 1 1 0 1 0=[(5,0,0),(5,0,1)] := by
  decide +kernel

theorem local_edges_59 :
    prefixPortTransitions 9 [] 1 1 1 1 9=[(14,0,1)] := by
  decide +kernel

theorem local_edges_60 :
    prefixPortTransitions 8 [] 1 0 1 1 0=[(18,1,0),(18,1,1)] := by
  decide +kernel

theorem local_edges_61 :
    prefixPortTransitions 16 [] 0 0 1 1 7=[(9,1,1),(14,1,1)] := by
  decide +kernel

theorem local_edges_62 :
    prefixPortTransitions 12 [] 1 0 0 0 6=[(2,1,0),(2,1,1)] := by
  decide +kernel

theorem local_edges_63 :
    prefixPortTransitions 16 [] 0 1 0 0 5=[] := by
  decide +kernel

theorem local_edges_64 :
    prefixPortTransitions 16 [] 0 1 0 1 6=[] := by
  decide +kernel

theorem local_edges_65 :
    prefixPortTransitions 12 [] 1 0 0 1 7=[(7,0,0),(7,0,1)] := by
  decide +kernel

theorem local_edges_66 :
    prefixPortTransitions 13 [] 0 1 1 0 6=[(13,0,0),(13,0,1)] := by
  decide +kernel

theorem local_edges_67 :
    prefixPortTransitions 16 [] 1 0 1 0 6=[] := by
  decide +kernel

theorem local_edges_68 :
    prefixPortTransitions 16 [] 1 0 1 1 7=[(14,0,1)] := by
  decide +kernel

theorem local_edges_69 :
    prefixPortTransitions 12 [] 1 1 1 0 5=[(12,1,0),(12,1,1)] := by
  decide +kernel

theorem local_edges_70 :
    prefixPortTransitions 16 [] 1 1 0 0 5=[] := by
  decide +kernel

theorem local_edges_71 :
    prefixPortTransitions 16 [] 1 1 0 1 6=[] := by
  decide +kernel

theorem local_edges_72 :
    prefixPortTransitions 12 [] 1 1 1 1 6=[(17,0,0),(17,0,1)] := by
  decide +kernel

theorem local_edges_73 :
    prefixPortTransitions 13 [] 0 1 1 1 7=[(17,1,0),(17,1,1)] := by
  decide +kernel

theorem local_edges_74 :
    prefixPortTransitions 8 [] 1 0 0 1 2=[(7,1,0),(7,1,1)] := by
  decide +kernel

theorem saved_node_98_cover :
    PrefixPortCover [0] [] 1 0 0 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 0 [] [] 1 0 0 0 1
    [] (fun _ => False) local_edges_0
    (by intro edge hedge; cases hedge)

theorem saved_node_99_cover :
    PrefixPortCover [0] [] 1 0 0 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 0 [] [] 1 0 0 1 2
    [] (fun _ => False) local_edges_1
    (by intro edge hedge; cases hedge)

theorem saved_node_106_cover :
    PrefixPortCover [0] [] 0 0 0 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 0 [] [] 0 0 0 0 1
    [] (fun _ => False) local_edges_2
    (by intro edge hedge; cases hedge)

theorem saved_node_107_cover :
    PrefixPortCover [0] [] 0 0 0 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 0 [] [] 0 0 0 1 2
    [] (fun _ => False) local_edges_3
    (by intro edge hedge; cases hedge)

theorem saved_node_116_cover :
    PrefixPortCover [0] [] 1 0 1 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 0 [] [] 1 0 1 0 1
    [] (fun _ => False) local_edges_4
    (by intro edge hedge; cases hedge)

theorem saved_node_117_cover :
    PrefixPortCover [0] [] 1 0 1 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 0 [] [] 1 0 1 1 2
    [] (fun _ => False) local_edges_5
    (by intro edge hedge; cases hedge)

theorem saved_node_124_cover :
    PrefixPortCover [0] [] 0 0 1 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 0 [] [] 0 0 1 0 1
    [] (fun _ => False) local_edges_6
    (by intro edge hedge; cases hedge)

theorem saved_node_125_cover :
    PrefixPortCover [0] [] 0 0 1 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 0 [] [] 0 0 1 1 2
    [] (fun _ => False) local_edges_7
    (by intro edge hedge; cases hedge)

theorem saved_node_910_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 0 0 0 0 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 0 0 0 0 6
    [] (fun _ => False) local_edges_8
    (by intro edge hedge; cases hedge)

theorem saved_node_911_cover :
    PrefixPortCover [8,9,2,1,11,0] [] 0 0 1 1 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 8 [9,2,1,11,0] [] 0 0 1 1 0
    [] (fun _ => False) local_edges_9
    (by intro edge hedge; cases hedge)

theorem saved_node_912_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 0 0 0 1 7 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 0 0 0 1 7
    [(4,1,1)] (fun _ => False) local_edges_10
    (List.forall_mem_cons.mpr ⟨saved_node_911_cover,(by intro edge hedge; cases hedge)⟩)

theorem saved_node_913_cover :
    PrefixPortCover [12,16,8,9,2,1,11,0] [] 0 0 0 0 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 12 [16,8,9,2,1,11,0] [] 0 0 0 0 6
    [(3,0,0),(3,0,1)] (fun _ => False) local_edges_11
    (List.forall_mem_cons.mpr ⟨saved_node_910_cover,(List.forall_mem_cons.mpr ⟨saved_node_912_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_914_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 0 1 1 0 5 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 0 1 1 0 5
    [] (fun _ => False) local_edges_12
    (by intro edge hedge; cases hedge)

theorem saved_node_915_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 0 1 1 1 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 0 1 1 1 6
    [] (fun _ => False) local_edges_13
    (by intro edge hedge; cases hedge)

theorem saved_node_916_cover :
    PrefixPortCover [12,16,8,9,2,1,11,0] [] 0 0 0 1 7 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 12 [16,8,9,2,1,11,0] [] 0 0 0 1 7
    [(7,1,0),(7,1,1)] (fun _ => False) local_edges_14
    (List.forall_mem_cons.mpr ⟨saved_node_914_cover,(List.forall_mem_cons.mpr ⟨saved_node_915_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_917_cover :
    PrefixPortCover [13,12,16,8,9,2,1,11,0] [] 0 0 0 0 7 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 13 [12,16,8,9,2,1,11,0] [] 0 0 0 0 7
    [(3,0,0),(3,0,1)] (fun _ => False) local_edges_15
    (List.forall_mem_cons.mpr ⟨saved_node_913_cover,(List.forall_mem_cons.mpr ⟨saved_node_916_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_918_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 1 0 0 0 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 1 0 0 0 6
    [] (fun _ => False) local_edges_16
    (by intro edge hedge; cases hedge)

theorem saved_node_919_cover :
    PrefixPortCover [1,11,0] [] 0 0 0 0 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 0 0 0 0 2
    [] (fun _ => False) local_edges_17
    (by intro edge hedge; cases hedge)

theorem saved_node_920_cover :
    PrefixPortCover [1,11,0] [] 0 0 0 1 3 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 0 0 0 1 3
    [] (fun _ => False) local_edges_18
    (by intro edge hedge; cases hedge)

theorem saved_node_921_cover :
    PrefixPortCover [2,1,11,0] [] 0 0 0 0 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 0 0 0 0 0
    [(1,0,0),(1,0,1)] (fun _ => False) local_edges_19
    (List.forall_mem_cons.mpr ⟨saved_node_919_cover,(List.forall_mem_cons.mpr ⟨saved_node_920_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_922_cover :
    PrefixPortCover [11,0] [] 0 1 1 0 9 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 11 [0] [] 0 1 1 0 9
    [(10,1,0),(10,1,1)] (fun _ => False) local_edges_20
    (List.forall_mem_cons.mpr ⟨saved_node_116_cover,(List.forall_mem_cons.mpr ⟨saved_node_117_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_923_cover :
    PrefixPortCover [11,0] [] 1 1 1 0 9 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 11 [0] [] 1 1 1 0 9
    [(10,0,0),(10,0,1)] (fun _ => False) local_edges_21
    (List.forall_mem_cons.mpr ⟨saved_node_98_cover,(List.forall_mem_cons.mpr ⟨saved_node_99_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_924_cover :
    PrefixPortCover [1,11,0] [] 0 1 1 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 0 1 1 0 1
    [(9,1,0),(14,1,0)] (fun _ => False) local_edges_22
    (List.forall_mem_cons.mpr ⟨saved_node_922_cover,(List.forall_mem_cons.mpr ⟨saved_node_923_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_925_cover :
    PrefixPortCover [1,11,0] [] 0 1 1 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 0 1 1 1 2
    [] (fun _ => False) local_edges_23
    (by intro edge hedge; cases hedge)

theorem saved_node_926_cover :
    PrefixPortCover [2,1,11,0] [] 0 0 0 1 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 0 0 0 1 1
    [(5,1,0),(5,1,1)] (fun _ => False) local_edges_24
    (List.forall_mem_cons.mpr ⟨saved_node_924_cover,(List.forall_mem_cons.mpr ⟨saved_node_925_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_927_cover :
    PrefixPortCover [9,2,1,11,0] [] 0 1 0 0 8 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 9 [2,1,11,0] [] 0 1 0 0 8
    [(0,0,0),(0,0,1)] (fun _ => False) local_edges_25
    (List.forall_mem_cons.mpr ⟨saved_node_921_cover,(List.forall_mem_cons.mpr ⟨saved_node_926_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_928_cover :
    PrefixPortCover [11,0] [] 1 1 0 0 9 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 11 [0] [] 1 1 0 0 9
    [(0,0,0),(0,0,1)] (fun _ => False) local_edges_26
    (List.forall_mem_cons.mpr ⟨saved_node_106_cover,(List.forall_mem_cons.mpr ⟨saved_node_107_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_929_cover :
    PrefixPortCover [1,11,0] [] 1 1 1 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 1 1 1 0 1
    [(14,0,0)] (fun _ => False) local_edges_27
    (List.forall_mem_cons.mpr ⟨saved_node_928_cover,(by intro edge hedge; cases hedge)⟩)

theorem saved_node_930_cover :
    PrefixPortCover [1,11,0] [] 1 1 1 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 1 1 1 1 2
    [] (fun _ => False) local_edges_28
    (by intro edge hedge; cases hedge)

theorem saved_node_931_cover :
    PrefixPortCover [2,1,11,0] [] 0 1 1 1 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 0 1 1 1 0
    [(15,1,0),(15,1,1)] (fun _ => False) local_edges_29
    (List.forall_mem_cons.mpr ⟨saved_node_929_cover,(List.forall_mem_cons.mpr ⟨saved_node_930_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_932_cover :
    PrefixPortCover [9,2,1,11,0] [] 0 1 0 1 9 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 9 [2,1,11,0] [] 0 1 0 1 9
    [(4,1,1)] (fun _ => False) local_edges_30
    (List.forall_mem_cons.mpr ⟨saved_node_931_cover,(by intro edge hedge; cases hedge)⟩)

theorem saved_node_933_cover :
    PrefixPortCover [8,9,2,1,11,0] [] 0 0 0 1 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 8 [9,2,1,11,0] [] 0 0 0 1 0
    [(9,0,0),(9,0,1)] (fun _ => False) local_edges_31
    (List.forall_mem_cons.mpr ⟨saved_node_927_cover,(List.forall_mem_cons.mpr ⟨saved_node_932_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_934_cover :
    PrefixPortCover [1,11,0] [] 0 0 1 0 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 0 0 1 0 2
    [] (fun _ => False) local_edges_32
    (by intro edge hedge; cases hedge)

theorem saved_node_935_cover :
    PrefixPortCover [1,11,0] [] 0 0 1 1 3 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 0 0 1 1 3
    [] (fun _ => False) local_edges_33
    (by intro edge hedge; cases hedge)

theorem saved_node_936_cover :
    PrefixPortCover [2,1,11,0] [] 1 0 0 0 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 1 0 0 0 0
    [(0,1,0),(0,1,1)] (fun _ => False) local_edges_34
    (List.forall_mem_cons.mpr ⟨saved_node_934_cover,(List.forall_mem_cons.mpr ⟨saved_node_935_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_937_cover :
    PrefixPortCover [1,11,0] [] 0 1 0 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 0 1 0 0 1
    [(4,1,0)] (fun _ => False) local_edges_35
    (List.forall_mem_cons.mpr ⟨saved_node_922_cover,(by intro edge hedge; cases hedge)⟩)

theorem saved_node_938_cover :
    PrefixPortCover [1,11,0] [] 0 1 0 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 0 1 0 1 2
    [] (fun _ => False) local_edges_36
    (by intro edge hedge; cases hedge)

theorem saved_node_939_cover :
    PrefixPortCover [2,1,11,0] [] 1 0 0 1 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 1 0 0 1 1
    [(5,0,0),(5,0,1)] (fun _ => False) local_edges_37
    (List.forall_mem_cons.mpr ⟨saved_node_937_cover,(List.forall_mem_cons.mpr ⟨saved_node_938_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_940_cover :
    PrefixPortCover [9,2,1,11,0] [] 0 1 1 0 8 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 9 [2,1,11,0] [] 0 1 1 0 8
    [(10,0,0),(10,0,1)] (fun _ => False) local_edges_38
    (List.forall_mem_cons.mpr ⟨saved_node_936_cover,(List.forall_mem_cons.mpr ⟨saved_node_939_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_941_cover :
    PrefixPortCover [11,0] [] 0 1 0 0 9 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 11 [0] [] 0 1 0 0 9
    [(0,1,0),(0,1,1)] (fun _ => False) local_edges_39
    (List.forall_mem_cons.mpr ⟨saved_node_124_cover,(List.forall_mem_cons.mpr ⟨saved_node_125_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_942_cover :
    PrefixPortCover [1,11,0] [] 1 1 0 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 1 1 0 0 1
    [(4,0,0),(9,0,0)] (fun _ => False) local_edges_40
    (List.forall_mem_cons.mpr ⟨saved_node_941_cover,(List.forall_mem_cons.mpr ⟨saved_node_928_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_943_cover :
    PrefixPortCover [1,11,0] [] 1 1 0 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 1 1 0 1 2
    [] (fun _ => False) local_edges_41
    (by intro edge hedge; cases hedge)

theorem saved_node_944_cover :
    PrefixPortCover [2,1,11,0] [] 1 1 1 1 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 1 1 1 1 0
    [(15,0,0),(15,0,1)] (fun _ => False) local_edges_42
    (List.forall_mem_cons.mpr ⟨saved_node_942_cover,(List.forall_mem_cons.mpr ⟨saved_node_943_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_945_cover :
    PrefixPortCover [9,2,1,11,0] [] 0 1 1 1 9 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 9 [2,1,11,0] [] 0 1 1 1 9
    [(9,1,1),(14,1,1)] (fun _ => False) local_edges_43
    (List.forall_mem_cons.mpr ⟨saved_node_931_cover,(List.forall_mem_cons.mpr ⟨saved_node_944_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_946_cover :
    PrefixPortCover [8,9,2,1,11,0] [] 1 0 0 1 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 8 [9,2,1,11,0] [] 1 0 0 1 0
    [(8,1,0),(8,1,1)] (fun _ => False) local_edges_44
    (List.forall_mem_cons.mpr ⟨saved_node_940_cover,(List.forall_mem_cons.mpr ⟨saved_node_945_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_947_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 1 0 0 1 7 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 1 0 0 1 7
    [(4,0,1),(9,0,1)] (fun _ => False) local_edges_45
    (List.forall_mem_cons.mpr ⟨saved_node_933_cover,(List.forall_mem_cons.mpr ⟨saved_node_946_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_948_cover :
    PrefixPortCover [12,16,8,9,2,1,11,0] [] 0 1 1 0 5 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 12 [16,8,9,2,1,11,0] [] 0 1 1 0 5
    [(13,0,0),(13,0,1)] (fun _ => False) local_edges_46
    (List.forall_mem_cons.mpr ⟨saved_node_918_cover,(List.forall_mem_cons.mpr ⟨saved_node_947_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_949_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 1 1 1 0 5 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 1 1 1 0 5
    [] (fun _ => False) local_edges_47
    (by intro edge hedge; cases hedge)

theorem saved_node_950_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 1 1 1 1 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 1 1 1 1 6
    [] (fun _ => False) local_edges_48
    (by intro edge hedge; cases hedge)

theorem saved_node_951_cover :
    PrefixPortCover [12,16,8,9,2,1,11,0] [] 0 1 1 1 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 12 [16,8,9,2,1,11,0] [] 0 1 1 1 6
    [(17,1,0),(17,1,1)] (fun _ => False) local_edges_49
    (List.forall_mem_cons.mpr ⟨saved_node_949_cover,(List.forall_mem_cons.mpr ⟨saved_node_950_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_952_cover :
    PrefixPortCover [13,12,16,8,9,2,1,11,0] [] 0 0 0 1 8 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 13 [12,16,8,9,2,1,11,0] [] 0 0 0 1 8
    [(7,1,0),(7,1,1)] (fun _ => False) local_edges_50
    (List.forall_mem_cons.mpr ⟨saved_node_948_cover,(List.forall_mem_cons.mpr ⟨saved_node_951_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_953_cover :
    PrefixPortCover [8,13,12,16,8,9,2,1,11,0] [] 1 0 0 0 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 8 [13,12,16,8,9,2,1,11,0] [] 1 0 0 0 1
    [(3,0,0),(3,0,1)] (fun _ => False) local_edges_51
    (List.forall_mem_cons.mpr ⟨saved_node_917_cover,(List.forall_mem_cons.mpr ⟨saved_node_952_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_954_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 0 0 1 0 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 0 0 1 0 6
    [] (fun _ => False) local_edges_52
    (by intro edge hedge; cases hedge)

theorem saved_node_955_cover :
    PrefixPortCover [1,11,0] [] 1 0 1 0 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 1 0 1 0 2
    [] (fun _ => False) local_edges_53
    (by intro edge hedge; cases hedge)

theorem saved_node_956_cover :
    PrefixPortCover [1,11,0] [] 1 0 1 1 3 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 1 [11,0] [] 1 0 1 1 3
    [] (fun _ => False) local_edges_54
    (by intro edge hedge; cases hedge)

theorem saved_node_957_cover :
    PrefixPortCover [2,1,11,0] [] 1 0 1 0 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 1 0 1 0 0
    [(10,1,0),(10,1,1)] (fun _ => False) local_edges_55
    (List.forall_mem_cons.mpr ⟨saved_node_955_cover,(List.forall_mem_cons.mpr ⟨saved_node_956_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_958_cover :
    PrefixPortCover [2,1,11,0] [] 1 0 1 1 1 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 1 0 1 1 1
    [(15,0,0),(15,0,1)] (fun _ => False) local_edges_56
    (List.forall_mem_cons.mpr ⟨saved_node_942_cover,(List.forall_mem_cons.mpr ⟨saved_node_943_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_959_cover :
    PrefixPortCover [9,2,1,11,0] [] 1 1 1 0 8 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 9 [2,1,11,0] [] 1 1 1 0 8
    [(9,1,0),(9,1,1)] (fun _ => False) local_edges_57
    (List.forall_mem_cons.mpr ⟨saved_node_957_cover,(List.forall_mem_cons.mpr ⟨saved_node_958_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_960_cover :
    PrefixPortCover [2,1,11,0] [] 1 1 0 1 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 2 [1,11,0] [] 1 1 0 1 0
    [(5,0,0),(5,0,1)] (fun _ => False) local_edges_58
    (List.forall_mem_cons.mpr ⟨saved_node_937_cover,(List.forall_mem_cons.mpr ⟨saved_node_938_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_961_cover :
    PrefixPortCover [9,2,1,11,0] [] 1 1 1 1 9 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 9 [2,1,11,0] [] 1 1 1 1 9
    [(14,0,1)] (fun _ => False) local_edges_59
    (List.forall_mem_cons.mpr ⟨saved_node_960_cover,(by intro edge hedge; cases hedge)⟩)

theorem saved_node_962_cover :
    PrefixPortCover [8,9,2,1,11,0] [] 1 0 1 1 0 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 8 [9,2,1,11,0] [] 1 0 1 1 0
    [(18,1,0),(18,1,1)] (fun _ => False) local_edges_60
    (List.forall_mem_cons.mpr ⟨saved_node_959_cover,(List.forall_mem_cons.mpr ⟨saved_node_961_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_963_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 0 0 1 1 7 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 0 0 1 1 7
    [(9,1,1),(14,1,1)] (fun _ => False) local_edges_61
    (List.forall_mem_cons.mpr ⟨saved_node_911_cover,(List.forall_mem_cons.mpr ⟨saved_node_962_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_964_cover :
    PrefixPortCover [12,16,8,9,2,1,11,0] [] 1 0 0 0 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 12 [16,8,9,2,1,11,0] [] 1 0 0 0 6
    [(2,1,0),(2,1,1)] (fun _ => False) local_edges_62
    (List.forall_mem_cons.mpr ⟨saved_node_954_cover,(List.forall_mem_cons.mpr ⟨saved_node_963_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_965_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 0 1 0 0 5 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 0 1 0 0 5
    [] (fun _ => False) local_edges_63
    (by intro edge hedge; cases hedge)

theorem saved_node_966_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 0 1 0 1 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 0 1 0 1 6
    [] (fun _ => False) local_edges_64
    (by intro edge hedge; cases hedge)

theorem saved_node_967_cover :
    PrefixPortCover [12,16,8,9,2,1,11,0] [] 1 0 0 1 7 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 12 [16,8,9,2,1,11,0] [] 1 0 0 1 7
    [(7,0,0),(7,0,1)] (fun _ => False) local_edges_65
    (List.forall_mem_cons.mpr ⟨saved_node_965_cover,(List.forall_mem_cons.mpr ⟨saved_node_966_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_968_cover :
    PrefixPortCover [13,12,16,8,9,2,1,11,0] [] 0 1 1 0 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 13 [12,16,8,9,2,1,11,0] [] 0 1 1 0 6
    [(13,0,0),(13,0,1)] (fun _ => False) local_edges_66
    (List.forall_mem_cons.mpr ⟨saved_node_964_cover,(List.forall_mem_cons.mpr ⟨saved_node_967_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_969_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 1 0 1 0 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 1 0 1 0 6
    [] (fun _ => False) local_edges_67
    (by intro edge hedge; cases hedge)

theorem saved_node_970_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 1 0 1 1 7 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 1 0 1 1 7
    [(14,0,1)] (fun _ => False) local_edges_68
    (List.forall_mem_cons.mpr ⟨saved_node_946_cover,(by intro edge hedge; cases hedge)⟩)

theorem saved_node_971_cover :
    PrefixPortCover [12,16,8,9,2,1,11,0] [] 1 1 1 0 5 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 12 [16,8,9,2,1,11,0] [] 1 1 1 0 5
    [(12,1,0),(12,1,1)] (fun _ => False) local_edges_69
    (List.forall_mem_cons.mpr ⟨saved_node_969_cover,(List.forall_mem_cons.mpr ⟨saved_node_970_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_972_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 1 1 0 0 5 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 1 1 0 0 5
    [] (fun _ => False) local_edges_70
    (by intro edge hedge; cases hedge)

theorem saved_node_973_cover :
    PrefixPortCover [16,8,9,2,1,11,0] [] 1 1 0 1 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 16 [8,9,2,1,11,0] [] 1 1 0 1 6
    [] (fun _ => False) local_edges_71
    (by intro edge hedge; cases hedge)

theorem saved_node_974_cover :
    PrefixPortCover [12,16,8,9,2,1,11,0] [] 1 1 1 1 6 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 12 [16,8,9,2,1,11,0] [] 1 1 1 1 6
    [(17,0,0),(17,0,1)] (fun _ => False) local_edges_72
    (List.forall_mem_cons.mpr ⟨saved_node_972_cover,(List.forall_mem_cons.mpr ⟨saved_node_973_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_975_cover :
    PrefixPortCover [13,12,16,8,9,2,1,11,0] [] 0 1 1 1 7 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 13 [12,16,8,9,2,1,11,0] [] 0 1 1 1 7
    [(17,1,0),(17,1,1)] (fun _ => False) local_edges_73
    (List.forall_mem_cons.mpr ⟨saved_node_971_cover,(List.forall_mem_cons.mpr ⟨saved_node_974_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_node_976_cover :
    PrefixPortCover [8,13,12,16,8,9,2,1,11,0] [] 1 0 0 1 2 (fun _ => False) := by
  exact prefix_cons_cover_of_edges 8 [13,12,16,8,9,2,1,11,0] [] 1 0 0 1 2
    [(7,1,0),(7,1,1)] (fun _ => False) local_edges_74
    (List.forall_mem_cons.mpr ⟨saved_node_968_cover,(List.forall_mem_cons.mpr ⟨saved_node_975_cover,(by intro edge hedge; cases hedge)⟩)⟩)

theorem saved_query10_inverse_impossible :
    ∀ row, row∈invWithPorts [8,13,12,16,8,9,2,1,11,0] [] 1 0 1 → False := by
  exact inv_with_ports_cover [8,13,12,16,8,9,2,1,11,0] [] 1 0 1 (fun _ => False)
    saved_node_953_cover saved_node_976_cover

theorem saved_query10_filtered_coverage :
    FilteredEndpointCoverage [8,13,12,16,8,9,2,1,11,0] [] 1 0 1 1 [] := by
  intro row hrow _
  exact False.elim (saved_query10_inverse_impossible row hrow)

theorem phase5_saved_query10_exclusion
    (Q : Nat → List Nat) (B : List Nat)
    (hParent : PhaseFiveAnnotatedTerminalPrefix Q B 10) :
    PhaseFiveAnnotatedTerminalPrefix Q B 10 ∧
      (Q 7).take 10≠[8,13,12,16,8,9,2,1,11,0] := by
  refine ⟨hParent,?_⟩
  intro htarget
  have hcover : FilteredEndpointCoverage ((Q 7).take 10) [] 1 0 1 1 [] := by
    simpa only [htarget] using saved_query10_filtered_coverage
  exact phase5_saved_empty_impossible Q B 10 hParent hcover

end Q5SavedAnnotatedEmptyQuery10
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_0
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_1
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_2
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_3
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_4
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_5
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_6
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_7
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_8
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_9
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_10
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_11
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_12
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_13
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_14
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_15
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_16
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_17
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_18
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_19
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_20
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_21
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_22
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_23
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_24
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_25
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_26
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_27
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_28
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_29
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_30
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_31
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_32
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_33
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_34
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_35
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_36
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_37
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_38
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_39
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_40
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_41
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_42
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_43
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_44
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_45
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_46
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_47
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_48
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_49
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_50
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_51
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_52
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_53
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_54
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_55
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_56
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_57
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_58
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_59
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_60
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_61
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_62
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_63
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_64
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_65
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_66
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_67
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_68
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_69
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_70
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_71
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_72
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_73
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.local_edges_74
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_98_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_99_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_106_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_107_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_116_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_117_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_124_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_125_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_910_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_911_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_912_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_913_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_914_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_915_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_916_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_917_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_918_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_919_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_920_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_921_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_922_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_923_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_924_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_925_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_926_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_927_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_928_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_929_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_930_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_931_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_932_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_933_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_934_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_935_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_936_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_937_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_938_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_939_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_940_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_941_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_942_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_943_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_944_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_945_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_946_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_947_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_948_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_949_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_950_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_951_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_952_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_953_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_954_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_955_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_956_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_957_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_958_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_959_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_960_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_961_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_962_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_963_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_964_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_965_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_966_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_967_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_968_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_969_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_970_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_971_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_972_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_973_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_974_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_975_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_node_976_cover
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_query10_inverse_impossible
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.saved_query10_filtered_coverage
#print axioms UniformCapLeftTailDynamics.Q5SavedAnnotatedEmptyQuery10.phase5_saved_query10_exclusion
