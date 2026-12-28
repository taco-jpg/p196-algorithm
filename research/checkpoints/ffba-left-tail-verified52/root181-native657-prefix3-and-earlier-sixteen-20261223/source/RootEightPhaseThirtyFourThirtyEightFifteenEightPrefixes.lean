import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixTables

/-! Necessary prefixes for the actual late fifteen/eight route.
The complete phase38/36/34 equations retain their terminal pads. The finite
certificates are consumed through the arbitrary-word prefix cover theorem;
a retained prefix is not an assertion that a physical extension exists. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyFourThirtyEightFifteenEightPrefixes
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def phase38Config : PrefixConfig :=
  ⟨0,1,0,7,false,[[6,6,8,12,14]],[0,1],[]⟩

def phase36Config : PrefixConfig :=
  ⟨0,0,0,3,false,[[7,5,2,11,18]],[0,1],[]⟩

def phase34Config : PrefixConfig :=
  ⟨0,1,1,1,false,[[12,9,10]],[0,1],[]⟩

def phase39Targets : List (List Nat) :=
  [[11,6,11,13,15,8,9],
    [11,6,11,13,15,8,10],
    [11,6,11,13,15,8,14]]

def phase37TailTrie : DigitTrie :=
  .node false [(6, .node false [(6, .node false [(8, .node false [(12, .node false [(14, .node false [(8, .node false [(9, .node true [ ]),(10, .node true [ ]),(12, .node true [ ]),(14, .node true [ ]),(15, .node true [ ]),(17, .node true [ ]) ]) ]) ]) ]) ]) ]) ]

def phase35Trie : DigitTrie :=
  .node false [(7, .node false [(5, .node false [(2, .node false [(11, .node false [(18, .node false [(12, .node false [(1, .node false [(3, .node true [ ]),(4, .node true [ ]),(7, .node true [ ]),(8, .node true [ ]),(9, .node true [ ]) ]),(5, .node false [(13, .node true [ ]),(17, .node true [ ]),(18, .node true [ ]) ]) ]),(16, .node false [(11, .node false [(2, .node true [ ]),(3, .node true [ ]),(4, .node true [ ]),(7, .node true [ ]),(8, .node true [ ]),(9, .node true [ ]) ]),(15, .node false [(12, .node true [ ]),(13, .node true [ ]),(17, .node true [ ]),(18, .node true [ ]) ]) ]) ]) ]) ]) ]) ]) ]

def phase35TwelveTargets : List (List Nat) :=
  [[7,5,2,11,18,12,1,3],
    [7,5,2,11,18,12,1,4],
    [7,5,2,11,18,12,1,7],
    [7,5,2,11,18,12,1,8],
    [7,5,2,11,18,12,1,9],
    [7,5,2,11,18,12,5,13],
    [7,5,2,11,18,12,5,17],
    [7,5,2,11,18,12,5,18]]

theorem phase38_prefix_certificate :
    inverseCheck phase38Config phase39Targets phase37TailTrie=true := by
  decide

theorem phase36_prefix_certificate :
    inverseCheck phase36Config
      ((trieWords 7 phase37TailTrie).map (8::·)) phase35Trie=true := by
  decide

theorem phase34_twelve_empty_certificate :
    inverseCheck phase34Config phase35TwelveTargets emptyTrie=true := by
  decide

theorem phase35_sixteen_or_twelve_certificate :
    (trieWords 8 phase35Trie).all (fun xs =>
      decide (xs.tail.tail.tail.tail.tail.headD 0=16 ∨
        xs∈phase35TwelveTargets))=true := by
  decide

private theorem bit_mem (r : Nat) (hr : r≤1) :
    r∈([0,1]:List Nat) := by
  have hs : r=0 ∨ r=1 := by omega
  rcases hs with rfl|rfl <;> decide

private theorem split_map_prefix (F Y S : List Nat) (n : Nat)
    (h : F=Y++S) : F=Y.take n++(Y.drop n++S) := by
  calc
    F=Y++S := h
    _=(Y.take n++Y.drop n)++S :=
      congrArg (fun Z : List Nat => Z++S) (List.take_append_drop n Y).symm
    _=Y.take n++(Y.drop n++S) := List.append_assoc _ _ _

/-- The three complete maps force the sixth source cell to be sixteen.
The length premise belongs to the actual phase38 source. No source-length
upper bound, chosen suffix, or existence assertion is introduced. -/
theorem complete_phase34_thirty_eight_sixth_sixteen
    (T V A Z : List Nat) (b : Nat)
    (hT : bounded T) (hV : bounded V) (hA : bounded A)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hD : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hTlen : 7≤T.length)
    (hTseed : ∃ X, T=[6,6,8,12,14]++X)
    (hVseed : ∃ X, V=[7,5,2,11,18]++X)
    (hAseed : ∃ X, A=[12,9,10]++X)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (hAr : exitCarry A.reverse 1=1)
    (hb : b=9 ∨ b=10 ∨ b=14)
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,15,8,b]++Z)
    (h36 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T)++[4])
    (h34 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4
        =V++[10]) :
    V.tail.tail.tail.tail.tail.headD 0=16 := by
  have hVlen : 8≤V.length := by
    have hn := congrArg List.length h36
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hAlen : 8≤A.length := by
    have hn := congrArg List.length h34
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have htarget38 : [11,6,11,13,15,8,b]∈phase39Targets := by
    rcases hb with rfl|rfl|rfl <;> decide
  have hRport :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0
        ∈([0,1]:List Nat) :=
    bit_mem _ (exit_bound _ 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx)))
  have hcover38 : T.take 7∈runPrefix phase38Config [11,6,11,13,15,8,b] :=
    run_prefix_cover phase38Config T [6,6,8,12,14]
      [11,6,11,13,15,8,b] Z 0 0 8
      hT hR (by decide) (by decide) (by decide) (by decide)
      hTlen hTseed (by decide) hTr hRport h38
  have hcontains37 := inverse_check_sound phase38Config phase39Targets
    phase37TailTrie phase38_prefix_certificate
    [11,6,11,13,15,8,b] (T.take 7) htarget38 hcover38
  have hwords37 := trie_words_cover (T.take 7) phase37TailTrie hcontains37
  rw [List.length_take_of_le hTlen] at hwords37
  have htarget36 : 8::T.take 7∈
      (trieWords 7 phase37TailTrie).map (8::·) :=
    List.mem_map.mpr ⟨T.take 7,hwords37,rfl⟩
  have hcut36 := split_map_prefix _ (8::T) [4] 8 h36
  change paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T.take 7)++(T.drop 7++[4]) at hcut36
  have hUport :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0
        ∈([0,1]:List Nat) :=
    bit_mem _ (exit_bound _ 0 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx)))
  have hcover36 : V.take 8∈runPrefix phase36Config (8::T.take 7) := by
    have hlen : (phase36Config.prepend++(8::T.take 7)).length≤V.length := by
      simpa only [phase36Config,List.nil_append,List.length_cons,
        List.length_take_of_le hTlen,Nat.reduceAdd] using hVlen
    have hc := run_prefix_cover phase36Config V [7,5,2,11,18]
      (8::T.take 7) (T.drop 7++[4]) 1 0 2
      hV hU (by decide) (by decide) (by decide) (by decide)
      hlen hVseed (by decide) hVr hUport hcut36
    simpa only [phase36Config,List.nil_append,List.length_cons,
      List.length_take_of_le hTlen,Nat.reduceAdd] using hc
  have hcontains35 := inverse_check_sound phase36Config
    ((trieWords 7 phase37TailTrie).map (8::·)) phase35Trie
    phase36_prefix_certificate (8::T.take 7) (V.take 8) htarget36 hcover36
  have hwords35 := trie_words_cover (V.take 8) phase35Trie hcontains35
  rw [List.length_take_of_le hVlen] at hwords35
  have hclass : (V.take 8).tail.tail.tail.tail.tail.headD 0=16 ∨
      V.take 8∈phase35TwelveTargets :=
    of_decide_eq_true
      (List.all_eq_true.mp phase35_sixteen_or_twelve_certificate
        (V.take 8) hwords35)
  rcases hclass with hgood|hbad
  · obtain ⟨E,hword⟩ := hVseed
    rw [hword] at hgood ⊢
    change (E.take 3).headD 0=16 at hgood
    change E.headD 0=16
    cases E <;> exact hgood
  · have hcut34 := split_map_prefix _ V [10] 8 h34
    have hDport :
        exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1
          ∈([0,1]:List Nat) :=
      bit_mem _ (exit_bound _ 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx)))
    have hcover34 : A.take 8∈runPrefix phase34Config (V.take 8) := by
      have hlen : (phase34Config.prepend++V.take 8).length≤A.length := by
        simpa only [phase34Config,List.nil_append,
          List.length_take_of_le hVlen] using hAlen
      have hc := run_prefix_cover phase34Config A [12,9,10]
        (V.take 8) (V.drop 8++[10]) 1 1 4
        hA hD (by decide) (by decide) (by decide) (by decide)
        hlen hAseed (by decide) hAr hDport hcut34
      simpa only [phase34Config,List.nil_append,
        List.length_take_of_le hVlen] using hc
    have hfalse := inverse_check_sound phase34Config phase35TwelveTargets
      emptyTrie phase34_twelve_empty_certificate (V.take 8) (A.take 8)
      hbad hcover34
    have hbadBool : false=true := (trie_contains_empty (A.take 8)).symm.trans hfalse
    cases hbadBool

#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtyEightFifteenEightPrefixes.phase38_prefix_certificate
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtyEightFifteenEightPrefixes.phase36_prefix_certificate
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtyEightFifteenEightPrefixes.phase34_twelve_empty_certificate
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtyEightFifteenEightPrefixes.phase35_sixteen_or_twelve_certificate
#print axioms UniformCapLeftTailDynamics.PhaseThirtyFourThirtyEightFifteenEightPrefixes.complete_phase34_thirty_eight_sixth_sixteen
end UniformCapLeftTailDynamics.PhaseThirtyFourThirtyEightFifteenEightPrefixes
