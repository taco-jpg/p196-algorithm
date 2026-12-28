import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightFifteenEightTables

/-! The earlier phase30 terminal map rules out the remaining actual
late fifteen/eight sixth-sixteen prefixes. Every inverse-cover call uses
the same complete source word, true reflected inlet, and terminal pad.
The source length has a lower bound only; the suffix is arbitrary. -/
namespace UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseThirtyThirtyEightFifteenEightTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

theorem complete_phase30_thirty_eight_sixteen_impossible
    (T V A X Y Z : List Nat) (b : Nat)
    (hT : bounded T) (hV : bounded V) (hA : bounded A)
    (hX : bounded X) (hY : bounded Y)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hD : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hP : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1))
    (hTlen : 7≤T.length)
    (hTseed : ∃ R, T=[6,6,8,12,14]++R)
    (hVseed : ∃ R, V=[7,5,2,11,18]++R)
    (hAseed : ∃ R, A=[12,9,10]++R)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (hAr : exitCarry A.reverse 1=1)
    (hXr : exitCarry X.reverse 0=0)
    (hYr : exitCarry Y.reverse 1=1)
    (hb : b=9 ∨ b=10 ∨ b=14)
    (hV16 : V.tail.tail.tail.tail.tail.headD 0=16)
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
        =V++[10])
    (h32 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8
        =A++[16])
    (h30 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) 1 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 0) 2
        =6::X) : False := by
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
  have hVlen7 : 7≤V.length := by omega
  have hAlen7 : 7≤A.length := by omega
  have hXlen : 8≤X.length := by
    have hn := congrArg List.length h32
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hXlen7 : 7≤X.length := by omega
  have hYlen : 8≤Y.length := by
    have hn := congrArg List.length h30
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_cons] at hn
    omega
  have hV16take : (V.take 8).tail.tail.tail.tail.tail.headD 0=16 := by
    obtain ⟨E,hword⟩ := hVseed
    rw [hword] at hV16 ⊢
    change E.headD 0=16 at hV16
    change (E.take 3).headD 0=16
    cases E <;> exact hV16
  have hselect : (V.take 8).tail.tail.tail.tail.tail.headD 0=16 →
      (V.take 8).take 7∈phase35SixteenTargets :=
    of_decide_eq_true
      (List.all_eq_true.mp phase35_sixteen_targets_certificate
        (V.take 8) hwords35)
  have htarget34 : V.take 7∈phase35SixteenTargets := by
    simpa only [List.take_take] using hselect hV16take
  have hcut34 := split_map_prefix _ V [10] 7 h34
  have hDport :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1
        ∈([0,1]:List Nat) :=
    bit_mem _ (exit_bound _ 1 (by decide)
      (fun x hx => hD x (List.mem_reverse.mp hx)))
  have hcover34 : A.take 7∈runPrefix phase34Config (V.take 7) := by
    have hlen : (phase34Config.prepend++V.take 7).length≤A.length := by
      simpa only [phase34Config,List.nil_append,
        List.length_take_of_le hVlen7] using hAlen7
    have hc := run_prefix_cover phase34Config A [12,9,10]
      (V.take 7) (V.drop 7++[10]) 1 1 4
      hA hD (by decide) (by decide) (by decide) (by decide)
      hlen hAseed (by decide) hAr hDport hcut34
    simpa only [phase34Config,List.nil_append,
      List.length_take_of_le hVlen7] using hc
  have hcontains33 := inverse_check_sound phase34Config phase35SixteenTargets
    phase33Trie phase34_sixteen_prefix_certificate
    (V.take 7) (A.take 7) htarget34 hcover34
  have hwords33 := trie_words_cover (A.take 7) phase33Trie hcontains33
  rw [List.length_take_of_le hAlen7] at hwords33
  have hcut32 := split_map_prefix _ A [16] 7 h32
  have hNport :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0
        ∈([0,1]:List Nat) :=
    bit_mem _ (exit_bound _ 0 (by decide)
      (fun x hx => hN x (List.mem_reverse.mp hx)))
  have hcover32 : X.take 7∈runPrefix phase32Config (A.take 7) := by
    have hlen : (phase32Config.prepend++A.take 7).length≤X.length := by
      simpa only [phase32Config,List.nil_append,
        List.length_take_of_le hAlen7] using hXlen7
    have hc := run_prefix_cover phase32Config X [] (A.take 7)
      (A.drop 7++[16]) 0 0 8
      hX hN (by decide) (by decide) (by decide) (by decide)
      hlen ⟨X,rfl⟩ (by decide) hXr hNport hcut32
    simpa only [phase32Config,List.nil_append,
      List.length_take_of_le hAlen7] using hc
  have hcontains31 := inverse_check_sound phase32Config
    (trieWords 7 phase33Trie) phase31Trie phase32_prefix_certificate
    (A.take 7) (X.take 7) hwords33 hcover32
  have hwords31 := trie_words_cover (X.take 7) phase31Trie hcontains31
  rw [List.length_take_of_le hXlen7] at hwords31
  have hcut30 := split_map_prefix _ (6::X) [] 8
    (by simpa only [List.append_nil] using h30)
  simp only [List.append_nil] at hcut30
  change paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) 1 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 0) 2
        =(6::X.take 7)++X.drop 7 at hcut30
  have hPport :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 0
        ∈([0,1]:List Nat) :=
    bit_mem _ (exit_bound _ 0 (by decide)
      (fun x hx => hP x (List.mem_reverse.mp hx)))
  have hcover30 : Y.take 8∈runPrefix phase30Config (X.take 7) := by
    have hlen : (phase30Config.prepend++X.take 7).length≤Y.length := by
      simpa only [phase30Config,List.length_append,List.length_cons,
        List.length_nil,List.length_take_of_le hXlen7,Nat.reduceAdd] using hYlen
    have hc := run_prefix_cover phase30Config Y [] (X.take 7) (X.drop 7) 1 0 2
      hY hP (by decide) (by decide) (by decide) (by decide)
      hlen ⟨Y,rfl⟩ (by decide) hYr hPport hcut30
    simpa only [phase30Config,List.length_append,List.length_cons,
      List.length_nil,List.length_take_of_le hXlen7,Nat.reduceAdd] using hc
  have hfalse := inverse_check_sound phase30Config (trieWords 7 phase31Trie)
    emptyTrie phase30_empty_certificate (X.take 7) (Y.take 8) hwords31 hcover30
  have hbad : false=true := (trie_contains_empty (Y.take 8)).symm.trans hfalse
  cases hbad

#print axioms UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightExclusion.complete_phase30_thirty_eight_sixteen_impossible
end UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenEightExclusion
