import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwoThirtyEightTenThirteenPhaseTwentyTwoTables
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightFifteenThreeExclusion

/-! Complete-map inverse cover for the late fifth10/sixth13 alternatives.
The source words have lower length bounds only. Every suffix is arbitrary;
all terminal pads and both reflected ports remain explicit. -/
namespace UniformCapLeftTailDynamics.PhaseTwentyTwoThirtyEightTenThirteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseFourteenThirtySmallOnePrefixTables
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseThirtyThirtyEightFifteenEightTables
open PhaseThirtyThirtyEightTenThirteenBadEightTables
open PhaseTwentyTwoThirtyEightTenThirteenTables
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "late_ten_thirteen_bit_mem" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightFifteenThreeExclusion
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenThreeExclusion.bit_mem))

macro "late_ten_thirteen_split_prefix" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThirtyEightFifteenThreeExclusion
    `UniformCapLeftTailDynamics.PhaseThirtyThirtyEightFifteenThreeExclusion.split_map_prefix))

theorem checked_terminal_prefix_cover
    (cfg : PrefixConfig) (input : List (List Nat)) (out : DigitTrie)
    (X seed target Z : List Nat) (h j t n : Nat)
    (hcheck : inverseCheck cfg input out=true) (htarget : target∈input)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h))
    (hl : cfg.sourceInlet≤1) (hh : h≤1)
    (hi : cfg.residualInlet≤1) (hj : j≤1)
    (hlen : n≤X.length) (htargetlen : (cfg.prepend++target).length=n)
    (hseed : ∃ R, X=seed++R) (hseedmem : seed∈cfg.seeds)
    (hsource : exitCarry X.reverse h=cfg.sourceReverse)
    (hport : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j
        ∈cfg.reflectedPorts)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h)
      cfg.residualInlet j
      (prefixPad cfg (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X cfg.sourceInlet h).reverse j)) t
        =(cfg.prepend++target)++Z) :
    X.take n∈trieWords n out := by
  have hc := run_prefix_cover cfg X seed target Z h j t
    hX hG hl hh hi hj (by simpa only [htargetlen] using hlen)
    hseed hseedmem hsource hport hmap
  rw [htargetlen] at hc
  have ht := inverse_check_sound cfg input out hcheck target (X.take n) htarget hc
  have hw := trie_words_cover (X.take n) out ht
  simpa only [List.length_take_of_le hlen] using hw

theorem complete_phase30_thirty_eight_bad_eighth_impossible
    (T V A X Y Z : List Nat) (b : Nat)
    (hT : bounded T) (hV : bounded V) (hA : bounded A)
    (hX : bounded X) (hY : bounded Y)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hD : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hP : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1))
    (hTlen : 8≤T.length)
    (hTseed : ∃ R, T=[6,6,8,12]++R)
    (hVseed : ∃ R, V=[7,5,2,11,18]++R)
    (hAseed : ∃ R, A=[12,9,10]++R)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (hAr : exitCarry A.reverse 1=1)
    (hXr : exitCarry X.reverse 0=0)
    (hYr : exitCarry Y.reverse 1=1)
    (hb : b=11 ∨ b=12 ∨ b=16)
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,10,13,9,b]++Z)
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
  have hVlen : 9≤V.length := by
    have hn := congrArg List.length h36
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hAlen : 9≤A.length := by
    have hn := congrArg List.length h34
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hXlen : 9≤X.length := by
    have hn := congrArg List.length h32
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hYlen : 9≤Y.length := by
    have hn := congrArg List.length h30
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_cons] at hn
    omega
  have hVlen8 : 8≤V.length := by omega
  have hAlen8 : 8≤A.length := by omega
  have hXlen8 : 8≤X.length := by omega
  have ht38 : [11,6,11,13,10,13,9,b]∈badEightPhase39Targets := by
    rcases hb with rfl | rfl | rfl <;> decide
  have hr38 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => hR x (List.mem_reverse.mp hx)))
  have hw37 := checked_terminal_prefix_cover tenThirteenPhase38Config
    badEightPhase39Targets badEightPhase37Trie T [6,6,8,12]
    [11,6,11,13,10,13,9,b] Z 0 0 8 8
    bad_eight_phase38_certificate ht38 hT hR
    (by decide) (by decide) (by decide) (by decide) hTlen (by decide)
    hTseed (by decide) hTr hr38 h38
  have ht36 : 8::T.take 8∈(trieWords 8 badEightPhase37Trie).map (8::·) :=
    List.mem_map.mpr ⟨T.take 8,hw37,rfl⟩
  have hcut36 := late_ten_thirteen_split_prefix _ (8::T) [4] 9 h36
  change paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T.take 8)++(T.drop 8++[4]) at hcut36
  have hr36 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => hU x (List.mem_reverse.mp hx)))
  have hw35 := checked_terminal_prefix_cover phase36Config
    ((trieWords 8 badEightPhase37Trie).map (8::·)) badEightPhase35Trie
    V [7,5,2,11,18] (8::T.take 8) (T.drop 8++[4]) 1 0 2 9
    bad_eight_phase36_certificate ht36 hV hU
    (by decide) (by decide) (by decide) (by decide) hVlen
    (by simp only [phase36Config,List.nil_append,List.length_cons,
      List.length_take_of_le hTlen,Nat.reduceAdd])
    hVseed (by decide) hVr hr36 hcut36
  have ht34 : V.take 8∈badEightPhase35Targets := by
    have hx : (V.take 9).take 8∈badEightPhase35Targets :=
      of_decide_eq_true (List.all_eq_true.mp bad_eight_phase35_prefix_certificate
        (V.take 9) hw35)
    simpa only [List.take_take] using hx
  have hcut34 := late_ten_thirteen_split_prefix _ V [10] 8 h34
  have hr34 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 1 (by decide) (fun x hx => hD x (List.mem_reverse.mp hx)))
  have hw33 := checked_terminal_prefix_cover phase34Config badEightPhase35Targets
    badEightPhase33Trie A [12,9,10] (V.take 8) (V.drop 8++[10]) 1 1 4 8
    bad_eight_phase34_certificate ht34 hA hD
    (by decide) (by decide) (by decide) (by decide) hAlen8
    (by simp only [phase34Config,List.nil_append,List.length_take_of_le hVlen8])
    hAseed (by decide) hAr hr34 hcut34
  have hcut32 := late_ten_thirteen_split_prefix _ A [16] 8 h32
  have hr32 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => hN x (List.mem_reverse.mp hx)))
  have hw31 := checked_terminal_prefix_cover phase32Config (trieWords 8 badEightPhase33Trie)
    badEightPhase31Trie X [] (A.take 8) (A.drop 8++[16]) 0 0 8 8
    bad_eight_phase32_certificate hw33 hX hN
    (by decide) (by decide) (by decide) (by decide) hXlen8
    (by simp only [phase32Config,List.nil_append,List.length_take_of_le hAlen8])
    ⟨X,rfl⟩ (by decide) hXr hr32 hcut32
  have hcut30 := late_ten_thirteen_split_prefix _ (6::X) [] 9
    (by simpa only [List.append_nil] using h30)
  simp only [List.append_nil] at hcut30
  change paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) 1 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 0) 2
        =(6::X.take 8)++X.drop 8 at hcut30
  have hr30 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => hP x (List.mem_reverse.mp hx)))
  have hw29 := checked_terminal_prefix_cover phase30Config (trieWords 8 badEightPhase31Trie)
    emptyTrie Y [] (X.take 8) (X.drop 8) 1 0 2 9
    bad_eight_phase30_empty_certificate hw31 hY hP
    (by decide) (by decide) (by decide) (by decide) hYlen
    (by simp only [phase30Config,List.length_append,List.length_cons,List.length_nil,
      List.length_take_of_le hXlen8,Nat.reduceAdd])
    ⟨Y,rfl⟩ (by decide) hYr hr30 hcut30
  change Y.take 9∈([]:List (List Nat)) at hw29
  cases hw29

theorem complete_phase22_thirty_eight_thirteen_nine_impossible
    (T V A X Y P27 P25 P23 P21 Z : List Nat) (b : Nat)
    (hT : bounded T) (hV : bounded V) (hA : bounded A)
    (hX : bounded X) (hY : bounded Y)
    (h27 : bounded P27) (h25 : bounded P25)
    (h23 : bounded P23) (h21 : bounded P21)
    (hR : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 0))
    (hU : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1))
    (hD : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hP : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1))
    (h28B : bounded (N152CarrySeparation.NeutralRunInverse.aligned P27 1 1))
    (h26B : bounded (N152CarrySeparation.NeutralRunInverse.aligned P25 0 0))
    (h24B : bounded (N152CarrySeparation.NeutralRunInverse.aligned P23 1 1))
    (h22B : bounded (N152CarrySeparation.NeutralRunInverse.aligned P21 0 1))
    (hTlen : 9≤T.length)
    (hTseed : ∃ R, T=[6,6,8,12]++R)
    (hVseed : ∃ R, V=[7,5,2,11,18]++R)
    (hAseed : ∃ R, A=[12,9,10]++R)
    (hTr : exitCarry T.reverse 0=0)
    (hVr : exitCarry V.reverse 1=0)
    (hAr : exitCarry A.reverse 1=1)
    (hXr : exitCarry X.reverse 0=0)
    (hYr : exitCarry Y.reverse 1=1)
    (h27r : exitCarry P27.reverse 1=0)
    (h25r : exitCarry P25.reverse 0=0)
    (h23r : exitCarry P23.reverse 1=0)
    (h21r : exitCarry P21.reverse 1=0)
    (h26r : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P25 0 0).reverse 0=1)
    (h25seed : ∃ seed, (∃ R, P25=seed++R) ∧
      seed∈tenThirteenPhase26Config.seeds)
    (h21seed : ∃ seed, (∃ R, P21=seed++R) ∧
      seed∈tenThirteenPhase22Config.seeds)
    (hb : 9≤b ∧ b≤18)
    (h38 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8
        =[11,6,11,13,10,13,9,9,b]++Z)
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
        =6::X)
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P27 1 1) 0 1
      (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P27 1 1).reverse 1) 4
        =Y++[10])
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P25 0 0) 0 0 0 8
        =P27++[16])
    (h24 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P23 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P23 1 1).reverse 0) 2
        =P25++[4])
    (h22 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P21 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P21 0 1).reverse 1) 4
        =10::P23) : False := by
  have hVlen : 10≤V.length := by
    have hn := congrArg List.length h36
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hAlen : 10≤A.length := by
    have hn := congrArg List.length h34
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hXlen : 10≤X.length := by
    have hn := congrArg List.length h32
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have hYlen : 10≤Y.length := by
    have hn := congrArg List.length h30
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_cons] at hn
    omega
  have h27len : 10≤P27.length := by
    have hn := congrArg List.length h28
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have h25len : 10≤P25.length := by
    have hn := congrArg List.length h26
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have h23len : 10≤P23.length := by
    have hn := congrArg List.length h24
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_append,List.length_cons,List.length_nil] at hn
    omega
  have h21len : 10≤P21.length := by
    have hn := congrArg List.length h22
    rw [padded_scan_length,aligned_length] at hn
    simp only [List.length_cons] at hn
    omega
  have h27len8 : 8≤P27.length := by omega
  have h25len8 : 8≤P25.length := by omega
  have h23len8 : 8≤P23.length := by omega
  have h21len9 : 9≤P21.length := by omega
  have hVlen9 : 9≤V.length := by omega
  have hAlen9 : 9≤A.length := by omega
  have hXlen9 : 9≤X.length := by omega
  have ht38 : [11,6,11,13,10,13,9,9,b]∈longThirteenPhase39Targets := by
    have hs : b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨
        b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hr38 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => hR x (List.mem_reverse.mp hx)))
  have hw37 := checked_terminal_prefix_cover tenThirteenPhase38Config
    longThirteenPhase39Targets longThirteenPhase37Trie T [6,6,8,12]
    [11,6,11,13,10,13,9,9,b] Z 0 0 8 9
    long_thirteen_phase38_certificate ht38 hT hR
    (by decide) (by decide) (by decide) (by decide) hTlen (by decide)
    hTseed (by decide) hTr hr38 h38
  have ht36 : 8::T.take 9∈(trieWords 9 longThirteenPhase37Trie).map (8::·) :=
    List.mem_map.mpr ⟨T.take 9,hw37,rfl⟩
  have hcut36 := late_ten_thirteen_split_prefix _ (8::T) [4] 10 h36
  change paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0) 2
        =(8::T.take 9)++(T.drop 9++[4]) at hcut36
  have hr36 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => hU x (List.mem_reverse.mp hx)))
  have hw35 := checked_terminal_prefix_cover phase36Config
    ((trieWords 9 longThirteenPhase37Trie).map (8::·)) longThirteenPhase35Trie
    V [7,5,2,11,18] (8::T.take 9) (T.drop 9++[4]) 1 0 2 10
    long_thirteen_phase36_certificate ht36 hV hU
    (by decide) (by decide) (by decide) (by decide) hVlen
    (by simp only [phase36Config,List.nil_append,List.length_cons,
      List.length_take_of_le hTlen,Nat.reduceAdd])
    hVseed (by decide) hVr hr36 hcut36
  have ht34 : V.take 9∈longThirteenPhase35Targets := by
    have hx : (V.take 10).take 9∈longThirteenPhase35Targets :=
      of_decide_eq_true (List.all_eq_true.mp long_thirteen_phase35_prefix_certificate
        (V.take 10) hw35)
    simpa only [List.take_take] using hx
  have hcut34 := late_ten_thirteen_split_prefix _ V [10] 9 h34
  have hr34 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 1 (by decide) (fun x hx => hD x (List.mem_reverse.mp hx)))
  have hw33 := checked_terminal_prefix_cover phase34Config longThirteenPhase35Targets
    longThirteenPhase33Trie A [12,9,10] (V.take 9) (V.drop 9++[10]) 1 1 4 9
    long_thirteen_phase34_certificate ht34 hA hD
    (by decide) (by decide) (by decide) (by decide) hAlen9
    (by simp only [phase34Config,List.nil_append,List.length_take_of_le hVlen9])
    hAseed (by decide) hAr hr34 hcut34
  have hcut32 := late_ten_thirteen_split_prefix _ A [16] 9 h32
  have hr32 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => hN x (List.mem_reverse.mp hx)))
  have hw31 := checked_terminal_prefix_cover phase32Config (trieWords 9 longThirteenPhase33Trie)
    longThirteenPhase31Trie X [] (A.take 9) (A.drop 9++[16]) 0 0 8 9
    long_thirteen_phase32_certificate hw33 hX hN
    (by decide) (by decide) (by decide) (by decide) hXlen9
    (by simp only [phase32Config,List.nil_append,List.length_take_of_le hAlen9])
    ⟨X,rfl⟩ (by decide) hXr hr32 hcut32
  have hcut30 := late_ten_thirteen_split_prefix _ (6::X) [] 10
    (by simpa only [List.append_nil] using h30)
  simp only [List.append_nil] at hcut30
  change paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) 1 0
      (5+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 0) 2
        =(6::X.take 9)++X.drop 9 at hcut30
  have hr30 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => hP x (List.mem_reverse.mp hx)))
  have hw29 := checked_terminal_prefix_cover phase30Config (trieWords 9 longThirteenPhase31Trie)
    longThirteenPhase29Trie Y [] (X.take 9) (X.drop 9) 1 0 2 10
    long_thirteen_phase30_certificate hw31 hY hP
    (by decide) (by decide) (by decide) (by decide) hYlen
    (by simp only [phase30Config,List.length_append,List.length_cons,List.length_nil,
      List.length_take_of_le hXlen9,Nat.reduceAdd])
    ⟨Y,rfl⟩ (by decide) hYr hr30 hcut30
  have hcut28 := late_ten_thirteen_split_prefix _ Y [10] 10 h28
  have hr28 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P27 1 1).reverse 1
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 1 (by decide) (fun x hx => h28B x (List.mem_reverse.mp hx)))
  have hw27 := checked_terminal_prefix_cover tenThirteenPhase28Config
    (trieWords 10 longThirteenPhase29Trie) longThirteenPhase27Trie
    P27 [] (Y.take 10) (Y.drop 10++[10]) 1 1 4 10
    long_thirteen_phase28_certificate hw29 h27 h28B
    (by decide) (by decide) (by decide) (by decide) h27len
    (by simp only [tenThirteenPhase28Config,List.nil_append,List.length_take_of_le hYlen])
    ⟨P27,rfl⟩ (by decide) h27r hr28 hcut28
  have ht26 : P27.take 8∈longThirteenPhase27Targets := by
    have hx : (P27.take 10).take 8∈longThirteenPhase27Targets :=
      of_decide_eq_true (List.all_eq_true.mp long_thirteen_phase27_prefix_certificate
        (P27.take 10) hw27)
    simpa only [List.take_take] using hx
  have hcut26 := late_ten_thirteen_split_prefix _ P27 [16] 8 h26
  obtain ⟨seed25,h25prefix,h25mem⟩ := h25seed
  have hr26 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P25 0 0).reverse 0
        ∈([1]:List Nat) := by
    rw [h26r]
    exact List.mem_cons_self
  have hw25 := checked_terminal_prefix_cover tenThirteenPhase26Config
    longThirteenPhase27Targets longThirteenPhase25Trie
    P25 seed25 (P27.take 8) (P27.drop 8++[16]) 0 0 8 8
    long_thirteen_phase26_certificate ht26 h25 h26B
    (by decide) (by decide) (by decide) (by decide) h25len8
    (by simp only [tenThirteenPhase26Config,List.nil_append,List.length_take_of_le h27len8])
    h25prefix h25mem h25r hr26 hcut26
  have hcut24 := late_ten_thirteen_split_prefix _ P25 [4] 8 h24
  have hr24 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P23 1 1).reverse 0
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 0 (by decide) (fun x hx => h24B x (List.mem_reverse.mp hx)))
  have hw23 := checked_terminal_prefix_cover tenThirteenPhase24Config
    (trieWords 8 longThirteenPhase25Trie) longThirteenPhase23Trie
    P23 [] (P25.take 8) (P25.drop 8++[4]) 1 0 2 8
    long_thirteen_phase24_certificate hw25 h23 h24B
    (by decide) (by decide) (by decide) (by decide) h23len8
    (by simp only [tenThirteenPhase24Config,List.nil_append,List.length_take_of_le h25len8])
    ⟨P23,rfl⟩ (by decide) h23r hr24 hcut24
  have hcut22 := late_ten_thirteen_split_prefix _ (10::P23) [] 9
    (by simpa only [List.append_nil] using h22)
  simp only [List.append_nil] at hcut22
  change paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned P21 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P21 0 1).reverse 1) 4
        =(10::P23.take 8)++P23.drop 8 at hcut22
  obtain ⟨seed21,h21prefix,h21mem⟩ := h21seed
  have hr22 : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned P21 0 1).reverse 1
        ∈([0,1]:List Nat) :=
    late_ten_thirteen_bit_mem _
      (exit_bound _ 1 (by decide) (fun x hx => h22B x (List.mem_reverse.mp hx)))
  have hw21 := checked_terminal_prefix_cover tenThirteenPhase22Config
    (trieWords 8 longThirteenPhase23Trie) emptyTrie
    P21 seed21 (P23.take 8) (P23.drop 8) 1 1 4 9
    long_thirteen_phase22_empty_certificate hw23 h21 h22B
    (by decide) (by decide) (by decide) (by decide) h21len9
    (by simp only [tenThirteenPhase22Config,List.length_append,List.length_cons,
      List.length_nil,List.length_take_of_le h23len8,Nat.reduceAdd])
    h21prefix h21mem h21r hr22 hcut22
  change P21.take 9∈([]:List (List Nat)) at hw21
  cases hw21

#print axioms checked_terminal_prefix_cover
#print axioms complete_phase30_thirty_eight_bad_eighth_impossible
#print axioms complete_phase22_thirty_eight_thirteen_nine_impossible

end UniformCapLeftTailDynamics.PhaseTwentyTwoThirtyEightTenThirteenExclusion
