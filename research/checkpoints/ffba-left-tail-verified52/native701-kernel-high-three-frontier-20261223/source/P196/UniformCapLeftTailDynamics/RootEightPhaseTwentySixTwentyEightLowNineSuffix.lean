import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Complete same-word late constraints for the four remaining low-nine rows.
The row ending13 has the distinct aligned inlet1. No inverse table is
enumerated here. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentySixTwentyEightLowNineSuffix

def lowFourPrefix : Nat → List Nat
  | 0 => [7,12,12,9,5,2,1,3]
  | 1 => [7,12,12,9,5,2,1,8]
  | 2 => [7,12,12,9,5,2,5,13]
  | _ => [7,12,12,9,5,6,11,7]

def lowFourInlet : Nat → Nat
  | 2 => 1
  | _ => 0

def lowFourScan : Nat → Nat
  | 0 => 0
  | 2 => 0
  | _ => 1

def lowFourPad : Nat → Nat
  | 0 => 7
  | 2 => 7
  | _ => 6

def lowFourReverse : Nat → Nat
  | 1 => 0
  | _ => 1

abbrev LowFourIndex (k : Nat) : Prop := k=0 ∨ k=1 ∨ k=2 ∨ k=3

abbrev LowFourHeadRows (k w : Nat) : Prop :=
  (k=0 ∧ (w=10 ∨ w=11 ∨ w=15)) ∨
  (k=1 ∧ (w=0 ∨ w=1 ∨ w=4 ∨ w=5)) ∨
  (k=2 ∧ (w=9 ∨ w=10 ∨ w=14 ∨ w=15)) ∨
  (k=3 ∧ (w=9 ∨ w=10 ∨ w=11 ∨ w=15))

theorem phase28_low_nine_suffix
    (Y R : List Nat) (hY : bounded Y)
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1))
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::Y) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::Y) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::R)++[10]) :
    exitCarry Y.reverse 1=0 ∧
      R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) 1 1
        (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1) 4 := by
  have hrb := exit_bound Y.reverse 1 (by decide)
    (fun a ha => hY a (List.mem_reverse.mp ha))
  have hsb := exit_bound
    (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1 (by decide)
    (fun a ha => hK a (List.mem_reverse.mp ha))
  have hr : exitCarry Y.reverse 1=0 ∨ exitCarry Y.reverse 1=1 := by omega
  have hs : exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1=0 ∨
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1=1 := by omega
  rcases hr with hr0|hr1
  · rcases hs with hs0|hs1
    · refine ⟨hr0,?_⟩
      have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h28
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs0] using ht.symm
    · refine ⟨hr0,?_⟩
      have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h28
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs1] using ht.symm
  · rcases hs with hs0|hs1
    · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.headD 0) h28
      have hb : (7:Nat)=6 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs0] using hc
      omega
    · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.headD 0) h28
      have hb : (7:Nat)=6 := by
        simpa only [N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs1] using hc
      omega

theorem phase26_low_four_suffix
    (W Y : List Nat) (k : Nat) (hk : LowFourIndex k)
    (hW : bounded W)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0))
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (lowFourPrefix k++W) 0 0)
      0 0 0 8=(5::11::10::15::1::6::6::9::Y)++[16]) :
    exitCarry W.reverse 0=lowFourReverse k ∧
    (Y++[16]=phase38Scan
      (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0)
      (lowFourScan k)
      (lowFourPad k+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0).reverse 0)) ∧
    Terminal16State Y 7 := by
  have hrb := exit_bound W.reverse 0 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  have hsb := exit_bound
    (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0).reverse 0 (by decide)
    (fun a ha => hN a (List.mem_reverse.mp ha))
  have hr : exitCarry W.reverse 0=0 ∨ exitCarry W.reverse 0=1 := by omega
  have hs :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0).reverse 0=0 ∨
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0).reverse 0=1 := by omega
  rcases hk with rfl|rfl|rfl|rfl
  · rcases hr with hr0|hr1
    · rcases hs with hs0|hs1
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (8:Nat)=9 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs0] using hc
        omega
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (8:Nat)=9 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs1] using hc
        omega
    · rcases hs with hs0|hs1
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 0
            (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs0] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0
            (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨hr1,hm',⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,0,
          7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
          hN,by decide,by omega,hm'⟩⟩
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0 0
            (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs1] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 0
            (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨hr1,hm',⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,0,
          7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
          hN,by decide,by omega,hm'⟩⟩
  · rcases hr with hr0|hr1
    · rcases hs with hs0|hs1
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 0
            (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs0] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1
            (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨hr0,hm',⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,1,
          6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
          hN,by decide,by omega,hm'⟩⟩
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 0
            (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs1] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1
            (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨hr0,hm',⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,1,
          6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
          hN,by decide,by omega,hm'⟩⟩
    · rcases hs with hs0|hs1
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (10:Nat)=9 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs0] using hc
        omega
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (10:Nat)=9 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs1] using hc
        omega
  · rcases hr with hr0|hr1
    · rcases hs with hs0|hs1
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (8:Nat)=9 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs0] using hc
        omega
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (8:Nat)=9 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs1] using hc
        omega
    · rcases hs with hs0|hs1
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 1 0) 0 0
            (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 1 0).reverse 0) 8 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs0] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 1 0) 0
            (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 1 0).reverse 0) := hm
        exact ⟨hr1,hm',⟨N152CarrySeparation.NeutralRunInverse.aligned W 1 0,0,
          7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 1 0).reverse 0,
          hN,by decide,by omega,hm'⟩⟩
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 1 0) 0 0
            (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 1 0).reverse 0) 8 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs1] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 1 0) 0
            (7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 1 0).reverse 0) := hm
        exact ⟨hr1,hm',⟨N152CarrySeparation.NeutralRunInverse.aligned W 1 0,0,
          7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 1 0).reverse 0,
          hN,by decide,by omega,hm'⟩⟩
  · rcases hr with hr0|hr1
    · rcases hs with hs0|hs1
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (8:Nat)=9 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs0] using hc
        omega
      · have hc := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.headD 0) h26
        have hb : (8:Nat)=9 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr0,hs1] using hc
        omega
    · rcases hs with hs0|hs1
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 0
            (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs0] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1
            (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨hr1,hm',⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,1,
          6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
          hN,by decide,by omega,hm'⟩⟩
      · have ht := congrArg (fun L : List Nat => L.tail.tail.tail.tail.tail.tail.tail.tail) h26
        have hm : Y++[16]=paddedScan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1 0
            (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) 8 := by
          simpa only [lowFourPrefix,lowFourInlet,N152CarrySeparation.NeutralRunInverse.aligned_cons,padded_scan_cons,
        List.reverse_cons,exit_append,exitCarry,Nat.add_zero,Nat.zero_add,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,List.nil_append,
        List.tail_cons,List.headD_cons,hr1,hs1] using ht.symm
        have hm' : Y++[16]=phase38Scan
            (N152CarrySeparation.NeutralRunInverse.aligned W 0 0) 1
            (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0) := hm
        exact ⟨hr1,hm',⟨N152CarrySeparation.NeutralRunInverse.aligned W 0 0,1,
          6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned W 0 0).reverse 0,
          hN,by decide,by omega,hm'⟩⟩

abbrev LowFourPhase26Cut (W Y : List Nat) (k : Nat) : Prop :=
  exitCarry W.reverse 0=lowFourReverse k ∧
  (Y++[16]=phase38Scan
    (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0)
    (lowFourScan k)
    (lowFourPad k+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0).reverse 0)) ∧
  Terminal16State Y 7

private theorem low_four_head_scalar
    (k w s g n y : Nat) (hk : LowFourIndex k)
    (hw : w≤18) (hs : s≤1) (hg : g≤18) (hn : n≤1)
    (hlo : 6≤y) (hhi : y≤9)
    (hr : (w+s)/10=lowFourReverse k)
    (himage : g=(w+lowFourInlet k)%10+(w+s)%10)
    (hhead : y=(g+lowFourScan k)%10+(lowFourPad k+(g+n)/10)) :
    LowFourHeadRows k w := by
  have hwq : w/10≤1 := by omega
  have hwf : (w+1)/10≤1 := by omega
  have hgq : (g+n)/10≤1 := by omega
  have hgf : (g+1)/10≤1 := by omega
  rcases hk with rfl|rfl|rfl|rfl
  · simp only [lowFourInlet,lowFourScan,lowFourPad,lowFourReverse,Nat.add_zero]
      at hr himage hhead
    have hh : w=10 ∨ w=11 ∨ w=15 := by omega
    exact Or.inl ⟨rfl,hh⟩
  · simp only [lowFourInlet,lowFourScan,lowFourPad,lowFourReverse,Nat.add_zero]
      at hr himage hhead
    have hh : w=0 ∨ w=1 ∨ w=4 ∨ w=5 := by omega
    exact Or.inr (Or.inl ⟨rfl,hh⟩)
  · simp only [lowFourInlet,lowFourScan,lowFourPad,lowFourReverse,Nat.add_zero]
      at hr himage hhead
    have hh : w=9 ∨ w=10 ∨ w=14 ∨ w=15 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨rfl,hh⟩))
  · simp only [lowFourInlet,lowFourScan,lowFourPad,lowFourReverse,Nat.add_zero]
      at hr himage hhead
    have hh : w=9 ∨ w=10 ∨ w=11 ∨ w=15 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨rfl,hh⟩))

theorem low_four_source_head_rows
    (W Y : List Nat) (k : Nat) (hk : LowFourIndex k)
    (hW : bounded W) (hY : bounded Y)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0))
    (hYr : exitCarry Y.reverse 1=0) (hCut : LowFourPhase26Cut W Y k) :
    W≠[] ∧ Y≠[] ∧ 6≤Y.headD 0 ∧ Y.headD 0≤9 ∧ LowFourHeadRows k (W.headD 0) := by
  obtain ⟨hWr,hMap,hState⟩ := hCut
  have hYne : Y≠[] := by
    intro hnil
    have hh : (1:Nat)=0 := by
      simpa only [hnil,List.reverse_nil,exitCarry] using hYr
    omega
  have hWne : W≠[] := by
    intro hnil
    subst W
    have hl := congrArg List.length hMap
    have hlen : Y.length+1=1 := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,phase38Scan,
        List.reverse_nil,digits,exitCarry,List.zipWith_nil_left,
        List.nil_append,List.zipWith_cons_cons,List.length_append,
        List.length_cons,List.length_nil] using hl
    have hy0 : Y.length=0 := by omega
    exact hYne (List.length_eq_zero.mp hy0)
  have hLower := (terminal16_head_bounds Y 7 hState).1
  cases Y with
  | nil => exact False.elim (hYne rfl)
  | cons y C =>
    have hC : bounded C := fun a ha => hY a (List.mem_cons_of_mem y ha)
    have hcbit := exit_bound C.reverse 1 (by decide)
      (fun a ha => hC a (List.mem_reverse.mp ha))
    have hyr : (y+exitCarry C.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hYr
    have hyhi : y≤9 := by omega
    have hyl : 7≤y+1 := by
      simpa only [List.cons_append,List.headD_cons] using hLower
    have hylo : 6≤y := by omega
    cases W with
    | nil => exact False.elim (hWne rfl)
    | cons w A =>
      have hw : w≤18 := hW w List.mem_cons_self
      have hA : bounded A := fun a ha => hW a (List.mem_cons_of_mem w ha)
      have hs := exit_bound A.reverse 0 (by decide)
        (fun a ha => hA a (List.mem_reverse.mp ha))
      let G := N152CarrySeparation.NeutralRunInverse.aligned A ((w+lowFourInlet k)/10) 0
      let g := (w+lowFourInlet k)%10+(w+exitCarry A.reverse 0)%10
      have hNcons :
          N152CarrySeparation.NeutralRunInverse.aligned (w::A) (lowFourInlet k) 0=g::G :=
        N152CarrySeparation.NeutralRunInverse.aligned_cons w A (lowFourInlet k) 0
      have hg : g≤18 := hN g (by
        rw [hNcons]
        exact List.mem_cons_self)
      have hG : bounded G := by
        intro a ha
        apply hN a
        rw [hNcons]
        exact List.mem_cons_of_mem g ha
      have hn := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hwr : (w+exitCarry A.reverse 0)/10=lowFourReverse k := by
        simpa only [List.reverse_cons,exit_append,exitCarry] using hWr
      have hy : y=(g+lowFourScan k)%10+
          (lowFourPad k+(g+exitCarry G.reverse 0)/10) := by
        have hh := congrArg (fun L : List Nat => L.headD 0) hMap
        simpa only [List.cons_append,List.headD_cons,hNcons,phase38_scan_cons,
          List.reverse_cons,exit_append,exitCarry] using hh
      have hHeads := low_four_head_scalar k w (exitCarry A.reverse 0) g
        (exitCarry G.reverse 0) y hk hw hs hg hn hylo hyhi hwr rfl hy
      exact ⟨hWne,hYne,hylo,hyhi,hHeads⟩

abbrev LowFourCompleteSuffix (W Y R : List Nat) (k : Nat) : Prop :=
  (paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned (lowFourPrefix k++W) 0 0)
    0 0 0 8=(5::11::10::15::1::6::6::9::Y)++[16]) ∧
  (paddedScan
    (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::Y) 1 1)
    0 1 (7+exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::Y) 1 1).reverse 1) 4=
    (10::6::5::4::5::6::6::12::R)++[10]) ∧
  exitCarry Y.reverse 1=0 ∧ W≠[] ∧ Y≠[] ∧ R≠[] ∧
  W.length=Y.length ∧ Y.length=R.length ∧
  6≤Y.headD 0 ∧ Y.headD 0≤9 ∧ LowFourPhase26Cut W Y k ∧
  (R++[10]=paddedScan (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1) 1 1
    (8+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1).reverse 1) 4) ∧
  LowFourHeadRows k (W.headD 0)

theorem phase26_phase28_low_four_complete_suffix
    (W Y R : List Nat) (k : Nat) (hk : LowFourIndex k)
    (hW : bounded W) (hY : bounded Y)
    (hN : bounded (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0))
    (hK : bounded (N152CarrySeparation.NeutralRunInverse.aligned Y 0 1))
    (h26 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (lowFourPrefix k++W) 0 0)
      0 0 0 8=(5::11::10::15::1::6::6::9::Y)++[16])
    (h28 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::Y) 1 1)
      0 1 (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (5::11::10::15::1::6::6::9::Y) 1 1).reverse 1) 4=
      (10::6::5::4::5::6::6::12::R)++[10]) :
    LowFourCompleteSuffix W Y R k := by
  have hCut : LowFourPhase26Cut W Y k :=
    phase26_low_four_suffix W Y k hk hW hN h26
  obtain ⟨hYr,hRmap⟩ := phase28_low_nine_suffix Y R hY hK h28
  obtain ⟨hWne,hYne,hYlo,hYhi,hHeads⟩ :=
    low_four_source_head_rows W Y k hk hW hY hN hYr hCut
  have hWY : W.length=Y.length := by
    have hm : Y++[16]=paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0)
        (lowFourScan k) 0
        (lowFourPad k+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned W (lowFourInlet k) 0).reverse 0) 8 :=
      hCut.2.1
    have hl := congrArg List.length hm
    simp only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hYR : Y.length=R.length := by
    have hl := congrArg List.length hRmap
    simp only [padded_scan_length,
      PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
      List.length_append,List.length_cons,List.length_nil] at hl
    omega
  have hRne : R≠[] := by
    intro hnil
    have hy0 : Y.length=0 := by simpa only [hnil,List.length_nil] using hYR
    exact hYne (List.length_eq_zero.mp hy0)
  exact ⟨h26,h28,hYr,hWne,hYne,hRne,hWY,hYR,hYlo,hYhi,hCut,hRmap,hHeads⟩

#print axioms phase28_low_nine_suffix
#print axioms phase26_low_four_suffix
#print axioms low_four_head_scalar
#print axioms low_four_source_head_rows
#print axioms phase26_phase28_low_four_complete_suffix
end PhaseTwentySixTwentyEightLowNineSuffix
end UniformCapLeftTailDynamics
