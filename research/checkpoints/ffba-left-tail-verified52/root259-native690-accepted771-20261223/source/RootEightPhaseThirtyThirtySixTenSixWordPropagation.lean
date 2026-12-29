import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyTwentyFourSixTenSourcePeeling

/-! Complete forward maps for the SAME phase29 suffix.
Each fixed-prefix normalization retains its entire residual scan.
No finite search or census. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseThirtyNinePrefixFilters PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirtyThirtySixTenSixWordPropagation

theorem phase30_ten_six_aligned_prefix
    (R : List Nat) (hR : bounded R) :
    aligned (10::6::5::4::5::6::6::12::R) 0 1 =
      0::13::10::8::10::12::13::(4+exitCarry R.reverse 1)::
        aligned R 1 1 := by
  have hr : exitCarry R.reverse 1≤1 := exit_bound R.reverse 1 (by decide)
    (fun a ha => hR a (List.mem_reverse.mp ha))
  have hq : (12+exitCarry R.reverse 1)/10=1 := by omega
  have hm : (12+exitCarry R.reverse 1)%10=2+exitCarry R.reverse 1 := by omega
  have ha : 2+(2+exitCarry R.reverse 1)=4+exitCarry R.reverse 1 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,hq,hm,
    Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,ha]

theorem phase30_ten_six_scan_prefix
    (M : List Nat) (r : Nat) (hM : bounded M) (hr : r≤1) :
    paddedScan (0::13::10::8::10::12::13::(4+r)::M) 1 0
        (5+exitCarry (0::13::10::8::10::12::13::(4+r)::M).reverse 0) 2 =
      6::4::5::9::9::4::7::(8+r)::
        paddedScan M 0 0 (4+r+exitCarry M.reverse 0) 2 := by
  have hs : exitCarry M.reverse 0≤1 := exit_bound M.reverse 0 (by decide)
    (fun a ha => hM a (List.mem_reverse.mp ha))
  have hq : (4+r+exitCarry M.reverse 0)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (4+r+exitCarry M.reverse 0)%10=4+r+exitCarry M.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  have hq1 : (4+r+1)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm1 : (4+r+1)%10=5+r := by omega
  have ha : (5+r)+3=8+r := by omega
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq1,hm1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,ha]

theorem phase32_four_five_aligned_prefix
    (Z : List Nat) (r : Nat) (hZ : bounded Z) (hr : r≤1) :
    aligned (4::5::9::9::4::7::(8+r)::Z) 0 0 =
      8::10::18::18::8::(14+(8+r+exitCarry Z.reverse 0)/10)::
        ((8+r)+(8+r+exitCarry Z.reverse 0)%10)::aligned Z 0 0 := by
  have hs : exitCarry Z.reverse 0≤1 := exit_bound Z.reverse 0 (by decide)
    (fun a ha => hZ a (List.mem_reverse.mp ha))
  have hd : (8+r+exitCarry Z.reverse 0)/10≤1 := by omega
  have hq7 : (7+(8+r+exitCarry Z.reverse 0)/10)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  have hm7 : (7+(8+r+exitCarry Z.reverse 0)/10)%10=
      7+(8+r+exitCarry Z.reverse 0)/10 := Nat.mod_eq_of_lt (by omega)
  have hq8 : (8+r)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm8 : (8+r)%10=8+r := Nat.mod_eq_of_lt (by omega)
  have ha : 7+(7+(8+r+exitCarry Z.reverse 0)/10)=
      14+(8+r+exitCarry Z.reverse 0)/10 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hq7,hm7,hq8,hm8,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,ha]

theorem phase32_four_five_scan_prefix
    (N : List Nat) (a d : Nat) (hN : bounded N) (ha : a≤18) (hd : d≤1) :
    paddedScan (8::10::18::18::8::(14+d)::a::N) 1 0
        (3+exitCarry (8::10::18::18::8::(14+d)::a::N).reverse 0) 8 =
      12::9::10::18::17::(13+d)::
        ((a+1)%10+(4+d+(a+exitCarry N.reverse 0)/10))::
          paddedScan N ((a+1)/10) 0 ((a+exitCarry N.reverse 0)%10) 8 := by
  have hs : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hqa : (a+exitCarry N.reverse 0)/10≤1 := by omega
  have hq : (14+d+(a+exitCarry N.reverse 0)/10)/10=1 := by omega
  have hm : (14+d+(a+exitCarry N.reverse 0)/10)%10=
      4+d+(a+exitCarry N.reverse 0)/10 := by omega
  have hq0 : (14+d)/10=1 := by omega
  have hm0 : (14+d)%10=4+d := by omega
  have hout : (4+d)+9=13+d := by omega
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq0,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hout]

theorem phase34_twelve_nine_aligned_prefix
    (V : List Nat) (d : Nat) (hV : bounded V) (hd : d≤1) :
    aligned (12::9::10::18::17::(13+d)::V) 0 1 =
      5::0::2::18::16::(7+2*d+exitCarry V.reverse 1)::aligned V 1 1 := by
  have hv : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
    (fun a ha => hV a (List.mem_reverse.mp ha))
  have hq : (13+d+exitCarry V.reverse 1)/10=1 := by omega
  have hm : (13+d+exitCarry V.reverse 1)%10=
      3+d+exitCarry V.reverse 1 := by omega
  have hq1 : (13+d+1)/10=1 := by omega
  have hm1 : (13+d+1)%10=4+d := by omega
  have hout : (4+d)+(3+d+exitCarry V.reverse 1)=
      7+2*d+exitCarry V.reverse 1 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq1,hm1,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hout]

theorem phase34_twelve_nine_scan_prefix
    (L : List Nat) (g : Nat) (hL : bounded L) (hg : g≤10) :
    paddedScan (5::0::2::18::16::g::L) 1 1
        (1+exitCarry (5::0::2::18::16::g::L).reverse 1) 4 =
      7::5::2::11::16::((g+1)%10+(6+(g+exitCarry L.reverse 1)/10))::
        paddedScan L ((g+1)/10) 1 ((g+exitCarry L.reverse 1)%10) 4 := by
  have hs : exitCarry L.reverse 1≤1 := exit_bound L.reverse 1 (by decide)
    (fun a ha => hL a (List.mem_reverse.mp ha))
  have hqg : (g+exitCarry L.reverse 1)/10≤1 := by omega
  have hq : (16+(g+exitCarry L.reverse 1)/10)/10=1 := by omega
  have hm : (16+(g+exitCarry L.reverse 1)/10)%10=
      6+(g+exitCarry L.reverse 1)/10 := by omega
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]

theorem phase36_seven_five_aligned_prefix
    (T : List Nat) (hT : bounded T) :
    aligned (7::5::2::11::16::T) 0 1 =
      14::10::5::3::(13+exitCarry T.reverse 1)::aligned T 1 1 := by
  have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun a ha => hT a (List.mem_reverse.mp ha))
  have hq : (16+exitCarry T.reverse 1)/10=1 := by omega
  have hm : (16+exitCarry T.reverse 1)%10=6+exitCarry T.reverse 1 := by omega
  have hout : 7+(6+exitCarry T.reverse 1)=13+exitCarry T.reverse 1 := by omega
  simp only [aligned_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hout]

theorem phase36_seven_five_scan_prefix
    (U : List Nat) (t : Nat) (hU : bounded U) (ht : t≤1) :
    paddedScan (14::10::5::3::(13+t)::U) 0 0
        (3+exitCarry (14::10::5::3::(13+t)::U).reverse 0) 2 =
      8::6::6::8::(7+t)::
        paddedScan U 1 0 (3+t+exitCarry U.reverse 0) 2 := by
  have hs : exitCarry U.reverse 0≤1 := exit_bound U.reverse 0 (by decide)
    (fun a ha => hU a (List.mem_reverse.mp ha))
  have hq : (13+t+exitCarry U.reverse 0)/10=1 := by omega
  have hm : (13+t+exitCarry U.reverse 0)%10=3+t+exitCarry U.reverse 0 := by omega
  have hq0 : (13+t)/10=1 := by omega
  have hm0 : (13+t)%10=3+t := by omega
  have hout : (3+t)+4=7+t := by omega
  simp only [padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
    hq,hm,hq0,hm0,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hout]

#print axioms phase30_ten_six_aligned_prefix
#print axioms phase30_ten_six_scan_prefix
#print axioms phase32_four_five_aligned_prefix
#print axioms phase32_four_five_scan_prefix
#print axioms phase34_twelve_nine_aligned_prefix
#print axioms phase34_twelve_nine_scan_prefix
#print axioms phase36_seven_five_aligned_prefix
#print axioms phase36_seven_five_scan_prefix
end PhaseThirtyThirtySixTenSixWordPropagation
end UniformCapLeftTailDynamics
