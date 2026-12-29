import P196.UniformCapLeftTailDynamics.RootEightPhaseFourteenThirtySmallOnePrefixInverse

/-! Complete-map exclusion for phase25 prefix7,12,12,9,7,7,7,11.
Both the eight-cell cut and the seven-cell source boundary are included.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenTwentyFourHighSevenExclusion

def inv (ys seed : List Nat) (l r p : Nat) : List (List Nat) :=
  prefixPreimages ys seed l 0 r 0 p ++ prefixPreimages ys seed l 0 r 1 (p+1)
def before16 (ys : List Nat) : List (List Nat) :=
  (inv ys [10] 1 1 3 ++ inv ys [12] 1 1 3) ++ inv ys [14] 1 1 3
def before18 (ys : List Nat) : List (List Nat) :=
  inv ys [4] 1 0 3 ++ inv ys [9] 1 0 3
def bad25 : List Nat := [7,12,12,9,7,7,7,11]
def bad21 (a : Nat) : List Nat := [7,10,10,12,7,7,7,a]

theorem late_rows_check :
    (inv bad25 [7] 1 0 1).all (fun ps =>
      (inv (10::ps.take 7) [7] 0 0 4).all (fun a =>
        decide (inv a [13] 1 1 0=[] ∨ a=bad21 9 ∨ a=bad21 10)))=true := by
  decide +kernel

theorem early_rows_check (a : Nat) (ha : a=9 ∨ a=10) :
    (inv (bad21 a) [13] 1 1 0).all (fun s =>
      (before18 s).all (fun e =>
        decide (before16 e=[] ∧
          (before16 (e.take 7)=[] ∨ e.getLastD 0≠10))))=true := by
  rcases ha with rfl | rfl <;> decide +kernel

theorem full_padded_prefix_mem
    (X seed ys Z : List Nat) (l h j r p t : Nat)
    (hX : bounded X)
    (hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned X l h))
    (hl : l≤1) (hh : h≤1) (hj : j≤1)
    (hr : exitCarry X.reverse h=r) (hlen : ys.length≤X.length)
    (hseed : ∃ T, X=seed++T)
    (hmap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X l h) 0 j
      (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t=
      ys++Z) :
    X.take ys.length∈inv ys seed l r p := by
  have hcover := prefix_preimages_cover X seed ys Z l h 0 j
    (p+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j) t
    hX hG hl hh (by decide) hj hlen hseed hmap
  have hb : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j≤1 :=
    exit_bound _ j hj (fun a ha => hG a (List.mem_reverse.mp ha))
  have hc : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j=0 ∨
      exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X l h).reverse j=1 := by omega
  rcases hc with h0 | h1
  · apply List.mem_append_left
    simpa only [hr,h0,Nat.add_zero] using hcover
  · apply List.mem_append_right
    simpa only [hr,h1] using hcover

theorem sixteen_prefix_mem
    (B E : List Nat) (n : Nat) (hB : bounded B)
    (hGB : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hBr : exitCarry B.reverse 1=1)
    (hSeedB : ∃ b T, (b=10 ∨ b=12 ∨ b=14) ∧ B=b::T)
    (hn : n≤B.length)
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E) :
    B.take n∈before16 (E.take n) := by
  have hlen := congrArg List.length h16
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at hlen
  have hEn : n≤E.length := by omega
  have htake : (E.take n).length=n := List.length_take_of_le hEn
  have hcut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=
      E.take n++E.drop n := by rw [h16,List.take_append_drop]
  obtain ⟨b,T,hb,hBT⟩ := hSeedB
  have hm := full_padded_prefix_mem B [b] (E.take n) (E.drop n) 1 1 1 1 3 4
    hB hGB (by decide) (by decide) (by decide) hBr
    (by rw [htake]; exact hn) ⟨T,hBT⟩ hcut
  have hm' : B.take n∈inv (E.take n) [b] 1 1 3 := by
    simpa only [htake] using hm
  simp only [before16,List.mem_append]
  rcases hb with rfl | rfl | rfl
  · exact Or.inl (Or.inl hm')
  · exact Or.inl (Or.inr hm')
  · exact Or.inr hm'

theorem complete_phase16_to24_bad_prefix_impossible
    (B E S A P V : List Nat)
    (hB : bounded B)
    (hE : bounded E)
    (hS : bounded S)
    (hA : bounded A)
    (hP : bounded P)
    (hGB : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hGE : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hGS : bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0))
    (hGA : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1))
    (hGP : bounded (N152CarrySeparation.NeutralRunInverse.aligned P 1 1))
    (hBr : exitCarry B.reverse 1=1) (hEr : exitCarry E.reverse 1=0)
    (hSr : exitCarry S.reverse 0=1) (hAr : exitCarry A.reverse 1=0)
    (hPr : exitCarry P.reverse 1=0)
    (hSeedB : ∃ b T, (b=10 ∨ b=12 ∨ b=14) ∧ B=b::T)
    (hSeedE : (∃ T, E=4::T) ∨ (∃ T, E=9::T))
    (hSeedS : ∃ T, S=13::T) (hSeedA : ∃ T, A=7::T)
    (hSeedP : ∃ T, P=7::T) (hElast : E.getLastD 0=10)
    (h16 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (h18 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=S++[4])
    (h20 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
      (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=A++[16])
    (h22 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
      (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=10::P)
    (h24 : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=(bad25++V)++[4])
    : False := by
  have h16len := congrArg List.length h16
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h16len
  have h18len := congrArg List.length h18
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h18len
  simp only [List.length_append,List.length_cons,List.length_nil] at h18len
  have h20len := congrArg List.length h20
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h20len
  simp only [List.length_append,List.length_cons,List.length_nil] at h20len
  have h22len := congrArg List.length h22
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h22len
  simp only [List.length_append,List.length_cons,List.length_nil] at h22len
  have h24len := congrArg List.length h24
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h24len
  simp only [bad25,List.length_append,List.length_cons,List.length_nil] at h24len
  have hP8 : 8≤P.length := by omega
  have hA8 : 8≤A.length := by omega
  have hS8 : 8≤S.length := by omega
  have hE8 : 8≤E.length := by omega
  have hB7 : 7≤B.length := by omega
  have hp7 : (P.take 7).length=7 := List.length_take_of_le (by omega)
  have ha8 : (A.take 8).length=8 := List.length_take_of_le hA8
  have hs8 : (S.take 8).length=8 := List.length_take_of_le hS8
  have hSinv : S.take 8∈inv (A.take 8) [13] 1 1 0 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0
        (0+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0) 8=
        A.take 8++(A.drop 8++[16]) := by
      rw [h20,←List.append_assoc,List.take_append_drop]
    have hm := full_padded_prefix_mem S [13] (A.take 8) (A.drop 8++[16])
      1 0 0 1 0 8 hS hGS (by decide) (by decide) (by decide) hSr
      (by rw [ha8]; exact hS8) hSeedS hc
    simpa only [ha8] using hm
  have hAinv : A.take 8∈inv (10::(P.take 8).take 7) [7] 0 0 4 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 0 1
        (4+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
        (10::P.take 7)++P.drop 7 := by
      rw [h22,List.cons_append,List.take_append_drop]
    have hm := full_padded_prefix_mem A [7] (10::P.take 7) (P.drop 7)
      0 1 1 0 4 4 hA hGA (by decide) (by decide) (by decide) hAr
      (by simp only [List.length_cons,hp7]; exact hA8) hSeedA hc
    have hmin : min (7:Nat) 8=7 := by decide
    simpa only [List.length_cons,hp7,List.take_take,hmin] using hm
  have hPinv : P.take 8∈inv bad25 [7] 1 0 1 := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned P 1 1) 0 0
        (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned P 1 1).reverse 0) 2=
        bad25++(V++[4]) := by simpa only [List.append_assoc] using h24
    have hm := full_padded_prefix_mem P [7] bad25 (V++[4])
      1 1 0 0 1 2 hP hGP (by decide) (by decide) (by decide) hPr hP8 hSeedP hc
    simpa only [bad25,List.length_cons,List.length_nil] using hm
  have hLate := of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp late_rows_check) (P.take 8) hPinv))
      (A.take 8) hAinv)
  have hArows : A.take 8=bad21 9 ∨ A.take 8=bad21 10 := by
    rcases hLate with hNil | hRows
    · exact False.elim (by simpa only [hNil,List.not_mem_nil] using hSinv)
    · exact hRows
  have hEinv : E.take 8∈before18 (S.take 8) := by
    have hc : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
        (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
        S.take 8++(S.drop 8++[4]) := by
      rw [h18,←List.append_assoc,List.take_append_drop]
    rcases hSeedE with h4 | h9
    · apply List.mem_append_left
      have hm := full_padded_prefix_mem E [4] (S.take 8) (S.drop 8++[4])
        1 1 0 0 3 2 hE hGE (by decide) (by decide) (by decide) hEr
        (by rw [hs8]; exact hE8) h4 hc
      simpa only [hs8] using hm
    · apply List.mem_append_right
      have hm := full_padded_prefix_mem E [9] (S.take 8) (S.drop 8++[4])
        1 1 0 0 3 2 hE hGE (by decide) (by decide) (by decide) hEr
        (by rw [hs8]; exact hE8) h9 hc
      simpa only [hs8] using hm
  have finish (a : Nat) (ha : a=9 ∨ a=10) (hArow : A.take 8=bad21 a) : False := by
    have hSrow : S.take 8∈inv (bad21 a) [13] 1 1 0 := by
      simpa only [hArow] using hSinv
    have hEarly := of_decide_eq_true
      ((List.all_eq_true.mp ((List.all_eq_true.mp (early_rows_check a ha))
        (S.take 8) hSrow)) (E.take 8) hEinv)
    by_cases hB8 : 8≤B.length
    · have hm := sixteen_prefix_mem B E 8 hB hGB hBr hSeedB hB8 h16
      simpa only [hEarly.1,List.not_mem_nil] using hm
    · have hEeq : E.length=8 := by omega
      have hEtake : E.take 8=E := List.take_of_length_le (by omega)
      have hm := sixteen_prefix_mem B E 7 hB hGB hBr hSeedB hB7 h16
      rcases hEarly.2 with hNil | hLast
      · have hmin : min (7:Nat) 8=7 := by decide
        have hNil' : before16 (E.take 7)=[] := by
          simpa only [List.take_take,hmin] using hNil
        simpa only [hNil',List.not_mem_nil] using hm
      · exact hLast (by simpa only [hEtake] using hElast)
  rcases hArows with h9 | h10
  · exact finish 9 (Or.inl rfl) h9
  · exact finish 10 (Or.inr rfl) h10

#print axioms late_rows_check
#print axioms early_rows_check
#print axioms full_padded_prefix_mem
#print axioms sixteen_prefix_mem
#print axioms complete_phase16_to24_bad_prefix_impossible
end PhaseSixteenTwentyFourHighSevenExclusion
end UniformCapLeftTailDynamics
