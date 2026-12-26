import P196.Actual196SmallPairPredecessors

/-!
A complete decimal-word witness for the surviving growing B gap-six pattern.
The displayed seed is explicit and is not asserted to lie on the orbit of196.
All twelve values, canonical decimal words, eleven growth tags, and full
in-range successor-column relations are stated below as closed certificates.
This source is a pending draft: exact defining APIs and strict Lean compilation
must be checked before its certificates are admitted.
-/
namespace GrowingBGapSixCompleteWord

open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def seed : Nat := 92974854064444444444444440000000000000000000000001

def n0 : Nat := 92974854064444444444444440000000000000000000000001
def digits0 (i : Nat) : Nat := (n0/10^i)%10

theorem value_at_0 : orbit seed 0=n0 := by
  decide +kernel

theorem canonical_number_0 : Canonical n0 digits0 50 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits0
    omega
  · decide +kernel

theorem canonical_orbit_0 : Canonical (orbit seed 0) digits0 50 := by
  rw [value_at_0]
  exact canonical_number_0

theorem prefix_at_0 :
    wordPrefix (columnSum digits0 50) 3=[10,2,9] := by
  decide +kernel

theorem growth_at_0 : carry (columnSum digits0 50) 50=1 := by
  decide +kernel

def n1 : Nat := 102974854064444444444444444444444444444446045847930
def digits1 (i : Nat) : Nat := (n1/10^i)%10

theorem value_at_1 : orbit seed 1=n1 := by
  decide +kernel

theorem canonical_number_1 : Canonical n1 digits1 51 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits1
    omega
  · decide +kernel

theorem canonical_orbit_1 : Canonical (orbit seed 1) digits1 51 := by
  rw [value_at_1]
  exact canonical_number_1

theorem prefix_at_1 :
    wordPrefix (columnSum digits1 51) 3=[1,3,11] := by
  decide +kernel

theorem growth_at_1 : carry (columnSum digits1 51) 51=0 := by
  decide +kernel

def n2 : Nat := 142723394708888888888888888888888888888906504327131
def digits2 (i : Nat) : Nat := (n2/10^i)%10

theorem value_at_2 : orbit seed 2=n2 := by
  decide +kernel

theorem canonical_number_2 : Canonical n2 digits2 51 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits2
    omega
  · decide +kernel

theorem canonical_orbit_2 : Canonical (orbit seed 2) digits2 51 := by
  rw [value_at_2]
  exact canonical_number_2

theorem prefix_at_2 :
    wordPrefix (columnSum digits2 51) 3=[2,7,3] := by
  decide +kernel

theorem growth_at_2 : carry (columnSum digits2 51) 51=0 := by
  decide +kernel

def n3 : Nat := 274446800318777777777777777777777777777713997654372
def digits3 (i : Nat) : Nat := (n3/10^i)%10

theorem value_at_3 : orbit seed 3=n3 := by
  decide +kernel

theorem canonical_number_3 : Canonical n3 digits3 51 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits3
    omega
  · decide +kernel

theorem canonical_orbit_3 : Canonical (orbit seed 3) digits3 51 := by
  rw [value_at_3]
  exact canonical_number_3

theorem prefix_at_3 :
    wordPrefix (columnSum digits3 51) 3=[4,14,7] := by
  decide +kernel

theorem growth_at_3 : carry (columnSum digits3 51) 51=0 := by
  decide +kernel

def n4 : Nat := 547903599636555555555555555555555555555527006298844
def digits4 (i : Nat) : Nat := (n4/10^i)%10

theorem value_at_4 : orbit seed 4=n4 := by
  decide +kernel

theorem canonical_number_4 : Canonical n4 digits4 51 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits4
    omega
  · decide +kernel

theorem canonical_orbit_4 : Canonical (orbit seed 4) digits4 51 := by
  rw [value_at_4]
  exact canonical_number_4

theorem prefix_at_4 :
    wordPrefix (columnSum digits4 51) 3=[9,8,15] := by
  decide +kernel

theorem growth_at_4 : carry (columnSum digits4 51) 51=0 := by
  decide +kernel

def n5 : Nat := 996796200362111111111111111111111111111164001608589
def digits5 (i : Nat) : Nat := (n5/10^i)%10

theorem value_at_5 : orbit seed 5=n5 := by
  decide +kernel

theorem canonical_number_5 : Canonical n5 digits5 51 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits5
    omega
  · decide +kernel

theorem canonical_orbit_5 : Canonical (orbit seed 5) digits5 51 := by
  rw [value_at_5]
  exact canonical_number_5

theorem prefix_at_5 :
    wordPrefix (columnSum digits5 51) 3=[18,17,11] := by
  decide +kernel

theorem growth_at_5 : carry (columnSum digits5 51) 51=1 := by
  decide +kernel

def n6 : Nat := 1982602300823222222222222222222222222222427004306288
def digits6 (i : Nat) : Nat := (n6/10^i)%10

theorem value_at_6 : orbit seed 6=n6 := by
  decide +kernel

theorem canonical_number_6 : Canonical n6 digits6 52 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits6
    omega
  · decide +kernel

theorem canonical_orbit_6 : Canonical (orbit seed 6) digits6 52 := by
  rw [value_at_6]
  exact canonical_number_6

theorem prefix_at_6 :
    wordPrefix (columnSum digits6 52) 3=[9,17,10] := by
  decide +kernel

theorem growth_at_6 : carry (columnSum digits6 52) 52=1 := by
  decide +kernel

def n7 : Nat := 10808636308065444444444444444444444444445707036369179
def digits7 (i : Nat) : Nat := (n7/10^i)%10

theorem value_at_7 : orbit seed 7=n7 := by
  decide +kernel

theorem canonical_number_7 : Canonical n7 digits7 53 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits7
    omega
  · decide +kernel

theorem canonical_orbit_7 : Canonical (orbit seed 7) digits7 53 := by
  rw [value_at_7]
  exact canonical_number_7

theorem prefix_at_7 :
    wordPrefix (columnSum digits7 53) 3=[10,7,9] := by
  decide +kernel

theorem growth_at_7 : carry (columnSum digits7 53) 53=1 := by
  decide +kernel

def n8 : Nat := 108004999378819888888888888888888888888901787400049980
def digits8 (i : Nat) : Nat := (n8/10^i)%10

theorem value_at_8 : orbit seed 8=n8 := by
  decide +kernel

theorem canonical_number_8 : Canonical n8 digits8 54 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits8
    omega
  · decide +kernel

theorem canonical_orbit_8 : Canonical (orbit seed 8) digits8 54 := by
  rw [value_at_8]
  exact canonical_number_8

theorem prefix_at_8 :
    wordPrefix (columnSum digits8 54) 3=[1,8,17] := by
  decide +kernel

theorem growth_at_8 : carry (columnSum digits8 54) 54=0 := by
  decide +kernel

def n9 : Nat := 197945004165929777777777777777777777777820661399450781
def digits9 (i : Nat) : Nat := (n9/10^i)%10

theorem value_at_9 : orbit seed 9=n9 := by
  decide +kernel

theorem canonical_number_9 : Canonical n9 digits9 54 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits9
    omega
  · decide +kernel

theorem canonical_orbit_9 : Canonical (orbit seed 9) digits9 54 := by
  rw [value_at_9]
  exact canonical_number_9

theorem prefix_at_9 :
    wordPrefix (columnSum digits9 54) 3=[2,17,14] := by
  decide +kernel

theorem growth_at_9 : carry (columnSum digits9 54) 54=0 := by
  decide +kernel

def n10 : Nat := 384999997331958555555555555555555555555750222800000572
def digits10 (i : Nat) : Nat := (n10/10^i)%10

theorem value_at_10 : orbit seed 10=n10 := by
  decide +kernel

theorem canonical_number_10 : Canonical n10 digits10 54 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits10
    omega
  · decide +kernel

theorem canonical_orbit_10 : Canonical (orbit seed 10) digits10 54 := by
  rw [value_at_10]
  exact canonical_number_10

theorem prefix_at_10 :
    wordPrefix (columnSum digits10 54) 3=[5,15,9] := by
  decide +kernel

theorem growth_at_10 : carry (columnSum digits10 54) 54=0 := by
  decide +kernel

def n11 : Nat := 660000005554016111111111111111111111111609356600000055
def digits11 (i : Nat) : Nat := (n11/10^i)%10

theorem value_at_11 : orbit seed 11=n11 := by
  decide +kernel

theorem canonical_number_11 : Canonical n11 digits11 54 := by
  refine ⟨by decide,?_,by decide,?_⟩
  · intro i _hi
    unfold digits11
    omega
  · decide +kernel

theorem canonical_orbit_11 : Canonical (orbit seed 11) digits11 54 := by
  rw [value_at_11]
  exact canonical_number_11

theorem prefix_at_11 :
    wordPrefix (columnSum digits11 54) 10=[11,11,0,0,0,0,0,0,11,11] := by
  decide +kernel

theorem next_width_0 : nextWidth (columnSum digits0 50) 50=51 := by
  decide +kernel

private theorem columns_fin_0 : ∀ i : Fin 51,
    nextColumns (columnSum digits0 50) 50 i.val=
      columnSum digits1 51 i.val := by
  decide +kernel

theorem columns_at_0 (i : Nat) (hi : i<51) :
    nextColumns (columnSum digits0 50) 50 i=
      columnSum digits1 51 i := by
  exact columns_fin_0 ⟨i,hi⟩

theorem next_width_1 : nextWidth (columnSum digits1 51) 51=51 := by
  decide +kernel

private theorem columns_fin_1 : ∀ i : Fin 51,
    nextColumns (columnSum digits1 51) 51 i.val=
      columnSum digits2 51 i.val := by
  decide +kernel

theorem columns_at_1 (i : Nat) (hi : i<51) :
    nextColumns (columnSum digits1 51) 51 i=
      columnSum digits2 51 i := by
  exact columns_fin_1 ⟨i,hi⟩

theorem next_width_2 : nextWidth (columnSum digits2 51) 51=51 := by
  decide +kernel

private theorem columns_fin_2 : ∀ i : Fin 51,
    nextColumns (columnSum digits2 51) 51 i.val=
      columnSum digits3 51 i.val := by
  decide +kernel

theorem columns_at_2 (i : Nat) (hi : i<51) :
    nextColumns (columnSum digits2 51) 51 i=
      columnSum digits3 51 i := by
  exact columns_fin_2 ⟨i,hi⟩

theorem next_width_3 : nextWidth (columnSum digits3 51) 51=51 := by
  decide +kernel

private theorem columns_fin_3 : ∀ i : Fin 51,
    nextColumns (columnSum digits3 51) 51 i.val=
      columnSum digits4 51 i.val := by
  decide +kernel

theorem columns_at_3 (i : Nat) (hi : i<51) :
    nextColumns (columnSum digits3 51) 51 i=
      columnSum digits4 51 i := by
  exact columns_fin_3 ⟨i,hi⟩

theorem next_width_4 : nextWidth (columnSum digits4 51) 51=51 := by
  decide +kernel

private theorem columns_fin_4 : ∀ i : Fin 51,
    nextColumns (columnSum digits4 51) 51 i.val=
      columnSum digits5 51 i.val := by
  decide +kernel

theorem columns_at_4 (i : Nat) (hi : i<51) :
    nextColumns (columnSum digits4 51) 51 i=
      columnSum digits5 51 i := by
  exact columns_fin_4 ⟨i,hi⟩

theorem next_width_5 : nextWidth (columnSum digits5 51) 51=52 := by
  decide +kernel

private theorem columns_fin_5 : ∀ i : Fin 52,
    nextColumns (columnSum digits5 51) 51 i.val=
      columnSum digits6 52 i.val := by
  decide +kernel

theorem columns_at_5 (i : Nat) (hi : i<52) :
    nextColumns (columnSum digits5 51) 51 i=
      columnSum digits6 52 i := by
  exact columns_fin_5 ⟨i,hi⟩

theorem next_width_6 : nextWidth (columnSum digits6 52) 52=53 := by
  decide +kernel

private theorem columns_fin_6 : ∀ i : Fin 53,
    nextColumns (columnSum digits6 52) 52 i.val=
      columnSum digits7 53 i.val := by
  decide +kernel

theorem columns_at_6 (i : Nat) (hi : i<53) :
    nextColumns (columnSum digits6 52) 52 i=
      columnSum digits7 53 i := by
  exact columns_fin_6 ⟨i,hi⟩

theorem next_width_7 : nextWidth (columnSum digits7 53) 53=54 := by
  decide +kernel

private theorem columns_fin_7 : ∀ i : Fin 54,
    nextColumns (columnSum digits7 53) 53 i.val=
      columnSum digits8 54 i.val := by
  decide +kernel

theorem columns_at_7 (i : Nat) (hi : i<54) :
    nextColumns (columnSum digits7 53) 53 i=
      columnSum digits8 54 i := by
  exact columns_fin_7 ⟨i,hi⟩

theorem next_width_8 : nextWidth (columnSum digits8 54) 54=54 := by
  decide +kernel

private theorem columns_fin_8 : ∀ i : Fin 54,
    nextColumns (columnSum digits8 54) 54 i.val=
      columnSum digits9 54 i.val := by
  decide +kernel

theorem columns_at_8 (i : Nat) (hi : i<54) :
    nextColumns (columnSum digits8 54) 54 i=
      columnSum digits9 54 i := by
  exact columns_fin_8 ⟨i,hi⟩

theorem next_width_9 : nextWidth (columnSum digits9 54) 54=54 := by
  decide +kernel

private theorem columns_fin_9 : ∀ i : Fin 54,
    nextColumns (columnSum digits9 54) 54 i.val=
      columnSum digits10 54 i.val := by
  decide +kernel

theorem columns_at_9 (i : Nat) (hi : i<54) :
    nextColumns (columnSum digits9 54) 54 i=
      columnSum digits10 54 i := by
  exact columns_fin_9 ⟨i,hi⟩

theorem next_width_10 : nextWidth (columnSum digits10 54) 54=54 := by
  decide +kernel

private theorem columns_fin_10 : ∀ i : Fin 54,
    nextColumns (columnSum digits10 54) 54 i.val=
      columnSum digits11 54 i.val := by
  decide +kernel

theorem columns_at_10 (i : Nat) (hi : i<54) :
    nextColumns (columnSum digits10 54) 54 i=
      columnSum digits11 54 i := by
  exact columns_fin_10 ⟨i,hi⟩

theorem final_width_bound : 2*6+8≤54 := by decide

theorem seed_distinct_from_196 : seed≠196 := by decide +kernel

#print axioms value_at_0
#print axioms canonical_orbit_0
#print axioms prefix_at_0
#print axioms growth_at_0
#print axioms next_width_0
#print axioms columns_at_0
#print axioms value_at_1
#print axioms canonical_orbit_1
#print axioms prefix_at_1
#print axioms growth_at_1
#print axioms next_width_1
#print axioms columns_at_1
#print axioms value_at_2
#print axioms canonical_orbit_2
#print axioms prefix_at_2
#print axioms growth_at_2
#print axioms next_width_2
#print axioms columns_at_2
#print axioms value_at_3
#print axioms canonical_orbit_3
#print axioms prefix_at_3
#print axioms growth_at_3
#print axioms next_width_3
#print axioms columns_at_3
#print axioms value_at_4
#print axioms canonical_orbit_4
#print axioms prefix_at_4
#print axioms growth_at_4
#print axioms next_width_4
#print axioms columns_at_4
#print axioms value_at_5
#print axioms canonical_orbit_5
#print axioms prefix_at_5
#print axioms growth_at_5
#print axioms next_width_5
#print axioms columns_at_5
#print axioms value_at_6
#print axioms canonical_orbit_6
#print axioms prefix_at_6
#print axioms growth_at_6
#print axioms next_width_6
#print axioms columns_at_6
#print axioms value_at_7
#print axioms canonical_orbit_7
#print axioms prefix_at_7
#print axioms growth_at_7
#print axioms next_width_7
#print axioms columns_at_7
#print axioms value_at_8
#print axioms canonical_orbit_8
#print axioms prefix_at_8
#print axioms growth_at_8
#print axioms next_width_8
#print axioms columns_at_8
#print axioms value_at_9
#print axioms canonical_orbit_9
#print axioms prefix_at_9
#print axioms growth_at_9
#print axioms next_width_9
#print axioms columns_at_9
#print axioms value_at_10
#print axioms canonical_orbit_10
#print axioms prefix_at_10
#print axioms growth_at_10
#print axioms next_width_10
#print axioms columns_at_10
#print axioms value_at_11
#print axioms canonical_orbit_11
#print axioms prefix_at_11
#print axioms final_width_bound
#print axioms seed_distinct_from_196

end GrowingBGapSixCompleteWord
