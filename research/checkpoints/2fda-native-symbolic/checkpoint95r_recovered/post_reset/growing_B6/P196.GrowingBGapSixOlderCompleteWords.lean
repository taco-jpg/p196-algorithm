import P196.Actual196SmallPairPredecessors

/-!
Three complete-word witnesses extending the growing B gap-six outer history.
These are explicit seeds, with no assertion of reachability from196.
Every displayed row has the required old prefix, growth tag, canonical digits,
full successor-column relations, and compatible residues. The final full word
is explicitly shown not to be a palindrome-predecessor BadWord.
Strict Lean compilation and dependency verification remain pending.
-/
namespace GrowingBGapSixOlderCompleteWords
open Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth
open CarryHistory NormalizationBridge SevenColumnProjection Direct196Overflow
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace NonGrowFour

def seed : Nat := 51499991972222222222222211000000000000000103424000

def number : Nat → Nat
  | 0 => 51499991972222222222222211000000000000000103424000
  | 1 => 51542422072222222222222222222222222222228023423415
  | 2 => 102974854154444444444444444444444444444455045847930
  | 3 => 142723394708888888888888888888888888888906504327131
  | 4 => 274446800318777777777777777777777777777713997654372
  | 5 => 547903599636555555555555555555555555555527006298844
  | 6 => 996796200362111111111111111111111111111164001608589
  | 7 => 1982602300823222222222222222222222222222427004306288
  | 8 => 10808636308065444444444444444444444444445707036369179
  | 9 => 108004999378819888888888888888888888888901787400049980
  | 10 => 197945004165929777777777777777777777777820661399450781
  | 11 => 384999997331958555555555555555555555555750222800000572
  | 12 => 660000005554016111111111111111111111111609356600000055
  | _ => 0

def width : Nat → Nat
  | 0 => 50
  | 1 => 50
  | 2 => 51
  | 3 => 51
  | 4 => 51
  | 5 => 51
  | 6 => 51
  | 7 => 52
  | 8 => 53
  | 9 => 54
  | 10 => 54
  | 11 => 54
  | 12 => 54
  | _ => 0

def growth : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => 0

def wantedPrefix : Nat → List Nat
  | 0 => [5,1,4]
  | 1 => [10,2,9]
  | 2 => [1,3,11]
  | 3 => [2,7,3]
  | 4 => [4,14,7]
  | 5 => [9,8,15]
  | 6 => [18,17,11]
  | 7 => [9,17,10]
  | 8 => [10,7,9]
  | 9 => [1,8,17]
  | 10 => [2,17,14]
  | 11 => [5,15,9]
  | 12 => [11,11,0,0,0,0,0,0,11,11]
  | _ => []

def digits (k i : Nat) : Nat := (number k/10^i)%10

theorem orbit_values : ∀ k : Fin 13, orbit seed k.val=number k.val := by
  decide +kernel

private theorem canonical_checks : ∀ k : Fin 13,
    0<width k.val ∧ 0<digits k.val (width k.val-1) ∧
      value (digits k.val) (width k.val)=number k.val := by
  decide +kernel

theorem canonical_rows (k : Fin 13) :
    Canonical (orbit seed k.val) (digits k.val) (width k.val) := by
  rw [orbit_values k]
  obtain ⟨hwidth,hlead,hvalue⟩ := canonical_checks k
  refine ⟨hwidth,?_,hlead,hvalue⟩
  intro i _hi
  unfold digits
  omega

theorem required_prefixes : ∀ k : Fin 13,
    wordPrefix (columnSum (digits k.val) (width k.val))
      (wantedPrefix k.val).length=wantedPrefix k.val := by
  decide +kernel

theorem growth_tags : ∀ k : Fin 12,
    carry (columnSum (digits k.val) (width k.val)) (width k.val)=growth k.val := by
  decide +kernel

theorem widths_follow : ∀ k : Fin 12,
    nextWidth (columnSum (digits k.val) (width k.val)) (width k.val)=width (k.val+1) := by
  decide +kernel

private theorem columns_finite : ∀ k : Fin 12, ∀ i : Fin (width (k.val+1)),
    nextColumns (columnSum (digits k.val) (width k.val)) (width k.val) i.val=
      columnSum (digits (k.val+1)) (width (k.val+1)) i.val := by
  decide +kernel

theorem full_columns (k : Fin 12) (i : Nat) (hi : i<width (k.val+1)) :
    nextColumns (columnSum (digits k.val) (width k.val)) (width k.val) i=
      columnSum (digits (k.val+1)) (width (k.val+1)) i := by
  exact columns_finite k ⟨i,hi⟩

theorem all_divisible_eleven : ∀ k : Fin 13, orbit seed k.val%11=0 := by
  decide +kernel

theorem compatible_mod_nine : ∀ k : Fin 13,
    orbit seed k.val%9=(196*2^(5+k.val))%9 := by
  decide +kernel

theorem all_prefixes_in_W3 : ∀ k : Fin 13,
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode
        (wordPrefix (columnSum (digits k.val) (width k.val)) 3))=some 0 := by
  decide +kernel

theorem all_rows_nonpalindromic : ∀ k : Fin 13, ¬Palindrome (orbit seed k.val) := by
  decide +kernel

theorem final_not_badword :
    ¬BadWord (width 12) (columnSum (digits 12) (width 12)) := by
  intro h
  have h0 : columnSum (digits 12) (width 12) 0=11 := by decide +kernel
  have h10 : columnSum (digits 12) (width 12) 10=10 := by decide +kernel
  rcases h with hsmall | hbinary
  · have hle := hsmall 0 (by decide)
    omega
  · have heq := hbinary.2 10 (by decide)
    omega

theorem large_enough : 2*6+8≤width 12 := by decide

#print axioms orbit_values
#print axioms canonical_rows
#print axioms required_prefixes
#print axioms growth_tags
#print axioms widths_follow
#print axioms full_columns
#print axioms all_divisible_eleven
#print axioms compatible_mod_nine
#print axioms all_prefixes_in_W3
#print axioms all_rows_nonpalindromic
#print axioms final_not_badword
#print axioms large_enough

end NonGrowFour

namespace NonGrowNine

def seed : Nat := 51939399999999999999999992222222222222223023030000

def number : Nat → Nat
  | 0 => 51939399999999999999999992222222222222223023030000
  | 1 => 51942432032222222222222222222222222222223022423915
  | 2 => 103874854064444444444444444444444444444446045848830
  | 3 => 142723394708888888888888888888888888888906504327131
  | 4 => 274446800318777777777777777777777777777713997654372
  | 5 => 547903599636555555555555555555555555555527006298844
  | 6 => 996796200362111111111111111111111111111164001608589
  | 7 => 1982602300823222222222222222222222222222427004306288
  | 8 => 10808636308065444444444444444444444444445707036369179
  | 9 => 108004999378819888888888888888888888888901787400049980
  | 10 => 197945004165929777777777777777777777777820661399450781
  | 11 => 384999997331958555555555555555555555555750222800000572
  | 12 => 660000005554016111111111111111111111111609356600000055
  | _ => 0

def width : Nat → Nat
  | 0 => 50
  | 1 => 50
  | 2 => 51
  | 3 => 51
  | 4 => 51
  | 5 => 51
  | 6 => 51
  | 7 => 52
  | 8 => 53
  | 9 => 54
  | 10 => 54
  | 11 => 54
  | 12 => 54
  | _ => 0

def growth : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => 0

def wantedPrefix : Nat → List Nat
  | 0 => [5,1,9]
  | 1 => [10,2,18]
  | 2 => [1,3,11]
  | 3 => [2,7,3]
  | 4 => [4,14,7]
  | 5 => [9,8,15]
  | 6 => [18,17,11]
  | 7 => [9,17,10]
  | 8 => [10,7,9]
  | 9 => [1,8,17]
  | 10 => [2,17,14]
  | 11 => [5,15,9]
  | 12 => [11,11,0,0,0,0,0,0,11,11]
  | _ => []

def digits (k i : Nat) : Nat := (number k/10^i)%10

theorem orbit_values : ∀ k : Fin 13, orbit seed k.val=number k.val := by
  decide +kernel

private theorem canonical_checks : ∀ k : Fin 13,
    0<width k.val ∧ 0<digits k.val (width k.val-1) ∧
      value (digits k.val) (width k.val)=number k.val := by
  decide +kernel

theorem canonical_rows (k : Fin 13) :
    Canonical (orbit seed k.val) (digits k.val) (width k.val) := by
  rw [orbit_values k]
  obtain ⟨hwidth,hlead,hvalue⟩ := canonical_checks k
  refine ⟨hwidth,?_,hlead,hvalue⟩
  intro i _hi
  unfold digits
  omega

theorem required_prefixes : ∀ k : Fin 13,
    wordPrefix (columnSum (digits k.val) (width k.val))
      (wantedPrefix k.val).length=wantedPrefix k.val := by
  decide +kernel

theorem growth_tags : ∀ k : Fin 12,
    carry (columnSum (digits k.val) (width k.val)) (width k.val)=growth k.val := by
  decide +kernel

theorem widths_follow : ∀ k : Fin 12,
    nextWidth (columnSum (digits k.val) (width k.val)) (width k.val)=width (k.val+1) := by
  decide +kernel

private theorem columns_finite : ∀ k : Fin 12, ∀ i : Fin (width (k.val+1)),
    nextColumns (columnSum (digits k.val) (width k.val)) (width k.val) i.val=
      columnSum (digits (k.val+1)) (width (k.val+1)) i.val := by
  decide +kernel

theorem full_columns (k : Fin 12) (i : Nat) (hi : i<width (k.val+1)) :
    nextColumns (columnSum (digits k.val) (width k.val)) (width k.val) i=
      columnSum (digits (k.val+1)) (width (k.val+1)) i := by
  exact columns_finite k ⟨i,hi⟩

theorem all_divisible_eleven : ∀ k : Fin 13, orbit seed k.val%11=0 := by
  decide +kernel

theorem compatible_mod_nine : ∀ k : Fin 13,
    orbit seed k.val%9=(196*2^(5+k.val))%9 := by
  decide +kernel

theorem all_prefixes_in_W3 : ∀ k : Fin 13,
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode
        (wordPrefix (columnSum (digits k.val) (width k.val)) 3))=some 0 := by
  decide +kernel

theorem all_rows_nonpalindromic : ∀ k : Fin 13, ¬Palindrome (orbit seed k.val) := by
  decide +kernel

theorem final_not_badword :
    ¬BadWord (width 12) (columnSum (digits 12) (width 12)) := by
  intro h
  have h0 : columnSum (digits 12) (width 12) 0=11 := by decide +kernel
  have h10 : columnSum (digits 12) (width 12) 10=10 := by decide +kernel
  rcases h with hsmall | hbinary
  · have hle := hsmall 0 (by decide)
    omega
  · have heq := hbinary.2 10 (by decide)
    omega

theorem large_enough : 2*6+8≤width 12 := by decide

#print axioms orbit_values
#print axioms canonical_rows
#print axioms required_prefixes
#print axioms growth_tags
#print axioms widths_follow
#print axioms full_columns
#print axioms all_divisible_eleven
#print axioms compatible_mod_nine
#print axioms all_prefixes_in_W3
#print axioms all_rows_nonpalindromic
#print axioms final_not_badword
#print axioms large_enough

end NonGrowNine

namespace GrowSix

def seed : Nat := 99613504160000000000000000000000000000003000000030

def number : Nat → Nat
  | 0 => 99613504160000000000000000000000000000003000000030
  | 1 => 102613504190000000000000000000000000000009140531729
  | 2 => 1029748546090000000000000000000000000000100545847930
  | 3 => 1427233996100000000000000000000000000001007004327131
  | 4 => 2744468003101000000000000000000000000001023997654372
  | 5 => 5479035996302000000000000000000000000002037006298844
  | 6 => 9967962003604000000000000000000000000004074001608589
  | 7 => 19826023008308000000000000000000000000008137004306288
  | 8 => 108086363081488000000000000000000000000088517036369179
  | 9 => 1080049993797368000000000000000000000000972697400049980
  | 10 => 1979450041760158000000000000000000000009610671399450781
  | 11 => 3849999973520327000000000000000000000018121342800000572
  | 12 => 6600000055951545100000000000000000000025351596600000055
  | _ => 0

def width : Nat → Nat
  | 0 => 50
  | 1 => 51
  | 2 => 52
  | 3 => 52
  | 4 => 52
  | 5 => 52
  | 6 => 52
  | 7 => 53
  | 8 => 54
  | 9 => 55
  | 10 => 55
  | 11 => 55
  | 12 => 55
  | _ => 0

def growth : Nat → Nat
  | 0 => 1
  | 1 => 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => 0

def wantedPrefix : Nat → List Nat
  | 0 => [9,12,6]
  | 1 => [10,2,9]
  | 2 => [1,3,11]
  | 3 => [2,7,3]
  | 4 => [4,14,7]
  | 5 => [9,8,15]
  | 6 => [18,17,11]
  | 7 => [9,17,10]
  | 8 => [10,7,9]
  | 9 => [1,8,17]
  | 10 => [2,17,14]
  | 11 => [5,15,9]
  | 12 => [11,11,0,0,0,0,0,0,11,11]
  | _ => []

def digits (k i : Nat) : Nat := (number k/10^i)%10

theorem orbit_values : ∀ k : Fin 13, orbit seed k.val=number k.val := by
  decide +kernel

private theorem canonical_checks : ∀ k : Fin 13,
    0<width k.val ∧ 0<digits k.val (width k.val-1) ∧
      value (digits k.val) (width k.val)=number k.val := by
  decide +kernel

theorem canonical_rows (k : Fin 13) :
    Canonical (orbit seed k.val) (digits k.val) (width k.val) := by
  rw [orbit_values k]
  obtain ⟨hwidth,hlead,hvalue⟩ := canonical_checks k
  refine ⟨hwidth,?_,hlead,hvalue⟩
  intro i _hi
  unfold digits
  omega

theorem required_prefixes : ∀ k : Fin 13,
    wordPrefix (columnSum (digits k.val) (width k.val))
      (wantedPrefix k.val).length=wantedPrefix k.val := by
  decide +kernel

theorem growth_tags : ∀ k : Fin 12,
    carry (columnSum (digits k.val) (width k.val)) (width k.val)=growth k.val := by
  decide +kernel

theorem widths_follow : ∀ k : Fin 12,
    nextWidth (columnSum (digits k.val) (width k.val)) (width k.val)=width (k.val+1) := by
  decide +kernel

private theorem columns_finite : ∀ k : Fin 12, ∀ i : Fin (width (k.val+1)),
    nextColumns (columnSum (digits k.val) (width k.val)) (width k.val) i.val=
      columnSum (digits (k.val+1)) (width (k.val+1)) i.val := by
  decide +kernel

theorem full_columns (k : Fin 12) (i : Nat) (hi : i<width (k.val+1)) :
    nextColumns (columnSum (digits k.val) (width k.val)) (width k.val) i=
      columnSum (digits (k.val+1)) (width (k.val+1)) i := by
  exact columns_finite k ⟨i,hi⟩

theorem all_divisible_eleven : ∀ k : Fin 13, orbit seed k.val%11=0 := by
  decide +kernel

theorem compatible_mod_nine : ∀ k : Fin 13,
    orbit seed k.val%9=(196*2^(1+k.val))%9 := by
  decide +kernel

theorem all_prefixes_in_W3 : ∀ k : Fin 13,
    Agent124.CodeCert.lookupC Agent124.FwdW3.fset
      (SevenColumn.Certificate.wordCode
        (wordPrefix (columnSum (digits k.val) (width k.val)) 3))=some 0 := by
  decide +kernel

theorem all_rows_nonpalindromic : ∀ k : Fin 13, ¬Palindrome (orbit seed k.val) := by
  decide +kernel

theorem final_not_badword :
    ¬BadWord (width 12) (columnSum (digits 12) (width 12)) := by
  intro h
  have h0 : columnSum (digits 12) (width 12) 0=11 := by decide +kernel
  have h10 : columnSum (digits 12) (width 12) 10=18 := by decide +kernel
  rcases h with hsmall | hbinary
  · have hle := hsmall 0 (by decide)
    omega
  · have heq := hbinary.2 10 (by decide)
    omega

theorem large_enough : 2*6+8≤width 12 := by decide

#print axioms orbit_values
#print axioms canonical_rows
#print axioms required_prefixes
#print axioms growth_tags
#print axioms widths_follow
#print axioms full_columns
#print axioms all_divisible_eleven
#print axioms compatible_mod_nine
#print axioms all_prefixes_in_W3
#print axioms all_rows_nonpalindromic
#print axioms final_not_badword
#print axioms large_enough

end GrowSix

end GrowingBGapSixOlderCompleteWords
