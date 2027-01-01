import Lean
import P196.Direct196Overflow.COneAOneG47FirstKZero

/-!
SOURCE_ONLY_UNCOMPILED.
The caller's SAME actual K row and complete supplied K->J map retain
the first surviving G47 branch's target coordinates6/7/8=6/1/9.
The conditional actual cap forces K7/8=0/9 with all three own-width
cut pairs. This theorem creates no new predecessor witness.
-/
namespace Direct196Overflow.COneAOneG47FirstKImage
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG47FirstKZero
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

macro "reuseG47FirstKCap[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.COneAOneG47FirstKZero
  let space := `Direct196Overflow.COneAOneG47FirstKZero
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem flat_nine_below_thirteen
    (x b : Nat) (bounded : x≤12) (bit : b≤1)
    (reverse : 1=(x+b)/10)
    (emitted : 9=x%10+(x+b)%10) : x=9 ∧ b=1 := by
  have lower : 9≤x := by omega
  by_cases edge : x=9
  · refine ⟨edge,?_⟩
    rw [edge] at reverse
    omega
  · have interior : 10≤x := by omega
    omega

theorem actual_first_k_image_nine
    (t n m : Nat) (d : Nat → Nat) (qJ : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (next : nextWidth (columnSum d n) n=m)
    (maps : ∀ i,i<m → nextColumns (columnSum d n) n i=qJ i)
    (six : qJ 6=6) (one : qJ 7=1) (nine : qJ 8=9) :
    columnSum d n 7=0 ∧ columnSum d n 8=9 ∧
    carry (columnSum d n) 7=0 ∧ carry (columnSum d n) (n-7)=0 ∧
    carry (columnSum d n) 8=0 ∧ carry (columnSum d n) (n-8)=1 ∧
    carry (columnSum d n) 9=0 ∧ carry (columnSum d n) (n-9)=1 := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique can canU
  have three : 3≤n := by omega
  have ad := canonical_admissible _ _ _ can
  have room : 13≤n :=
    reuseG47FirstKCap[room_of_head] n (columnSum d n) three ad head
  have q0 : columnSum d n 0=7 :=
    congrArg (fun w : List Nat => w.getD 0 0) head
  have q4 : columnSum d n 4=4 :=
    congrArg (fun w : List Nat => w.getD 4 0) head
  have q5 : columnSum d n 5=9 :=
    congrArg (fun w : List Nat => w.getD 5 0) head
  have q6 : columnSum d n 6=3 :=
    congrArg (fun w : List Nat => w.getD 6 0) head
  have zero := outer_small_no_overflow (columnSum d n) n ad (by omega)
  have exactWidth : n=m := by
    simpa only [nextWidth,zero,if_true] using next
  have bit4 := carry_bounded (columnSum d n) n ad.2.2.1 4 (by omega)
  have low5 : carry (columnSum d n) 5=0 := by
    change (columnSum d n 4+carry (columnSum d n) 4)/10=0
    rw [q4]
    omega
  have low6 : carry (columnSum d n) 6=0 := by
    change (columnSum d n 5+carry (columnSum d n) 5)/10=0
    rw [q5,low5]
  have low7 : carry (columnSum d n) 7=0 := by
    change (columnSum d n 6+carry (columnSum d n) 6)/10=0
    rw [q6,low6]
  have bit7 := carry_bounded (columnSum d n) n ad.2.2.1 (n-7) (by omega)
  have emitted6 := folded_emission_no_overflow (columnSum d n) n 6
    (by omega) ad.2.2.2.1 zero
  rw [maps 6 (by omega),six,q6,low6,show n-1-6=n-7 by omega] at emitted6
  have far7 : carry (columnSum d n) (n-7)=0 := by omega
  have reverse7 := (folded_carry_transition (columnSum d n) n 7
    (by omega) ad.2.2.2.1).2
  rw [far7,show n-1-7=n-8 by omega] at reverse7
  have emitted7 := folded_emission_no_overflow (columnSum d n) n 7
    (by omega) ad.2.2.2.1 zero
  rw [maps 7 (by omega),one,low7,show n-1-7=n-8 by omega] at emitted7
  simp only [Nat.add_zero] at emitted7
  have local7 := reuseG47FirstK[flat_one_forces_zero]
    (columnSum d n 7) (carry (columnSum d n) (n-8))
    (carry_bounded (columnSum d n) n ad.2.2.1 (n-8) (by omega))
    reverse7.symm emitted7
  have qSeven := local7.1
  have far8 := local7.2
  have low8 : carry (columnSum d n) 8=0 := by
    change (columnSum d n 7+carry (columnSum d n) 7)/10=0
    rw [qSeven,low7]
  have cap := actual_first_k_zero_ninth_le_twelve t n d can head qSeven
  have bit9 := carry_bounded (columnSum d n) n ad.2.2.1 (n-9) (by omega)
  have reverse8 := (folded_carry_transition (columnSum d n) n 8
    (by omega) ad.2.2.2.1).2
  rw [far8,show n-1-8=n-9 by omega] at reverse8
  have emitted8 := folded_emission_no_overflow (columnSum d n) n 8
    (by omega) ad.2.2.2.1 zero
  rw [maps 8 (by omega),nine,low8,show n-1-8=n-9 by omega] at emitted8
  simp only [Nat.add_zero] at emitted8
  have local8 := flat_nine_below_thirteen (columnSum d n 8)
    (carry (columnSum d n) (n-9)) cap bit9 reverse8 emitted8
  have low9 : carry (columnSum d n) 9=0 := by
    change (columnSum d n 8+carry (columnSum d n) 8)/10=0
    rw [local8.1,low8]
  exact ⟨qSeven,local8.1,low7,far7,low8,far8,low9,local8.2⟩

#print axioms actual_first_k_image_nine
end Direct196Overflow.COneAOneG47FirstKImage
