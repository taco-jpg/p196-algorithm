import P196.V3LateRefill.UnopposedChannel
import P196.AbsorbingBand.Absorb

/-! Complete finite V3 interfaces around a nonnine constant band.
The bulk normalization is the existing AbsorbingBand theorem. These wrappers
retain the full original mwNextJ equation and every actual boundary carry.
No physical LEFT-port equality, accepted edge or lasting band stock is assumed. -/
namespace V3LateRefill.AbsorbingChannel
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def bandWord (A : List Nat) (q s : Nat) (R : List Nat) : List Nat :=
  A++(List.replicate q s++R)

def reset (s : Nat) : Nat := AbsorbingBand.kc 10 s
def digit (s : Nat) : Nat := AbsorbingBand.ya 10 s
def lowFirst (t s : Nat) (A : List Nat) : Nat := (s+lowCarry t A)%10
def highFirst (t s : Nat) (R : List Nat) : Nat := (s+highCarry t R)%10

private theorem low_bit (t : Nat) (A : List Nat) (hA : ∀ x∈A,x≤18) :
    lowCarry t A≤1 :=
  norm_carry_le_one 10 (by decide) A _ hA (background_hyp t A hA).cU_le

private theorem high_bit (t : Nat) (R : List Nat) (hR : ∀ x∈R,x≤18) :
    highCarry t R≤1 := by
  apply norm_carry_le_one 10 (by decide) R.reverse (rightCarry t)
  · intro x hx
    exact hR x (List.mem_reverse.mp hx)
  · exact rightCarry_le t

theorem band_low (t q s : Nat) (A R : List Nat)
    (hs : s≤18) (hn : s≠9) (hA : ∀ x∈A,x≤18) :
    norm 10 (bandWord A (q+1) s R) (mwcU 10 (B t) (U t))=
      ((norm 10 A (mwcU 10 (B t) (U t))).1++
        (lowFirst t s A::(List.replicate q (digit s)++(norm 10 R (reset s)).1)),
       (norm 10 R (reset s)).2) := by
  have he := low_bit t A hA
  unfold bandWord
  rw [norm_append,norm_append]
  change (norm 10 A (mwcU 10 (B t) (U t))).2≤1 at he
  rw [AbsorbingBand.norm_replicate_absorb (b:=10) (c:=s)
    (by decide) hs hn he q] <;> rfl

theorem band_high (t q s : Nat) (A R : List Nat)
    (hs : s≤18) (hn : s≠9) (hR : ∀ x∈R,x≤18) :
    norm 10 (bandWord A (q+1) s R).reverse (rightCarry t)=
      ((norm 10 R.reverse (rightCarry t)).1++
        (highFirst t s R::(List.replicate q (digit s)++(norm 10 A.reverse (reset s)).1)),
       (norm 10 A.reverse (reset s)).2) := by
  have he := high_bit t R hR
  simp only [bandWord,List.reverse_append,List.reverse_replicate,norm_append]
  change (norm 10 R.reverse (rightCarry t)).2≤1 at he
  rw [AbsorbingBand.norm_replicate_absorb (b:=10) (c:=s)
    (by decide) hs hn he q] <;>
    simp only [List.append_assoc] <;> rfl

theorem band_exits (t q s : Nat) (A R : List Nat)
    (hs : s≤18) (hn : s≠9)
    (hJ : ∀ x∈bandWord A (q+1) s R,x≤18) :
    mweJ 10 (B t) (U t) (bandWord A (q+1) s R)=(norm 10 R (reset s)).2 ∧
    mweJb 10 (B t) (U t) (bandWord A (q+1) s R) (V t) (C t)=
      (norm 10 A.reverse (reset s)).2 := by
  have hA : ∀ x∈A,x≤18 := by
    intro x hx
    exact hJ x (by simp [bandWord,hx])
  have hR : ∀ x∈R,x≤18 := by
    intro x hx
    exact hJ x (by simp [bandWord,hx])
  constructor
  · have h := congrArg (fun p : List Nat×Nat => p.2) (band_low t q s A R hs hn hA)
    exact h
  · unfold mweJb
    rw [right_carry t (bandWord A (q+1) s R) hJ]
    have h := congrArg (fun p : List Nat×Nat => p.2) (band_high t q s A R hs hn hR)
    exact h

def oddLeft (t s : Nat) (A : List Nat) : List Nat :=
  leftOdd t A (reset s)++[lowFirst t s A+digit s]

def oddRight (t s : Nat) (R : List Nat) : List Nat :=
  [digit s+highFirst t s R]++capOdd t R (reset s)

/-- Two boundary coefficients retain the entering-carry defects. -/
theorem odd_middle_reset (t q s : Nat) (A R : List Nat)
    (hs : s≤18) (hn : s≠9) (hA : ∀ x∈A,x≤18) (hR : ∀ x∈R,x≤18) :
    oddMiddle t (bandWord A (q+2) s R)=
      bandWord (oddLeft t s A) q (2*digit s) (oddRight t s R) := by
  unfold oddMiddle
  rw [band_low t (q+1) s A R hs hn hA,band_high t (q+1) s A R hs hn hR]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.append_assoc]
  rw [List.zipWith_append (by simp [norm_length])]
  have hl : lowFirst t s A::(List.replicate (q+1) (digit s)++(norm 10 R (reset s)).1)=
      [lowFirst t s A]++(List.replicate q (digit s)++
        ([digit s]++(norm 10 R (reset s)).1)) := by
    rw [List.replicate_succ']
    simp only [List.append_assoc,List.singleton_append]
  have hh : List.replicate (q+1) (digit s)++
      ([highFirst t s R]++(norm 10 R.reverse (rightCarry t)).1.reverse)=
      [digit s]++(List.replicate q (digit s)++
        ([highFirst t s R]++(norm 10 R.reverse (rightCarry t)).1.reverse)) := by
    simp only [List.replicate_succ,List.singleton_append,List.cons_append,List.nil_append]
  rw [hl,hh,List.zipWith_append (by rfl),List.zipWith_append (by simp)]
  simp only [List.zipWith_replicate,Nat.min_self,List.zipWith_cons_cons,
    List.zipWith_nil_left,List.append_nil]
  have hy : digit s+digit s=2*digit s := by omega
  simp only [hy,bandWord,oddLeft,oddRight,leftOdd,capOdd,List.append_assoc,
    List.singleton_append,List.cons_append,List.zipWith_cons_cons,List.nil_append]

theorem odd_raw_reset (t q s : Nat) (A R : List Nat)
    (ht : t%2=1) (hs : s≤18) (hn : s≠9)
    (hJ : ∀ x∈bandWord A (q+2) s R,x≤18) :
    mwNextJ 10 (B t) (U t) (bandWord A (q+2) s R) (V t) (C t)=
      leftPort t (norm 10 A.reverse (reset s)).2++
        (bandWord (oddLeft t s A) q (2*digit s) (oddRight t s R)++
          rightPort t (norm 10 R (reset s)).2) := by
  have hA : ∀ x∈A,x≤18 := by
    intro x hx
    exact hJ x (by simp [bandWord,hx])
  have hR : ∀ x∈R,x≤18 := by
    intro x hx
    exact hJ x (by simp [bandWord,hx])
  have hx := band_exits t (q+1) s A R hs hn hJ
  have hg := odd_raw t (bandWord A (q+2) s R) ht hJ
  rw [hx.1,hx.2,odd_middle_reset t q s A R hs hn hA hR] at hg
  simpa only [List.append_assoc] using hg

def evenLeft (t s : Nat) (A : List Nat) : List Nat :=
  List.zipWith (·+·)
    ((norm 10 A (mwcU 10 (B t) (U t))).1++[lowFirst t s A])
    ((norm 10 (U t).reverse (norm 10 A.reverse (reset s)).2).1.headD 0::
      (norm 10 A.reverse (reset s)).1.reverse)

def evenRight (t s x : Nat) (R : List Nat) : List Nat :=
  List.zipWith (·+·) (norm 10 (R++[x]) (reset s)).1
    (highFirst t s (R++[x])::
      (norm 10 R.reverse ((x+rightCarry t)/10)).1.reverse)

/-- In an even phase the shifted bulk loses one coefficient. The finite
RIGHT boundary uses the actual high-side entrance digit of this band. -/
theorem even_middle_reset (t q s x : Nat) (A R : List Nat)
    (hs : s≤18) (hn : s≠9)
    (hJ : ∀ y∈bandWord A (q+1) s (R++[x]),y≤18) :
    evenMiddle t (bandWord A (q+1) s R) x=
      bandWord (evenLeft t s A) q (2*digit s) (evenRight t s x R) := by
  have hA : ∀ y∈A,y≤18 := by
    intro y hy
    exact hJ y (by simp [bandWord,hy])
  have hR : ∀ y∈R++[x],y≤18 := by
    intro y hy
    exact hJ y (by simp [bandWord,hy])
  have hd := high_bit t (R++[x]) hR
  have hw : bandWord A (q+1) s R++[x]=bandWord A (q+1) s (R++[x]) := by
    simp only [bandWord,List.append_assoc]
  have hx := band_exits t q s A (R++[x]) hs hn hJ
  have hri : (norm 10 R.reverse ((x+rightCarry t)/10)).2=highCarry t (R++[x]) := by
    simp only [highCarry,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,norm_cons]
  have hr : norm 10 (bandWord A (q+1) s R).reverse ((x+rightCarry t)/10)=
      ((norm 10 R.reverse ((x+rightCarry t)/10)).1++
        (highFirst t s (R++[x])::
          (List.replicate q (digit s)++(norm 10 A.reverse (reset s)).1)),
       (norm 10 A.reverse (reset s)).2) := by
    simp only [bandWord,List.reverse_append,List.reverse_replicate,norm_append,hri]
    rw [AbsorbingBand.norm_replicate_absorb (b:=10) (c:=s)
      (by decide) hs hn hd q] <;>
      simp only [List.append_assoc] <;> rfl
  unfold evenMiddle
  rw [hw,hx.2,band_low t q s A (R++[x]) hs hn hA,hr]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.append_assoc]
  have hl : (norm 10 A (mwcU 10 (B t) (U t))).1++
      (lowFirst t s A::(List.replicate q (digit s)++(norm 10 (R++[x]) (reset s)).1))=
      ((norm 10 A (mwcU 10 (B t) (U t))).1++[lowFirst t s A])++
        (List.replicate q (digit s)++(norm 10 (R++[x]) (reset s)).1) := by
    simp only [List.append_assoc,List.singleton_append]
  have hh :
      (norm 10 (U t).reverse (norm 10 A.reverse (reset s)).2).1.headD 0::
        ((norm 10 A.reverse (reset s)).1.reverse++
          (List.replicate q (digit s)++
            ([highFirst t s (R++[x])]++
              (norm 10 R.reverse ((x+rightCarry t)/10)).1.reverse)))=
      ((norm 10 (U t).reverse (norm 10 A.reverse (reset s)).2).1.headD 0::
        (norm 10 A.reverse (reset s)).1.reverse)++
          (List.replicate q (digit s)++
            (highFirst t s (R++[x])::
              (norm 10 R.reverse ((x+rightCarry t)/10)).1.reverse)) := by
    simp only [List.cons_append,List.singleton_append,List.nil_append]
  rw [hl,hh,List.zipWith_append (by simp [norm_length]),
    List.zipWith_append (by simp)]
  simp only [List.zipWith_replicate,Nat.min_self]
  have hy : digit s+digit s=2*digit s := by omega
  rw [hy] <;> rfl

theorem even_raw_reset (t q s x : Nat) (A R : List Nat)
    (ht : t%2=0) (hs : s≤18) (hn : s≠9)
    (hJ : ∀ y∈bandWord A (q+1) s (R++[x]),y≤18) :
    mwNextJ 10 (B t) (U t) (bandWord A (q+1) s (R++[x])) (V t) (C t)=
      U (t+1)++
        (bandWord (evenLeft t s A) q (2*digit s) (evenRight t s x R)++
          evenRightPort t x (norm 10 R (reset s)).2) := by
  have hw : bandWord A (q+1) s R++[x]=bandWord A (q+1) s (R++[x]) := by
    simp only [bandWord,List.append_assoc]
  have hJ' : ∀ y∈bandWord A (q+1) s R++[x],y≤18 := by simpa only [hw] using hJ
  have hA : ∀ y∈A,y≤18 := by
    intro y hy
    exact hJ y (by simp [bandWord,hy])
  have hg := even_raw t (bandWord A (q+1) s R) x ht hJ'
  rw [hw] at hg
  have hl := even_left_port t
    (mweJb 10 (B t) (U t) (bandWord A (q+1) s (R++[x])) (V t) (C t))
    ht (background_hyp t _ hJ).eJb_le
  have hc := congrArg (fun p : List Nat×Nat => p.2) (band_low t q s A R hs hn hA)
  change (norm 10 (bandWord A (q+1) s R) (mwcU 10 (B t) (U t))).2=
    (norm 10 R (reset s)).2 at hc
  rw [hl,even_middle_reset t q s x A R hs hn hJ,hc] at hg
  simpa only [List.append_assoc] using hg

/-- Specializes the full original odd equation to the extreme18 core. -/
theorem odd_eighteen (t q : Nat) (A R : List Nat)
    (ht : t%2=1) (hJ : ∀ x∈bandWord A (q+2) 18 R,x≤18) :
    mwNextJ 10 (B t) (U t) (bandWord A (q+2) 18 R) (V t) (C t)=
      leftPort t (norm 10 A.reverse 1).2++
        (bandWord (oddLeft t 18 A) q 18 (oddRight t 18 R)++
          rightPort t (norm 10 R 1).2) := by
  simpa only [reset,digit,AbsorbingBand.kc,AbsorbingBand.ya,
    show 10≤18 by decide,if_pos,Nat.reduceAdd,Nat.reduceMod,Nat.reduceMul] using
    odd_raw_reset t q 18 A R ht (by decide) (by decide) hJ

theorem even_eighteen (t q x : Nat) (A R : List Nat)
    (ht : t%2=0) (hJ : ∀ y∈bandWord A (q+1) 18 (R++[x]),y≤18) :
    mwNextJ 10 (B t) (U t) (bandWord A (q+1) 18 (R++[x])) (V t) (C t)=
      U (t+1)++
        (bandWord (evenLeft t 18 A) q 18 (evenRight t 18 x R)++
          evenRightPort t x (norm 10 R 1).2) := by
  simpa only [reset,digit,AbsorbingBand.kc,AbsorbingBand.ya,
    show 10≤18 by decide,if_pos,Nat.reduceAdd,Nat.reduceMod,Nat.reduceMul] using
    even_raw_reset t q 18 x A R ht (by decide) (by decide) hJ

#print axioms band_low
#print axioms band_high
#print axioms band_exits
#print axioms odd_middle_reset
#print axioms odd_raw_reset
#print axioms even_middle_reset
#print axioms even_raw_reset
#print axioms odd_eighteen
#print axioms even_eighteen
end V3LateRefill.AbsorbingChannel
