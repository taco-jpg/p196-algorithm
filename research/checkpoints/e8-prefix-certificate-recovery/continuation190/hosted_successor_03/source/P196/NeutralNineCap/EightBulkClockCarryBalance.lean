import P196.NeutralNineCap.EightBulkFourStepCarryFlux

/-! Exact original carry accounting over a complete E8 return.
The four-step operator is iterated on a genuine moving spatial cone.
The actual forty left crops per304 steps are retained at closure.
No sign of the carry cost or compatible cap is assumed.
SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkClockCarryBalance
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLateTerminalBoundary
open NeutralNineCap.EightBulkFourStepCarryFlux
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The actual total left crop, before any reduction of the clock. -/
def cumulativeCrop (t : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => cumulativeCrop t n+(rightFrameAt (t+n)).targetLeft.length

private theorem crop_append (t n m : Nat) :
    cumulativeCrop t (n+m)=cumulativeCrop t n+cumulativeCrop (t+n) m := by
  induction m with
  | zero => simp only [Nat.add_zero,cumulativeCrop,Nat.add_zero]
  | succ m ih =>
    change cumulativeCrop t (n+m)+(rightFrameAt (t+(n+m))).targetLeft.length =
      cumulativeCrop t n+
        (cumulativeCrop (t+n) m+(rightFrameAt ((t+n)+m)).targetLeft.length)
    rw [ih]
    simp only [Nat.add_assoc]

private theorem crop_whole_lap_shift (j t n : Nat) :
    cumulativeCrop (304*j+t) n=cumulativeCrop t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cumulativeCrop,ih]
    have frame : rightFrameAt (304*j+t+n)=rightFrameAt (t+n) :=
      existingEightCutFrameCongr (304*j+t+n) (t+n) (by omega)
    rw [frame]

/-- This evaluates only the fixed original clock's crop schedule. -/
private theorem crop304 : cumulativeCrop 0 304=40 := by
  decide +kernel

private theorem crop_complete_return (k : Nat) :
    cumulativeCrop 0 (304*k)=40*k := by
  induction k with
  | zero => simp only [Nat.mul_zero,cumulativeCrop]
  | succ k ih =>
    have split := crop_append 0 (304*k) 304
    have shifted : cumulativeCrop (304*k) 304=cumulativeCrop 0 304 := by
      simpa only [Nat.add_zero] using crop_whole_lap_shift k 0 304
    calc
      cumulativeCrop 0 (304*(k+1))=
          cumulativeCrop 0 (304*k)+cumulativeCrop (304*k) 304 := by
        simpa only [Nat.mul_add,Nat.mul_one,Nat.zero_add] using split
      _=40*k+40 := by rw [ih,shifted,crop304]
      _=40*(k+1) := by omega

private theorem anchor_telescope (t n : Nat) (s : Nat → Nat)
    (crop : ∀ i, i<n →
      s (i+1)+(rightFrameAt (t+i)).targetLeft.length=s i) :
    s n+cumulativeCrop t n=s 0 := by
  have aux : ∀ m, m≤n → s m+cumulativeCrop t m=s 0 := by
    intro m
    induction m with
    | zero =>
      intro _hm
      simp only [cumulativeCrop,Nat.add_zero]
    | succ m ih =>
      intro hm
      have previous := ih (by omega)
      have edge := crop m (by omega)
      simp only [cumulativeCrop]
      omega
  exact aux n (Nat.le_refl n)

/-- Iteration of the exact four-step linear operator4(1+shift)^2. -/
def blockKernel : Nat → (Nat → Int) → Nat → Int
  | 0,A,d => A d
  | n+1,A,d =>
      4*blockKernel n A d+8*blockKernel n A (d+1)+4*blockKernel n A (d+2)

/-- Original signed carries accumulated through the same linear operator. -/
def accumulatedFlux (k : Nat) (R : Nat → List Nat) (t : Nat)
    (s : Nat → Nat) : Nat → Nat → Int
  | 0,_ => 0
  | n+1,d =>
      4*accumulatedFlux k R t s n d+
      8*accumulatedFlux k R t s n (d+1)+
      4*accumulatedFlux k R t s n (d+2)+
      blockFlux k R (t+4*n) (fun i => s (4*n+i)) d

/-- A complete original cone, with its radius shrinking by two per block.
Every source/target margin is explicit; no translated free trace is used. -/
theorem returning_block_carry_balance
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t : Nat) (even : t%2=0) (s : Nat → Nat)
    (n d : Nat) (hd : 1≤d)
    (margin : ∀ b, b<n → ∀ i, i≤4 →
      d+2*(n-b)+1≤s (4*b+i) ∧
      s (4*b+i)≤(fullRow k R (t+(4*b+i))).length)
    (crop : ∀ i, i<4*n →
      s (i+1)+(rightFrameAt (t+i)).targetLeft.length=s i) :
    (column k R t s (4*n) d:Int)=
      blockKernel n (fun q => (column k R t s 0 q:Int)) d+
      accumulatedFlux k R t s n d := by
  induction n generalizing d with
  | zero =>
    simp only [Nat.mul_zero,blockKernel,accumulatedFlux,Int.add_zero]
  | succ n ih =>
    have priorMargin (q : Nat) (hq : q≤d+2) :
        ∀ b, b<n → ∀ i, i≤4 →
        q+2*(n-b)+1≤s (4*b+i) ∧
        s (4*b+i)≤(fullRow k R (t+(4*b+i))).length := by
      intro b hb i hi
      have actual := margin b (by omega) i hi
      exact ⟨by omega,actual.2⟩
    have priorCrop : ∀ i, i<4*n →
        s (i+1)+(rightFrameAt (t+i)).targetLeft.length=s i := by
      intro i hi
      exact crop i (by omega)
    have old0 := ih d hd (priorMargin d (by omega)) priorCrop
    have old1 := ih (d+1) (by omega) (priorMargin (d+1) (by omega)) priorCrop
    have old2 := ih (d+2) (by omega) (priorMargin (d+2) (Nat.le_refl _)) priorCrop
    have localMargin : ∀ i, i≤4 →
        d+3≤s (4*n+i) ∧
        s (4*n+i)≤(fullRow k R ((t+4*n)+i)).length := by
      intro i hi
      have actual := margin n (by omega) i hi
      refine ⟨by omega,?_⟩
      simpa only [Nat.add_assoc] using actual.2
    have localCrop : ∀ i, i≤3 →
        s (4*n+(i+1))+(rightFrameAt ((t+4*n)+i)).targetLeft.length=
          s (4*n+i) := by
      intro i hi
      have actual := crop (4*n+i) (by omega)
      simpa only [Nat.add_assoc] using actual
    have step := returning_four_step_flux k R hk h (t+4*n) (by omega)
      (fun i => s (4*n+i)) d hd localMargin localCrop
    have index : 4*(n+1)=4*n+4 := by omega
    have actual :
        (column k R t s (4*(n+1)) d:Int)=
          4*(column k R t s (4*n) d:Int)+
          8*(column k R t s (4*n) (d+1):Int)+
          4*(column k R t s (4*n) (d+2):Int)+
          blockFlux k R (t+4*n) (fun i => s (4*n+i)) d := by
      simpa only [column,Nat.add_zero,Nat.add_assoc,index] using step
    simp only [blockKernel,accumulatedFlux]
    omega

private theorem original_closing_row (k : Nat) (R : Nat → List Nat) :
    fullRow k R (304*k)=fullRow k R 0 := by
  have wordSame : word (304*k)=word 0 :=
    existingEightCutWordCongr (304*k) 0 (by omega)
  simp only [fullRow,wordSame,periodicRow,Nat.mod_self,Nat.zero_mod]

/-- The exact closed-return carry equation retains the forty-per-lap
spatial displacement. It is not a zero-flux or nonnegative-flux claim. -/
theorem returning_whole_clock_carry_balance
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (s : Nat → Nat) (d : Nat) (hd : 1≤d)
    (margin : ∀ b, b<76*k → ∀ i, i≤4 →
      d+2*(76*k-b)+1≤s (4*b+i) ∧
      s (4*b+i)≤(fullRow k R (4*b+i)).length)
    (crop : ∀ i, i<304*k →
      s (i+1)+(rightFrameAt i).targetLeft.length=s i) :
    s (304*k)+40*k=s 0 ∧
    accumulatedFlux k R 0 s (76*k) d=
      (cell (fullRow k R 0) (s (304*k)-d):Int)-
      blockKernel (76*k) (fun q => (cell (fullRow k R 0) (s 0-q):Int)) d := by
  have anchor := anchor_telescope 0 (304*k) s (by
    simpa only [Nat.zero_add] using crop)
  rw [crop_complete_return] at anchor
  have endIndex : 4*(76*k)=304*k := by omega
  have total := returning_block_carry_balance k R hk h 0 (by decide) s (76*k) d hd
    (by simpa only [Nat.zero_add] using margin)
    (by simpa only [endIndex,Nat.zero_add] using crop)
  simp only [column,Nat.zero_add,endIndex,original_closing_row] at total
  exact ⟨anchor,by omega⟩

#print axioms returning_block_carry_balance
#print axioms returning_whole_clock_carry_balance
end NeutralNineCap.EightBulkClockCarryBalance
