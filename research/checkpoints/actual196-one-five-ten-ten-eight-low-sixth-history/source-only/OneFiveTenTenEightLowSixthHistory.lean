import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory

/-! SOURCE_ONLY_UNCOMPILED. Residual actual [1,5,10,10,8,3+v].
Complete SAME growing predecessor, zero/nine cases and physical carry ports.
Original accepted balance and actual head-one contracts are reused. -/
namespace P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false

macro "eightCore[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.OneFiveTenTenNineGrowingHistory
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

def FirstFiveEightPorts (q : Nat → Nat) (K a b c u : Nat) : Prop :=
  a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧
    wordPrefix q 5=[10,4+9*a,6+9*b,4+9*c,4+9*u] ∧
    wordPrefix (DecimalDigits.carry q) 6=[0,1,a,b,c,u] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5=[1,a,b,c,u]


private theorem first_five_eight_physical
    (q : Nat → Nat) (K V : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1)
    (word : wordPrefix (nextColumns q K) 6=[1,5,10,10,8,V]) :
    ∃ a b c u, FirstFiveEightPorts q K a b c u := by
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let u := DecimalDigits.carry q (K-4)
  have ha : a<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (by omega)
    omega
  have hb : b<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (by omega)
    omega
  have hc : c<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (by omega)
    omega
  have hu : u<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (by omega)
    omega
  have four := congrArg (fun xs : List Nat => xs.take 4) word
  change wordPrefix (nextColumns q K) 4=[1,5,10,10] at four
  have head := (Actual196FourteenSourceNineReturnSlice.growing_four_frame
    1 5 10 10 (by decide) (by decide) q K ad (by omega) mode four).1
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head] <;> decide
  have image1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  change nextColumns q K 1=5 at image1
  have balance1 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 1 1 4 1 ad (by decide) (by omega) mode
    (by decide) (by decide) (by decide) head low1
    (by rw [show K-1+1=K by omega]; exact mode) image1
  have entry1 : q 1=4+9*a := balance1.1
  have low2 : DecimalDigits.carry q 2=a := balance1.2
  have image2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  change nextColumns q K 2=10 at image2
  have balance2 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 2 4 6 a ad (by decide) (by omega) mode
    (by decide) (by decide) ha entry1 low2
    (by rw [show K-2+1=K-1 by omega]) image2
  have entry2 : q 2=6+9*b := balance2.1
  have low3 : DecimalDigits.carry q 3=b := balance2.2
  have image3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change nextColumns q K 3=10 at image3
  have balance3 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 3 6 4 b ad (by decide) (by omega) mode
    (by decide) (by decide) hb entry2 low3
    (by rw [show K-3+1=K-2 by omega]) image3
  have entry3 : q 3=4+9*c := balance3.1
  have low4 : DecimalDigits.carry q 4=c := balance3.2
  have image4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change nextColumns q K 4=8 at image4
  have balance4 := Actual196FourteenSourceNineReturnSlice.growing_actual_interior_balance
    q K 4 4 4 c ad (by decide) (by omega) mode
    (by decide) (by decide) hc entry3 low4
    (by rw [show K-4+1=K-3 by omega]) image4
  have entry4 : q 4=4+9*u := balance4.1
  have low5 : DecimalDigits.carry q 5=u := balance4.2
  refine ⟨a,b,c,u,ha,hb,hc,hu,?_,?_,?_⟩
  · change [q 0,q 1,q 2,q 3,q 4]=_
    rw [head,entry1,entry2,entry3,entry4]
  · change [0,DecimalDigits.carry q 1,DecimalDigits.carry q 2,
      DecimalDigits.carry q 3,DecimalDigits.carry q 4,DecimalDigits.carry q 5]=_
    rw [low1,low2,low3,low4,low5]
  · change [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
      DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
      DecimalDigits.carry q (K-4)]=_
    rw [mode]


private theorem last_low_cell
    (v u T m n : Nat) (hv : v<2) (hu : u<2) (hT : T<19)
    (hm : m<2) (hn : n<2)
    (reverse : m=SevenColumn.carry T n)
    (emit : 3+v=SevenColumn.lowDigit T u+SevenColumn.lowDigit (4+9*u) m) :
    ∃ z, z<2 ∧ T=9*z ∧ SevenColumn.carry T u=z ∧
      m=v*z ∧ (z=0 → v=1) ∧ (z=1 → u=1 ∧ n=v) := by
  refine ⟨SevenColumn.carry T u,?_,?_,rfl,?_,?_,?_⟩
  all_goals
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at *
    rcases (show v=0 ∨ v=1 by omega) with rfl | rfl <;>
      rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;>
      rcases (show m=0 ∨ m=1 by omega) with rfl | rfl <;>
      rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
    all_goals omega

private theorem zero_nine_source_wide
    (q : Nat → Nat) (K a b c u z : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (word : wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,4+9*u,9*z]) :
    11≤K := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change q 0=10 at h0
  change q 1=4+9*a at h1
  change q 2=6+9*b at h2
  change q 3=4+9*c at h3
  change q 4=4+9*u at h4
  change q 5=9*z at h5
  by_cases wide : 11≤K
  · exact wide
  · have small : K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 := by omega
    rcases small with rfl | rfl | rfl | rfl | rfl
    · have mirror := ad.2.2.2.1 0 (by decide)
      change q 0=q 5 at mirror
      omega
    · have mirror := ad.2.2.2.1 1 (by decide)
      change q 1=q 5 at mirror
      omega
    · have mirror := ad.2.2.2.1 2 (by decide)
      change q 2=q 5 at mirror
      omega
    · have mirror := ad.2.2.2.1 3 (by decide)
      change q 3=q 5 at mirror
      omega
    · have mirror := ad.2.2.2.1 4 (by decide)
      change q 4=q 5 at mirror
      omega

def LowSixthEightPorts (q : Nat → Nat) (K v a b c u z n : Nat) : Prop :=
  FirstFiveEightPorts q K a b c u ∧ z<2 ∧ n<2 ∧
    wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,4+9*u,9*z] ∧
    wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,z] ∧
    wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=[1,a,b,c,u,v*z,n] ∧
    (z=0 → v=1) ∧
    (z=1 → u=1 ∧ n=v) ∧
    (K=11 → v=1 ∧ z=0 ∧ n=u)


theorem supplied_eight_low_sixth_ports
    (q : Nat → Nat) (K v : Nat) (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1) (hv : v<2)
    (word : wordPrefix (nextColumns q K) 6=[1,5,10,10,8,3+v]) :
    ∃ a b c u z n, 11≤K ∧ LowSixthEightPorts q K v a b c u z n := by
  obtain ⟨a,b,c,u,ports⟩ := first_five_eight_physical q K (3+v) ad room mode word
  let m := DecimalDigits.carry q (K-5)
  let n := DecimalDigits.carry q (K-6)
  have hm : m<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    omega
  have hn : n<2 := by
    have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
    omega
  have fifth := congrArg (fun xs : List Nat => xs.getD 4 0) ports.2.2.2.2.1
  have low5 := congrArg (fun xs : List Nat => xs.getD 5 0) ports.2.2.2.2.2.1
  change q 4=4+9*u at fifth
  change DecimalDigits.carry q 5=u at low5
  have reverse := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
  rw [show K-1-5=K-6 by omega] at reverse
  have reverseScalar : m=SevenColumn.carry (q 5) n := reverse
  have delayed := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  rw [show K-1-4=K-5 by omega,fifth] at delayed
  have emit := folded_emission_overflow q K 5 (by omega) mode
  have current := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change nextColumns q K 5=3+v at current
  rw [current,low5,delayed] at emit
  have scalar : 3+v=SevenColumn.lowDigit (q 5) u+
      SevenColumn.lowDigit (4+9*u) m := emit
  have bound : q 5<19 := by
    have h := ad.2.2.1 5 (by omega)
    omega
  obtain ⟨z,hz,entry5,scalarLow,scalarM,zero,one⟩ :=
    last_low_cell v u (q 5) m n hv ports.2.2.2.1 bound hm hn reverseScalar scalar
  have low6 : DecimalDigits.carry q 6=z := by
    change SevenColumn.carry (q 5) (DecimalDigits.carry q 5)=z
    rw [low5]
    exact scalarLow
  have fullWord : wordPrefix q 6=[10,4+9*a,6+9*b,4+9*c,4+9*u,9*z] := by
    change wordPrefix q 5 ++ [q 5]=_
    rw [ports.2.2.2.2.1,entry5] <;> rfl
  have fullLow : wordPrefix (DecimalDigits.carry q) 7=[0,1,a,b,c,u,z] := by
    change wordPrefix (DecimalDigits.carry q) 6 ++ [DecimalDigits.carry q 6]=_
    rw [ports.2.2.2.2.2.1,low6] <;> rfl
  have fullHigh : wordPrefix (fun i => DecimalDigits.carry q (K-i)) 7=
      [1,a,b,c,u,v*z,n] := by
    change wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5 ++ [m,n]=_
    rw [ports.2.2.2.2.2.2,scalarM] <;> rfl
  have wide := zero_nine_source_wide q K a b c u z ad room fullWord
  have corner : K=11 → v=1 ∧ z=0 ∧ n=u := by
    intro size
    have parity := ad.2.2.2.2 5 (by omega) (by omega)
    rw [entry5] at parity
    have hz0 : z=0 := by omega
    have high6 : DecimalDigits.carry q (K-6)=n := rfl
    rw [size] at high6
    change DecimalDigits.carry q 5=n at high6
    exact ⟨zero hz0,hz0,high6.symm.trans low5⟩
  exact ⟨a,b,c,u,z,n,wide,ports,hz,hn,fullWord,fullLow,fullHigh,zero,one,corner⟩

def EightLowSixthGrowingHistory (t W v : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧ 6≤W ∧ v<2 ∧
    wordPrefix (columnSum d W) 6=[1,5,10,10,8,3+v] ∧ 0<t ∧ 12≤W ∧
    ∃ e K a b c u z n, 11≤K ∧ K+1=W ∧
      Canonical (orbit 196 (t-1)) e K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      LowSixthEightPorts (columnSum e K) K v a b c u z n

theorem actual_one_five_ten_ten_eight_low_sixth_growing_history
    (t W v : Nat) (d : Nat → Nat) (room : 6≤W) (hv : v<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[1,5,10,10,8,3+v]) :
    EightLowSixthGrowingHistory t W v d := by
  have currentRoom : 7≤W := by
    apply Nat.le_of_not_lt
    intro h
    have size : W=6 := by omega
    have ad := canonical_admissible _ _ _ can
    have mirror := ad.2.2.2.1 0 (by omega)
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
    have h5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
    change columnSum d W 0=1 at h0
    change columnSum d W 5=3+v at h5
    rw [size] at mirror h0 h5
    change columnSum d 6 0=columnSum d 6 5 at mirror
    omega
  have positive := Actual196FourteenSourceNineReturnSlice.actual_width_four_positive
    t W d (by omega) can
  have first := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at first
  obtain ⟨e,K,ce,width,columns,mode⟩ :=
    actual_head_one_growing_predecessor t W d positive (by omega) can first
  have sameWidth : K+1=W := by simpa [nextWidth,mode] using width
  have image := (eightCore[image_six] (columnSum e K) K W d room columns).trans word
  obtain ⟨a,b,c,u,z,n,wide,ports⟩ :=
    supplied_eight_low_sixth_ports (columnSum e K) K v
      (canonical_admissible _ _ _ ce) (by omega) mode hv image
  exact ⟨can,room,hv,word,positive,by omega,
    e,K,a,b,c,u,z,n,wide,sameWidth,ce,width,columns,mode,ports⟩

#print axioms supplied_eight_low_sixth_ports
#print axioms actual_one_five_ten_ten_eight_low_sixth_growing_history
end P196.Actual196NongrowthAdjacency.OneFiveTenTenEightLowSixthHistory
