import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196TwoFourteenOuterDescent

/-! SOURCE_ONLY_UNCOMPILED.
Two new original fifth-prefix equations, with no further inverse queries.
The actual continuation retains the supplied canonical predecessor, every
pointwise column equality, its physical mode, its own width and clock.
Both source-second bits remain. The inner fifth cut is the original carry,
not a separately selected witness. -/
namespace P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def LowFive (q : Nat → Nat) : List Nat :=
  [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
   DecimalDigits.carry q 2,DecimalDigits.carry q 3,
   DecimalDigits.carry q 4,DecimalDigits.carry q 5]

def HighFive (q : Nat → Nat) (K : Nat) : List Nat :=
  [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
   DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
   DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5)]

def IncomingHistory
    (t W : Nat) (d e : Nat → Nat) (K mode z : Nat) : Prop :=
  PreviousColumnRow t W d e K mode ∧
  wordPrefix (columnSum d W) 5=[1,4,11,7,17+z] ∧
  mode=1 ∧ K+1=W ∧ 9≤K ∧ 10≤W ∧ 2≤t ∧
  ∃ p n, p<2 ∧ n<2 ∧
    wordPrefix (columnSum e K) 5=[10,3+9*p,17,9,7+z] ∧
    LowFive (columnSum e K)=[0,1,p,1,1,0] ∧
    HighFive (columnSum e K) K=[1,p,1,0,0,n] ∧
    (K=9 → z=1 ∧ n=1) ∧ (K=10 → n=0)

def ActualHistory (t W : Nat) (d : Nat → Nat) (z : Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 5=[1,4,11,7,17+z] ∧
  0<t ∧ ∃ e K, IncomingHistory t W d e K 1 z

theorem one_four_eleven_seven_predecessors
    (z : Nat) (hz : z<2) :
    prefixPredecessors [1,4,11,7,17+z]=
      [[10,3,17,9,7+z],[10,12,17,9,7+z]] := by
  have casesZ : z=0 ∨ z=1 := by omega
  rcases casesZ with rfl | rfl <;> decide

#print axioms one_four_eleven_seven_predecessors

private theorem high_last_scalar
    (z n : Nat) (hz : z<2) (hn : n<2) :
    (7+z+n)/10=0 := by omega

private theorem second_carry_scalar
    (p : Nat) (hp : p<2) :
    (3+9*p+1)/10=p := by
  have choices : p=0 ∨ p=1 := by omega
  rcases choices with rfl | rfl <;> decide

private theorem seven_bit_even
    (z : Nat) (hz : z<2) (even : (7+z)%2=0) : z=1 := by omega

private theorem source_width
    (q : Nat → Nat) (K p z : Nat) (room : 5≤K)
    (ad : Admissible K q) (_hp : p<2) (hz : z<2)
    (word : wordPrefix q 5=[10,3+9*p,17,9,7+z]) : 9≤K := by
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change q 0=10 at q0
  have q1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  change q 1=3+9*p at q1
  have q2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  change q 2=17 at q2
  have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change q 3=9 at q3
  have q4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change q 4=7+z at q4
  have not5 : K≠5 := by
    intro eqK
    have reflected := ad.2.2.2.1 0 (by omega)
    have equal : q 0=q 4 := by simpa only [eqK] using reflected
    omega
  have not6 : K≠6 := by
    intro eqK
    have reflected := ad.2.2.2.1 1 (by omega)
    have equal : q 1=q 4 := by simpa only [eqK] using reflected
    omega
  have not7 : K≠7 := by
    intro eqK
    have reflected := ad.2.2.2.1 2 (by omega)
    have equal : q 2=q 4 := by simpa only [eqK] using reflected
    omega
  have not8 : K≠8 := by
    intro eqK
    have reflected := ad.2.2.2.1 3 (by omega)
    have equal : q 3=q 4 := by simpa only [eqK] using reflected
    omega
  omega

private theorem physical_ports
    (q : Nat → Nat) (K p z n : Nat)
    (room : 5≤K) (ad : Admissible K q)
    (hp : p<2) (hz : z<2) (hn : n<2)
    (one : DecimalDigits.carry q K=1)
    (cut : DecimalDigits.carry q (K-5)=n)
    (word : wordPrefix q 5=[10,3+9*p,17,9,7+z]) :
    LowFive q=[0,1,p,1,1,0] ∧ HighFive q K=[1,p,1,0,0,n] := by
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change q 0=10 at q0
  have q1 := congrArg (fun xs : List Nat => xs.getD 1 0) word
  change q 1=3+9*p at q1
  have q2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  change q 2=17 at q2
  have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) word
  change q 3=9 at q3
  have q4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change q 4=7+z at q4
  have low : LowFive q=[0,1,p,1,1,0] := by
    have choicesP : p=0 ∨ p=1 := by omega
    have choicesZ : z=0 ∨ z=1 := by omega
    rcases choicesP with rfl | rfl <;> rcases choicesZ with rfl | rfl
    all_goals simp [LowFive,DecimalDigits.carry,q0,q1,q2,q3,q4]
  have r4 := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
  rw [show K-1-4=K-5 by omega,q4,cut] at r4
  have high4 : DecimalDigits.carry q (K-4)=0 :=
    r4.trans (high_last_scalar z n hz hn)
  have r3 := (folded_carry_transition q K 3 (by omega) ad.2.2.2.1).2
  rw [show K-1-3=K-4 by omega,q3,high4] at r3
  change DecimalDigits.carry q (K-3)=0 at r3
  have r2 := (folded_carry_transition q K 2 (by omega) ad.2.2.2.1).2
  rw [show K-1-2=K-3 by omega,q2,r3] at r2
  change DecimalDigits.carry q (K-2)=1 at r2
  have r1 := (folded_carry_transition q K 1 (by omega) ad.2.2.2.1).2
  rw [show K-1-1=K-2 by omega,q1,r2] at r1
  have high1 : DecimalDigits.carry q (K-1)=p :=
    r1.trans (second_carry_scalar p hp)
  refine ⟨low,?_⟩
  unfold HighFive
  rw [one,high1,r2,r3,high4,cut]

private theorem width_boundaries
    (q : Nat → Nat) (K p z n : Nat) (_room : 9≤K)
    (ad : Admissible K q) (hz : z<2)
    (word : wordPrefix q 5=[10,3+9*p,17,9,7+z])
    (low : LowFive q=[0,1,p,1,1,0])
    (cut : DecimalDigits.carry q (K-5)=n) :
    (K=9 → z=1 ∧ n=1) ∧ (K=10 → n=0) := by
  have q4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change q 4=7+z at q4
  have low4 := congrArg (fun xs : List Nat => xs.getD 4 0) low
  change DecimalDigits.carry q 4=1 at low4
  have low5 := congrArg (fun xs : List Nat => xs.getD 5 0) low
  change DecimalDigits.carry q 5=0 at low5
  constructor
  · intro eqK
    have center := ad.2.2.2.2 4 (by omega) (by omega)
    rw [q4] at center
    have zOne := seven_bit_even z hz center
    have cut9 := cut
    rw [show K-5=4 by omega] at cut9
    exact ⟨zOne,cut9.symm.trans low4⟩
  · intro eqK
    have cut10 := cut
    rw [show K-5=5 by omega] at cut10
    exact cut10.symm.trans low5

theorem incoming_history_forget
    (t W : Nat) (d e : Nat → Nat) (K mode z : Nat)
    (history : IncomingHistory t W d e K mode z) :
    PreviousColumnRow t W d e K mode ∧
      wordPrefix (columnSum d W) 5=[1,4,11,7,17+z] := by
  exact ⟨history.1,history.2.1⟩

#print axioms incoming_history_forget

theorem supplied_one_four_eleven_seven_history
    (t W : Nat) (d e : Nat → Nat) (K mode z : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 5≤K) (hz : z<2)
    (word : wordPrefix (columnSum d W) 5=[1,4,11,7,17+z]) :
    IncomingHistory t W d e K mode z := by
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ history.1
  have targetRoom : 5≤W := by
    have width := history.2.1
    unfold nextWidth at width
    split at width <;> omega
  have member := actual_mem_prefixPredecessors q K 5 ad (by decide) sourceRoom
  have image : wordPrefix (nextColumns q K) 5=wordPrefix (columnSum d W) 5 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4]=
      [columnSum d W 0,columnSum d W 1,columnSum d W 2,
       columnSum d W 3,columnSum d W 4]
    rw [history.2.2.1 0 (by omega),history.2.2.1 1 (by omega),
      history.2.2.1 2 (by omega),history.2.2.1 3 (by omega),
      history.2.2.1 4 (by omega)]
  rw [image,word,one_four_eleven_seven_predecessors z hz] at member
  have selected : ∃ p, p<2 ∧ wordPrefix q 5=[10,3+9*p,17,9,7+z] := by
    rcases List.mem_cons.mp member with first | tail
    · refine ⟨0,by decide,?_⟩
      simpa only [Nat.mul_zero,Nat.add_zero] using first
    · have second := List.mem_singleton.mp tail
      refine ⟨1,by decide,?_⟩
      simpa only [Nat.mul_one] using second
  obtain ⟨p,hp,sourceWord⟩ := selected
  have wide : 9≤K := source_width q K p z sourceRoom ad hp hz sourceWord
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) sourceWord
  change q 0=10 at q0
  have one : DecimalDigits.carry q K=1 :=
    OverflowNormalizationNine.outer_large_overflow q K ad (by omega)
  have modeOne : mode=1 := history.2.2.2.symm.trans one
  have width := history.2.1
  change (if DecimalDigits.carry q K=0 then K else K+1)=W at width
  rw [one] at width
  change K+1=W at width
  let n := DecimalDigits.carry q (K-5)
  have bound := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have hn : n<2 := by dsimp [n]; omega
  have ports := physical_ports q K p z n sourceRoom ad hp hz hn one rfl sourceWord
  have boundary := width_boundaries q K p z n wide ad hz sourceWord ports.1 rfl
  have earlierPositive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    (t-1) K e (by omega) history.1
  have age : 2≤t := by omega
  exact ⟨history,word,modeOne,width,wide,by omega,age,
    p,n,hp,hn,sourceWord,ports.1,ports.2,boundary.1,boundary.2⟩

#print axioms supplied_one_four_eleven_seven_history

theorem actual_one_four_eleven_seven_history
    (t W : Nat) (d : Nat → Nat) (z : Nat)
    (room : 5≤W) (hz : z<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 5=[1,4,11,7,17+z]) :
    ActualHistory t W d z := by
  have ad := canonical_admissible _ _ _ can
  have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  change columnSum d W 0=1 at q0
  have q4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  change columnSum d W 4=17+z at q4
  have notFive : W≠5 := by
    intro eqW
    have reflected := ad.2.2.2.1 0 (by omega)
    have equal : columnSum d W 0=columnSum d W 4 := by
      simpa only [eqW] using reflected
    omega
  have targetRoom : 6≤W := by omega
  have positive := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t W d (by omega) can
  obtain ⟨e,K,canE,width,columns⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t W d positive can
  have upper : nextWidth (columnSum e K) K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 5≤K := by omega
  have history : PreviousColumnRow t W d e K
      (DecimalDigits.carry (columnSum e K) K) :=
    ⟨canE,width,columns,rfl⟩
  have retained := supplied_one_four_eleven_seven_history t W d e K
    (DecimalDigits.carry (columnSum e K) K) z history sourceRoom hz word
  have one : DecimalDigits.carry (columnSum e K) K=1 := retained.2.2.1
  refine ⟨can,word,positive,e,K,?_⟩
  simpa only [one] using retained

#print axioms actual_one_four_eleven_seven_history
end P196.Actual196NongrowthAdjacency.OneFourElevenSevenFifthHistory
