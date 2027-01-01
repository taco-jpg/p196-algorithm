import P196.Actual196NongrowthAdjacency.FiveSevenSevenGrowingPredecessor
import P196.Actual196FourteenSourceNineReturnSlice03

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196FourteenSourceNineReturnSlice (growing_actual_interior_balance)

set_option autoImplicit false
set_option Elab.async false

namespace P196.Actual196NongrowthAdjacency.FiveSevenSevenNineElevenNineGrowingHistory

/-- The entire original growing predecessor record is retained before the
new six-column source, physical cut vectors, and derived widths. -/
def GrowingHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  0<t ∧ 4≤W ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    K+1=W ∧ 3≤K ∧
    nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    columnSum e K 0=14 ∧
    OverflowTail [7,7] (segment (columnSum e K) 1 2) 14 1 1 ∧
    11≤K ∧ 12≤W ∧
    ∃ a b c u v w,
      a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧ w<2 ∧
      wordPrefix (columnSum e K) 6 =
        [14,2+9*a,5+9*b,4+9*c,7+9*u,2+9*v] ∧
      [DecimalDigits.carry (columnSum e K) 0,
       DecimalDigits.carry (columnSum e K) 1,
       DecimalDigits.carry (columnSum e K) 2,
       DecimalDigits.carry (columnSum e K) 3,
       DecimalDigits.carry (columnSum e K) 4,
       DecimalDigits.carry (columnSum e K) 5,
       DecimalDigits.carry (columnSum e K) 6] = [0,1,a,b,c,u,v] ∧
      [DecimalDigits.carry (columnSum e K) K,
       DecimalDigits.carry (columnSum e K) (K-1),
       DecimalDigits.carry (columnSum e K) (K-2),
       DecimalDigits.carry (columnSum e K) (K-3),
       DecimalDigits.carry (columnSum e K) (K-4),
       DecimalDigits.carry (columnSum e K) (K-5),
       DecimalDigits.carry (columnSum e K) (K-6)] = [1,a,b,c,u,v,w]

private theorem six_source_columns
    (q : Nat → Nat) (K : Nat)
    (ad : Admissible K q) (room : 6≤K)
    (mode : DecimalDigits.carry q K=1) (head : q 0=14)
    (y1 : nextColumns q K 1=7) (y2 : nextColumns q K 2=7)
    (y3 : nextColumns q K 3=9) (y4 : nextColumns q K 4=11)
    (y5 : nextColumns q K 5=9) :
    11≤K ∧
    ∃ a b c u v w,
      a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧ w<2 ∧
      wordPrefix q 6=[14,2+9*a,5+9*b,4+9*c,7+9*u,2+9*v] ∧
      [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
       DecimalDigits.carry q 2,DecimalDigits.carry q 3,
       DecimalDigits.carry q 4,DecimalDigits.carry q 5,
       DecimalDigits.carry q 6]=[0,1,a,b,c,u,v] ∧
      [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
       DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
       DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
       DecimalDigits.carry q (K-6)]=[1,a,b,c,u,v,w] := by
  let a := DecimalDigits.carry q (K-1)
  let b := DecimalDigits.carry q (K-2)
  let c := DecimalDigits.carry q (K-3)
  let u := DecimalDigits.carry q (K-4)
  let v := DecimalDigits.carry q (K-5)
  let w := DecimalDigits.carry q (K-6)
  have abit : a<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-1) (Nat.sub_le _ _)
    dsimp [a]
    omega
  have bbit : b<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-2) (Nat.sub_le _ _)
    dsimp [b]
    omega
  have cbit : c<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-3) (Nat.sub_le _ _)
    dsimp [c]
    omega
  have ubit : u<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-4) (Nat.sub_le _ _)
    dsimp [u]
    omega
  have vbit : v<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (Nat.sub_le _ _)
    dsimp [v]
    omega
  have wbit : w<2 := by
    have h := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (Nat.sub_le _ _)
    dsimp [w]
    omega
  have low0 : DecimalDigits.carry q 0=0 := rfl
  have low1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [head]
  obtain ⟨q1,low2⟩ := growing_actual_interior_balance q K 1 5 2 1
    ad (by decide) (by omega) mode (by decide) (by decide) (by decide)
    head low1
    (by have index : K-1+1=K := by omega
        simpa only [index] using mode) y1
  change q 1=2+9*a at q1
  change DecimalDigits.carry q 2=a at low2
  obtain ⟨q2,low3⟩ := growing_actual_interior_balance q K 2 2 5 a
    ad (by decide) (by omega) mode (by decide) (by decide) abit
    q1 low2 (by dsimp [a]; congr 1 <;> omega) y2
  change q 2=5+9*b at q2
  change DecimalDigits.carry q 3=b at low3
  obtain ⟨q3,low4⟩ := growing_actual_interior_balance q K 3 5 4 b
    ad (by decide) (by omega) mode (by decide) (by decide) bbit
    q2 low3 (by dsimp [b]; congr 1 <;> omega) y3
  change q 3=4+9*c at q3
  change DecimalDigits.carry q 4=c at low4
  obtain ⟨q4,low5⟩ := growing_actual_interior_balance q K 4 4 7 c
    ad (by decide) (by omega) mode (by decide) (by decide) cbit
    q3 low4 (by dsimp [c]; congr 1 <;> omega) y4
  change q 4=7+9*u at q4
  change DecimalDigits.carry q 5=u at low5
  obtain ⟨q5,low6⟩ := growing_actual_interior_balance q K 5 7 2 u
    ad (by decide) (by omega) mode (by decide) (by decide) ubit
    q4 low5 (by dsimp [u]; congr 1 <;> omega) y5
  change q 5=2+9*v at q5
  change DecimalDigits.carry q 6=v at low6
  have wide : 11≤K := by
    apply Nat.le_of_not_lt
    intro small
    have choices : K=6 ∨ K=7 ∨ K=8 ∨ K=9 ∨ K=10 := by omega
    rcases choices with six | seven | eight | nine | ten
    · have reflected := ad.2.2.2.1 0 (by omega)
      rw [show K-1-0=5 by omega,head,q5] at reflected
      omega
    · have reflected := ad.2.2.2.1 2 (by omega)
      rw [show K-1-2=4 by omega,q2,q4] at reflected
      omega
    · have reflected := ad.2.2.2.1 2 (by omega)
      rw [show K-1-2=5 by omega,q2,q5] at reflected
      omega
    · have reflected := ad.2.2.2.1 3 (by omega)
      rw [show K-1-3=5 by omega,q3,q5] at reflected
      omega
    · have reflected := ad.2.2.2.1 4 (by omega)
      rw [show K-1-4=5 by omega,q4,q5] at reflected
      omega
  have source : wordPrefix q 6=[14,2+9*a,5+9*b,4+9*c,7+9*u,2+9*v] := by
    change [q 0,q 1,q 2,q 3,q 4,q 5]=_
    simp only [head,q1,q2,q3,q4,q5]
  have lower :
      [DecimalDigits.carry q 0,DecimalDigits.carry q 1,
       DecimalDigits.carry q 2,DecimalDigits.carry q 3,
       DecimalDigits.carry q 4,DecimalDigits.carry q 5,
       DecimalDigits.carry q 6]=[0,1,a,b,c,u,v] := by
    simp only [low0,low1,low2,low3,low4,low5,low6]
  have upper :
      [DecimalDigits.carry q K,DecimalDigits.carry q (K-1),
       DecimalDigits.carry q (K-2),DecimalDigits.carry q (K-3),
       DecimalDigits.carry q (K-4),DecimalDigits.carry q (K-5),
       DecimalDigits.carry q (K-6)]=[1,a,b,c,u,v,w] := by
    change [DecimalDigits.carry q K,a,b,c,u,v,w]=[1,a,b,c,u,v,w]
    rw [mode]
  exact ⟨wide,a,b,c,u,v,w,abit,bbit,cbit,ubit,vbit,wbit,source,lower,upper⟩

theorem actual_five_seven_seven_nine_eleven_nine_growing_history
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,7,9,11,9]) :
    GrowingHistory t W d := by
  have short := congrArg (fun xs : List Nat => xs.take 3) word
  change wordPrefix (columnSum d W) 3=[5,7,7] at short
  obtain ⟨positive,currentRoom,e,K,ce,oneMore,sourceRoom,width,columns,mode,head,tail⟩ :=
    P196.Actual196NongrowthAdjacency.FiveSevenSevenGrowingPredecessor.actual_five_seven_seven_growing_predecessor
      t W d room can short
  have first : columnSum d W 0=5 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) word
  have fourth : columnSum d W 3=9 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) word
  have fifth : columnSum d W 4=11 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) word
  have sixth : columnSum d W 5=9 :=
    congrArg (fun xs : List Nat => xs.getD 5 0) word
  have currentWide : 7≤W := by
    apply Nat.le_of_not_lt
    intro small
    have choices : W=4 ∨ W=5 ∨ W=6 := by omega
    have reflected := DecimalDigits.columnSum_symmetric d W 0 (by omega)
    rcases choices with four | five | six
    · rw [show W-1-0=3 by omega,first,fourth] at reflected
      omega
    · rw [show W-1-0=4 by omega,first,fifth] at reflected
      omega
    · rw [show W-1-0=5 by omega,first,sixth] at reflected
      omega
  let q := columnSum e K
  have ad : Admissible K q := canonical_admissible _ _ _ ce
  have roomSix : 6≤K := by omega
  have second : columnSum d W 1=7 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) word
  have third : columnSum d W 2=7 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) word
  obtain ⟨wide,a,b,c,u,v,w,abit,bbit,cbit,ubit,vbit,wbit,source,lower,upper⟩ :=
    six_source_columns q K ad roomSix mode head
      ((columns 1 (by omega)).trans second)
      ((columns 2 (by omega)).trans third)
      ((columns 3 (by omega)).trans fourth)
      ((columns 4 (by omega)).trans fifth)
      ((columns 5 (by omega)).trans sixth)
  exact ⟨positive,currentRoom,e,K,ce,oneMore,sourceRoom,width,columns,mode,head,tail,
    wide,(by omega),a,b,c,u,v,w,abit,bbit,cbit,ubit,vbit,wbit,source,lower,upper⟩

theorem growing_history_forget
    (t W : Nat) (d : Nat → Nat) (history : GrowingHistory t W d) :
    0<t ∧ 4≤W ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1=W ∧ 3≤K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      columnSum e K 0=14 ∧
      OverflowTail [7,7] (segment (columnSum e K) 1 2) 14 1 1 := by
  rcases history with
    ⟨positive,currentRoom,e,K,ce,oneMore,sourceRoom,width,columns,mode,head,tail,_extra⟩
  exact ⟨positive,currentRoom,e,K,ce,oneMore,sourceRoom,width,columns,mode,head,tail⟩

#print axioms actual_five_seven_seven_nine_eleven_nine_growing_history
#print axioms growing_history_forget

end P196.Actual196NongrowthAdjacency.FiveSevenSevenNineElevenNineGrowingHistory
