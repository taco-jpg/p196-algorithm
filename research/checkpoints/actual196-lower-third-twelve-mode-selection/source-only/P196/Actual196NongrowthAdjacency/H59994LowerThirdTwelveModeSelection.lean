import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion

/-! SOURCE_ONLY_UNCOMPILED.
The actual [9,16,12,7,2,18] branch cannot have a growing predecessor.
All twelve growing rows of the already accepted Native52 cache emit a
sixth coefficient at most ten. The SAME selected predecessor is therefore
[4,18,5,13,10,18], with its actual NG map, clock and carry ports retained.
The supplied physical refiner keeps the entire accepted Native75 history. -/
namespace P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.H59994LowerThirdPhysicalBoundary
open P196.Actual196NongrowthAdjacency.H59994LowerThirdElevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "twelveModePrivate[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns
  let declaration := `P196.Actual196NongrowthAdjacency.H59994LowerThirdOppositeColumns ++ n.getId
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier declaration)).raw⟩

def incomingRows : List (List Nat) :=
  [[4,18,5,13,10],[18,7,5,2,0],[18,7,5,11,0],[18,7,5,11,9],
   [18,7,14,2,0],[18,7,14,11,0],[18,7,14,11,9],
   [18,16,5,2,0],[18,16,5,11,0],[18,16,5,11,9],
   [18,16,14,2,0],[18,16,14,11,0],[18,16,14,11,9]]

private theorem cached_incoming :
    prefixPredecessors [9,16,12,7,2]=incomingRows := by
  exact twelveModePrivate[saved_predecessors]
    [9,16,12,7,2] incomingRows (by decide)

private theorem incoming_split (w : List Nat) (member : w∈incomingRows) :
    w=[4,18,5,13,10] ∨
      w.headD 0=18 ∧ (w.getD 3 0=2 ∨ w.getD 3 0=11) ∧
      (w.getD 4 0=0 ∨ w.getD 4 0=9) := by
  simp only [incomingRows,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  all_goals subst w
  all_goals decide

private theorem nine_fifth_cut (v l n : Nat)
    (fourth : v=2 ∨ v=11) (low : l≤1) (high : n≤1)
    (image : (9+(v+l)/10)%10+(v+(9+n)/10)%10=2) : n=1 := by
  rcases fourth with rfl | rfl <;> omega

private theorem growing_sixth_bound (q : Nat → Nat) (K : Nat)
    (room : 6≤K) (ad : Admissible K q)
    (one : DecimalDigits.carry q K=1)
    (fourth : q 3=2 ∨ q 3=11) (fifth : q 4=0 ∨ q 4=9)
    (image4 : nextColumns q K 4=2) :
    nextColumns q K 5≤10 := by
  have low3 := DecimalDigits.carry_bounded q K ad.2.2.1 3 (by omega)
  have high5 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have delay4 := folded_delay_update q K 3 (by omega) ad.2.2.2.1
  have delay5 := folded_delay_update q K 4 (by omega) ad.2.2.2.1
  have emit4 := folded_emission_overflow q K 4 (by omega) one
  have emit5 := folded_emission_overflow q K 5 (by omega) one
  have index3 : K-1-3=K-4 := by omega
  have index4 : K-1-4=K-5 := by omega
  rw [index3] at delay4
  rw [index4] at delay5
  rw [delay4,image4] at emit4
  rw [delay5] at emit5
  have residue := Nat.mod_lt (q 5+DecimalDigits.carry q 5) (by decide : 0<10)
  rcases fifth with zero | nine
  · rw [zero] at emit5
    omega
  · have reverse := (folded_carry_transition q K 4 (by omega) ad.2.2.2.1).2
    rw [index4,nine] at reverse
    have low4 : DecimalDigits.carry q 4=(q 3+DecimalDigits.carry q 3)/10 := rfl
    rw [nine,low4,reverse] at emit4
    have cut := nine_fifth_cut (q 3) (DecimalDigits.carry q 3)
      (DecimalDigits.carry q (K-5)) fourth low3 high5 emit4.symm
    rw [nine,cut] at emit5
    omega

private theorem eighteen_sixth_scalar (v n : Nat)
    (bounded : v≤18) (bit : n≤1)
    (reverse : (v+n)/10=1)
    (image : (v+1)%10+(v+n)%10=18) : v=18 ∧ n=1 := by
  omega

def TwelveFlatSourceHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d W ∧
  wordPrefix (columnSum d W) 6=[9,16,12,7,2,18] ∧ 7≤W ∧
  ∃ e K, PreviousColumnRow t W d e K 0 ∧ K=W ∧
    wordPrefix (columnSum e K) 6=[4,18,5,13,10,18] ∧
    DecimalDigits.carry (columnSum e K) 5=1 ∧
    DecimalDigits.carry (columnSum e K) (K-5)=1 ∧
    DecimalDigits.carry (columnSum e K) (K-6)=1

theorem actual_twelve_two_eighteen_history
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[9,16,12,7,2,18]) :
    TwelveFlatSourceHistory t W d := by
  have target0 := congrArg (fun xs : List Nat => xs.getD 0 0) word
  have target4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have target5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change columnSum d W 0=9 at target0
  change columnSum d W 4=2 at target4
  change columnSum d W 5=18 at target5
  have wide : 7≤W := by
    by_contra small
    have exactWidth : W=6 := by omega
    have ad := canonical_admissible _ _ _ can
    have symmetry := ad.2.2.2.1 0 (by omega)
    rw [exactWidth] at symmetry target0 target5
    change columnSum d 6 0=columnSum d 6 5 at symmetry
    omega
  obtain ⟨e,K,old,upper,_sourceRoom,member⟩ :=
    twelveModePrivate[previous_five] t W d room can
  have roomK : 6≤K := by omega
  have firstFive := congrArg (fun xs : List Nat => xs.take 5) word
  change wordPrefix (columnSum d W) 5=[9,16,12,7,2] at firstFive
  rw [firstFive,cached_incoming] at member
  let q := columnSum e K
  change wordPrefix q 5∈incomingRows at member
  have ad : Admissible K q := canonical_admissible _ _ _ old.1
  rcases incoming_split (wordPrefix q 5) member with flat | ⟨head,fourth,fifth⟩
  · have q0 := congrArg (fun xs : List Nat => xs.getD 0 0) flat
    have q1 := congrArg (fun xs : List Nat => xs.getD 1 0) flat
    have q2 := congrArg (fun xs : List Nat => xs.getD 2 0) flat
    have q3 := congrArg (fun xs : List Nat => xs.getD 3 0) flat
    have q4 := congrArg (fun xs : List Nat => xs.getD 4 0) flat
    change q 0=4 at q0
    change q 1=18 at q1
    change q 2=5 at q2
    change q 3=13 at q3
    change q 4=10 at q4
    have zero := NormalizationBridge.outer_small_no_overflow q K ad (by omega)
    have width := old.2.1
    change (if DecimalDigits.carry q K=0 then K else K+1)=W at width
    rw [if_pos zero] at width
    have step : PreviousColumnRow t W d e K 0 :=
      ⟨old.1,old.2.1,old.2.2.1,zero⟩
    have low4 : DecimalDigits.carry q 4=1 := by
      change (q 3+(q 2+(q 1+(q 0+0)/10)/10)/10)/10=1
      rw [q0,q1,q2,q3]
    have low5 : DecimalDigits.carry q 5=1 := by
      change (q 4+DecimalDigits.carry q 4)/10=1
      rw [q4,low4]
    have image4 : nextColumns q K 4=2 :=
      (old.2.2.1 4 (by omega)).trans target4
    have image5 : nextColumns q K 5=18 :=
      (old.2.2.1 5 (by omega)).trans target5
    have index4 : K-1-4=K-5 := by omega
    have index5 : K-1-5=K-6 := by omega
    have emit4 := folded_emission_no_overflow q K 4 (by omega) ad.2.2.2.1 zero
    rw [image4,index4,q4,low4] at emit4
    have bound5 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
    have high5 : DecimalDigits.carry q (K-5)=1 := by omega
    have reverse := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
    rw [index5,high5] at reverse
    have emit5 := folded_emission_no_overflow q K 5 (by omega) ad.2.2.2.1 zero
    rw [image5,index5,low5] at emit5
    have bound6 := DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
    obtain ⟨q5,high6⟩ := eighteen_sixth_scalar (q 5)
      (DecimalDigits.carry q (K-6)) (ad.2.2.1 5 (by omega))
      bound6 reverse.symm emit5.symm
    have selected : wordPrefix q 6=[4,18,5,13,10,18] := by
      change [q 0,q 1,q 2,q 3,q 4,q 5]=[4,18,5,13,10,18]
      rw [q0,q1,q2,q3,q4,q5]
    exact ⟨can,word,wide,e,K,step,width,selected,low5,high5,high6⟩
  · change q 0=18 at head
    change q 3=2 ∨ q 3=11 at fourth
    change q 4=0 ∨ q 4=9 at fifth
    have one := OverflowNormalizationNine.outer_large_overflow q K ad (by omega)
    have image4 : nextColumns q K 4=2 :=
      (old.2.2.1 4 (by omega)).trans target4
    have image5 : nextColumns q K 5=18 :=
      (old.2.2.1 5 (by omega)).trans target5
    have bound := growing_sixth_bound q K roomK ad one fourth fifth image4
    omega

#print axioms actual_twelve_two_eighteen_history

private theorem twelve_profile_word (i : Fin 12)
    (third : (physicalProfile i).source.getD 2 0=12)
    (fifth : (physicalProfile i).source.getD 4 0=2)
    (sixth : (physicalProfile i).source.getD 5 0=18) :
    (physicalProfile i).source=[9,16,12,7,2,18] := by
  have checked : ∀ j : Fin 12,
      (physicalProfile j).source.getD 2 0=12 →
      (physicalProfile j).source.getD 4 0=2 →
      (physicalProfile j).source.getD 5 0=18 →
      (physicalProfile j).source=[9,16,12,7,2,18] := by decide
  exact checked i third fifth sixth

def TwelveModeHistory
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat) : Prop :=
  NoElevenPhysicalHistory t W d e K mode Y ∧
  (columnSum e K 2=12 → columnSum e K 4=2 → columnSum e K 5=18 →
    TwelveFlatSourceHistory (t-1) K e)

theorem twelve_mode_forget
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : TwelveModeHistory t W d e K mode Y) :
    NoElevenPhysicalHistory t W d e K mode Y := by
  exact history.1

#print axioms twelve_mode_forget

theorem refine_supplied_twelve_mode
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : NoElevenPhysicalHistory t W d e K mode Y) :
    TwelveModeHistory t W d e K mode Y := by
  refine ⟨history,?_⟩
  intro third fifth sixth
  obtain ⟨old,wide,_targetWide,_opposite⟩ := history.1.1
  obtain ⟨i,_y,word,_low,_high,_nine,_three⟩ := history.1.2
  have eq2 := congrArg (fun xs : List Nat => xs.getD 2 0) word
  have eq4 := congrArg (fun xs : List Nat => xs.getD 4 0) word
  have eq5 := congrArg (fun xs : List Nat => xs.getD 5 0) word
  change columnSum e K 2=(physicalProfile i).source.getD 2 0 at eq2
  change columnSum e K 4=(physicalProfile i).source.getD 4 0 at eq4
  change columnSum e K 5=(physicalProfile i).source.getD 5 0 at eq5
  have selected := twelve_profile_word i (by omega) (by omega) (by omega)
  exact actual_twelve_two_eighteen_history (t-1) K e (by omega)
    old.1.1 (word.trans selected)

#print axioms refine_supplied_twelve_mode

theorem supplied_lower_third_twelve_mode_history
    (t W : Nat) (d e : Nat → Nat) (K mode Y : Nat)
    (history : PreviousColumnRow t W d e K mode)
    (sourceRoom : 6≤K) (targetRoom : 6≤W)
    (lo : 2≤Y) (hi : Y≤4)
    (word : wordPrefix (columnSum d W) 6=[10,6,10,10,9,Y+9]) :
    TwelveModeHistory t W d e K mode Y := by
  exact refine_supplied_twelve_mode t W d e K mode Y
    (supplied_lower_third_no_eleven_history t W d e K mode Y
      history sourceRoom targetRoom lo hi word)

#print axioms supplied_lower_third_twelve_mode_history
end P196.Actual196NongrowthAdjacency.H59994LowerThirdTwelveModeSelection
