import Actual196FirstHitElevenReturnSourceSevenCore
import P196.Direct196Nongrowth.ThreeEntryIncomingAdjacent

namespace Direct196Nongrowth.ThreeEntryElevenReturnInterior

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.FirstHitIncomingHeadDispatch
open Direct196Nongrowth.FirstHitIncomingElevenTemporal
open Direct196Nongrowth.FirstHitElevenReturnSourceSeven
open Direct196Nongrowth.ThreeEntryIncomingAdjacent

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- The same two growing cells and intervening flat cells, with both true
centers, the complete terminal guard, and its original earlier-high witness. -/
def ReturnRows (K W L : Nat) (S P R Q B : Nat → Nat) : Prop :=
  Admissible K S ∧ Admissible W P ∧ Admissible W R ∧
  Admissible W Q ∧ Admissible L B ∧ K+1=W ∧ W+1=L ∧
  carry S K=1 ∧ carry P W=0 ∧ carry R W=0 ∧ carry Q W=1 ∧
  carry B L=0 ∧
  (∀ j,j<W → nextColumns S K j=P j) ∧
  (∀ j,j<W → nextColumns P W j=R j) ∧
  (∀ j,j<W → nextColumns R W j=Q j) ∧
  (∀ j,j<L → nextColumns Q W j=B j) ∧
  S 0=11 ∧ S 1=7 ∧ P 0=2 ∧ P 1=9 ∧ R 0=5 ∧ R 1=9 ∧
  Q 0=11 ∧ Q 1=9 ∧ carry P (W-1)=1 ∧ carry R (W-1)=1 ∧
  (∀ j,j<L → DoubleLowGuard (B j)
    (carry B j+carry B (L-1-j))
    (carry (nextColumns B L) j+carry (nextColumns B L) (L-1-j))) ∧
  (∃ j,j<L ∧ 10≤B j) ∧
  (∀ j,0<j → j<W → IncomingPhysicalCell W L Q B j ∧
    IncomingPairRestrictions W Q j)

/-- The cut is selected inside the existing row, not at a fixed distance.
The two inequalities correlate genuine reflected carries of P and R. -/
def ReturnInteriorAt (K W : Nat) (S P R Q : Nat → Nat) (i : Nat) : Prop :=
  2≤i ∧ i<K ∧ 2*i+2<W ∧ i%2=0 ∧
  (∀ j,0<j → j<i → P j=9 ∧ R j=9 ∧ Q j=9) ∧
  (∀ j,0<j → j<i →
    (j%2=1 → S j=7 ∨ S j=16) ∧
    (j%2=0 → S j=2 ∨ S j=11)) ∧
  carry P i=0 ∧ carry P (W-i)=1 ∧
  carry R i=0 ∧ carry R (W-i)=1 ∧ carry Q i=1 ∧
  14≤P i ∧ P i≤17 ∧ 9≤R i ∧ Q i≤11 ∧
  carry P (W-1-i)≤1 ∧ carry R (W-1-i)≤1 ∧
  R i+20=2*P i+carry P (W-1-i) ∧
  Q i+10*(R i/10+1)=2*R i+carry R (W-1-i) ∧
  Q i≠3 ∧ Q i≠8 ∧
  (P i=15 → carry P (W-1-i)+carry R (W-1-i)≤1) ∧
  (P i=17 → 1≤carry P (W-1-i)+carry R (W-1-i) ∧
    S (i-1)=7 ∧ S i=9 ∧ carry S i=0 ∧
    carry S (i+1)=0 ∧ carry S (K-i)=1 ∧ carry S (K-1-i)=1)

private theorem least_failure (f : Nat → Nat) (n : Nat) (bad : f n≠9) :
    ∃ i,i≤n ∧ f i≠9 ∧ ∀ j,j<i → f j=9 := by
  classical
  revert bad
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro bad
    by_cases earlier : ∃ j,j<n ∧ f j≠9
    · obtain ⟨j,small,different⟩ := earlier
      obtain ⟨i,bounded,notNine,first⟩ := ih j small different
      exact ⟨i,by omega,notNine,first⟩
    · refine ⟨n,Nat.le_refl _,bad,?_⟩
      intro j small
      apply Classical.byContradiction
      intro different
      exact earlier ⟨j,small,different⟩

private theorem first_nine_exit (W : Nat) (P : Nat → Nat)
    (admissible : Admissible W P) (head : P 0=2) (second : P 1=9)
    (room : 1<W) :
    ∃ i,2≤i ∧ i<W ∧ P i≠9 ∧ ∀ j,0<j → j<i → P j=9 := by
  have last : P (W-1)=2 := (admissible.2.2.2.1 0 admissible.1).symm.trans head
  have index : W-2+1=W-1 := by omega
  have bad : (fun j => P (j+1)) (W-2)≠9 := by
    dsimp
    rw [index,last]
    decide
  obtain ⟨a,bounded,different,first⟩ := least_failure (fun j => P (j+1)) (W-2) bad
  have positive : 0<a := by
    by_cases zero : a=0
    · subst a
      exact False.elim (different second)
    · omega
  refine ⟨a+1,by omega,by omega,different,?_⟩
  intro j pos small
  have previous : j-1<a := by omega
  have eq := first (j-1) previous
  have join : j-1+1=j := by omega
  simpa only [join] using eq

private theorem nine_prefix_ports (W i : Nat) (q : Nat → Nat)
    (admissible : Admissible W q) (room : i<W)
    (sourcePrefix : ∀ j,0<j → j<i → q j=9) :
    ∀ j,0<j → j≤i →
      carry q j=carry q 1 ∧ carry q (W-j)=carry q (W-1) := by
  have all : ∀ j,j≤i → 0<j →
      carry q j=carry q 1 ∧ carry q (W-j)=carry q (W-1) := by
    intro j
    induction j with
    | zero => intro _ impossible; omega
    | succ j ih =>
      intro bounded positive
      by_cases zero : j=0
      · subst j
        exact ⟨rfl,rfl⟩
      · have jp : 0<j := by omega
        obtain ⟨lo,hi⟩ := ih (by omega) jp
        have nine := sourcePrefix j jp (by omega)
        have inner := carry_bounded q W admissible.2.2.1 (W-1-j) (by omega)
        have lowBit := carry_bounded q W admissible.2.2.1 j (by omega)
        have reflection := (folded_carry_transition q W j (by omega)
          admissible.2.2.2.1).2
        have low : carry q (j+1)=(q j+carry q j)/10 := rfl
        have index : W-(j+1)=W-1-j := by omega
        rw [index]
        constructor <;> omega
  intro j positive bounded
  exact all j bounded positive

private theorem low_prefix_carry (q : Nat → Nat) (i : Nat)
    (low : ∀ j,j<i → q j≤9) : carry q i=0 := by
  revert low
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro low
    have previous := ih (fun j hj => low j (by omega))
    have digit := low i (by omega)
    change (q i+carry q i)/10=0
    rw [previous]
    omega

private theorem growing_row (K W : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (i : Nat) (positive : 0<i) (room : i<K) :
    P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := by
  have emission := folded_emission_overflow S K i room growing
  have delay := folded_delay_update S K (i-1) (by omega) admissible.2.2.2.1
  have previous : i-1+1=i := by omega
  have inner : K-1-(i-1)=K-i := by omega
  rw [previous,inner] at delay
  rw [mapped i (by omega),delay] at emission
  exact emission

private theorem source_toggle (x y a b u v : Nat)
    (xb : x≤18) (yb : y≤18) (ub : u≤1) (vb : v≤1)
    (ordinary : a=(x+u)/10) (reflected : b=(y+v)/10)
    (row : 9=(y+a)%10+(x+b)%10) :
    ((x=7 ∨ x=16) → y=2 ∨ y=11) ∧
    ((x=2 ∨ x=11) → y=7 ∨ y=16) := by
  have _retainedXBound := xb
  have bCases : b=0 ∨ b=1 := by omega
  constructor
  · intro alternatives
    rcases alternatives with h | h
    · rw [h] at ordinary row
      have aZero : a=0 := by omega
      rw [aZero] at row
      rcases bCases with bZero | bOne
      · rw [bZero] at reflected row
        omega
      · rw [bOne] at reflected row
        omega
    · rw [h] at ordinary row
      have aOne : a=1 := by omega
      rw [aOne] at row
      rcases bCases with bZero | bOne
      · rw [bZero] at reflected row
        omega
      · rw [bOne] at reflected row
        omega
  · intro alternatives
    rcases alternatives with h | h
    · rw [h] at ordinary row
      have aZero : a=0 := by omega
      rw [aZero] at row
      rcases bCases with bZero | bOne
      · rw [bZero] at reflected row
        omega
      · rw [bOne] at reflected row
        omega
    · rw [h] at ordinary row
      have aOne : a=1 := by omega
      rw [aOne] at row
      rcases bCases with bZero | bOne
      · rw [bZero] at reflected row
        omega
      · rw [bOne] at reflected row
        omega

private theorem source_nine_prefix (K W i : Nat) (S P : Nat → Nat)
    (admissible : Admissible K S) (width : K+1=W)
    (growing : carry S K=1)
    (mapped : ∀ j,j<W → nextColumns S K j=P j)
    (second : S 1=7) (room : i<K)
    (sourcePrefix : ∀ j,0<j → j<i → P j=9) :
    ∀ j,0<j → j<i →
      (j%2=1 → S j=7 ∨ S j=16) ∧
      (j%2=0 → S j=2 ∨ S j=11) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro positive small
    by_cases first : j=1
    · subst j
      constructor
      · intro _; exact Or.inl second
      · intro impossible; omega
    · have previous := ih (j-1) (by omega) (by omega) (by omega)
      have emitted := growing_row K W S P admissible width growing mapped j positive (by omega)
      rw [sourcePrefix j positive small] at emitted
      have index : j-1+1=j := by omega
      have ordinary : carry S j=(S (j-1)+carry S (j-1))/10 := by
        calc
          carry S j=carry S (j-1+1) := congrArg (carry S) index.symm
          _=(S (j-1)+carry S (j-1))/10 := rfl
      have reflected := (folded_carry_transition S K j (by omega)
        admissible.2.2.2.1).2
      have toggle := source_toggle (S (j-1)) (S j)
        (carry S j) (carry S (K-j)) (carry S (j-1)) (carry S (K-1-j))
        (admissible.2.2.1 (j-1) (by omega)) (admissible.2.2.1 j (by omega))
        (carry_bounded S K admissible.2.2.1 (j-1) (by omega))
        (carry_bounded S K admissible.2.2.1 (K-1-j) (by omega))
        ordinary reflected emitted
      constructor
      · intro odd
        exact toggle.2 (previous.2 (by omega))
      · intro even
        exact toggle.1 (previous.1 (by omega))

private theorem growth_small_prefix (W L i : Nat) (Q B : Nat → Nat)
    (admissible : Admissible W Q) (width : W+1=L)
    (growing : carry Q W=1)
    (mapped : ∀ j,j<L → nextColumns Q W j=B j)
    (head : Q 0=11) (room : i<W) (_two : 2≤i)
    (sourcePrefix : ∀ j,0<j → j<i → Q j=9) :
    ∀ j,j<i → B j≤2 ∨ B j=9 := by
  have low : carry Q 1=1 := by change (Q 0+0)/10=1; rw [head]
  have ports := nine_prefix_ports W i Q admissible room sourcePrefix
  intro j small
  by_cases zero : j=0
  · subst j
    have outer := next_column_overflow_outer Q W admissible.1 growing
    rw [mapped 0 (by omega),low,head] at outer
    exact Or.inl (by omega)
  · have pos : 0<j := by omega
    have row := growing_row W L Q B admissible width growing mapped j pos (by omega)
    have qnine := sourcePrefix j pos small
    have ordinary := (ports j pos (by omega)).1.trans low
    have reflected := carry_bounded Q W admissible.2.2.1 (W-j) (by omega)
    by_cases first : j=1
    · subst j
      have previous : Q (1-1)=11 := head
      left
      omega
    · have previous := sourcePrefix (j-1) (by omega) (by omega)
      omega

private theorem guarded_small_prefix (L i : Nat) (B : Nat → Nat)
    (admissible : Admissible L B) (flat : carry B L=0)
    (room : i<L)
    (guard : ∀ j,j<L → DoubleLowGuard (B j)
      (carry B j+carry B (L-1-j))
      (carry (nextColumns B L) j+carry (nextColumns B L) (L-1-j)))
    (small : ∀ j,j<i → B j≤2 ∨ B j=9) :
    carry B i=0 ∧ carry (nextColumns B L) i=0 := by
  have low : ∀ j,j<i → B j≤9 := by
    intro j hj
    rcases small j hj with bounded | nine <;> omega
  have bzero := low_prefix_carry B i low
  have nextLow : ∀ j,j<i → nextColumns B L j≤9 := by
    intro j hj
    have ordinary := low_prefix_carry B j (fun k hk => low k (by omega))
    have bit := carry_bounded B L admissible.2.2.1 (L-1-j) (by omega)
    have row := folded_emission_no_overflow B L j (by omega)
      admissible.2.2.2.1 flat
    have guarded := guard j (by omega)
    rcases small j hj with bounded | nine
    · omega
    · unfold DoubleLowGuard at guarded
      omega
  exact ⟨bzero,low_prefix_carry (nextColumns B L) i nextLow⟩

private theorem nine_eleven_low_next (W L : Nat) (Q B : Nat → Nat)
    (admissible : Admissible W Q) (width : W+1=L)
    (growing : carry Q W=1)
    (mapped : ∀ j,j<L → nextColumns Q W j=B j)
    (head : Q 0=11)
    (alphabet : ∀ j,j<W → Q j=9 ∨ Q j=11) :
    ∀ j,j<L → B j≤4 := by
  have _retainedAdmissible := admissible
  have carries : ∀ j,0<j → j≤W → carry Q j=1 := by
    intro j
    induction j with
    | zero => intro impossible _; omega
    | succ j ih =>
      intro _ bounded
      by_cases zero : j=0
      · subst j
        change (Q 0+0)/10=1
        rw [head]
      · have previous := ih (by omega) (by omega)
        have alternatives := alphabet j (by omega)
        change (Q j+carry Q j)/10=1
        rw [previous]
        rcases alternatives with h | h <;> omega
  have digits : ∀ j,extended Q W j≤2 := by
    intro j
    by_cases within : j<W
    · rw [extended,if_pos within]
      unfold output
      by_cases zero : j=0
      · subst j
        have initial : carry Q 0=0 := rfl
        rw [head,initial]
        decide
      · have actual := carries j (by omega) (by omega)
        have alternatives := alphabet j within
        rcases alternatives with h | h <;> omega
    · rw [extended,if_neg within,growing]
      decide
  intro j room
  rw [←mapped j room]
  simp only [nextColumns,growing,Nat.one_ne_zero,if_false,columnSum,reflected]
  have a := digits j
  have b := digits (W+1-1-j)
  omega

/-- A variable-position obstruction, with no assertion of count-one impossibility. -/
theorem return_rows_interior (K W L : Nat) (S P R Q B : Nat → Nat)
    (rows : ReturnRows K W L S P R Q B) :
    ∃ i,ReturnInteriorAt K W S P R Q i := by
  rcases rows with
    ⟨admS,admP,admR,admQ,admB,widthS,widthQ,growS,flatP,flatR,growQ,flatB,
      mapS,mapP,mapR,mapQ,sHead,sSecond,pHead,pSecond,rHead,rSecond,qHead,qSecond,
      pHigh,rHigh,guard,earlierHigh,restrictions⟩
  have roomW : 1<W := by have positive := admS.1; omega
  obtain ⟨i,two,room,different,prefixP⟩ :=
    first_nine_exit W P admP pHead pSecond roomW
  have pOne : carry P 1=0 := by change (P 0+0)/10=0; rw [pHead]
  have rOne : carry R 1=0 := by change (R 0+0)/10=0; rw [rHead]
  have qOne : carry Q 1=1 := by change (Q 0+0)/10=1; rw [qHead]
  have portsP := nine_prefix_ports W i P admP room prefixP
  have pLow : carry P i=0 := (portsP i (by omega) (Nat.le_refl i)).1.trans pOne
  have pOut : carry P (W-i)=1 := (portsP i (by omega) (Nat.le_refl i)).2.trans pHigh
  have pBit := carry_bounded P W admP.2.2.1 (W-1-i) (by omega)
  have pRef := (folded_carry_transition P W i room admP.2.2.2.1).2
  have pBound := admP.2.2.1 i room
  have pLarge : 10≤P i := by omega
  have pNext : carry P (i+1)=1 := by
    change (P i+carry P i)/10=1
    omega
  have prefixR : ∀ j,0<j → j<i → R j=9 := by
    intro j positive small
    have current := prefixP j positive small
    have low := (portsP j positive (by omega)).1.trans pOne
    have high := (portsP (j+1) (by omega) (by omega)).2.trans pHigh
    have index : W-(j+1)=W-1-j := by omega
    rw [index] at high
    have emitted := folded_emission_no_overflow P W j (by omega) admP.2.2.2.1 flatP
    rw [mapP j (by omega)] at emitted
    omega
  have portsR := nine_prefix_ports W i R admR room prefixR
  have rLow : carry R i=0 := (portsR i (by omega) (Nat.le_refl i)).1.trans rOne
  have rOut : carry R (W-i)=1 := (portsR i (by omega) (Nat.le_refl i)).2.trans rHigh
  have rBit := carry_bounded R W admR.2.2.1 (W-1-i) (by omega)
  have rRef := (folded_carry_transition R W i room admR.2.2.2.1).2
  have rLarge : 9≤R i := by omega
  have rRow := next_column_no_overflow P W i room admP.2.2.2.1 flatP
  rw [mapP i room] at rRow
  have rEquation : R i+20=2*P i+carry P (W-1-i) := by omega
  have fourteen : 14≤P i := by omega
  have prefixQ : ∀ j,0<j → j<i → Q j=9 := by
    intro j positive small
    have current := prefixR j positive small
    have low := (portsR j positive (by omega)).1.trans rOne
    have high := (portsR (j+1) (by omega) (by omega)).2.trans rHigh
    have index : W-(j+1)=W-1-j := by omega
    rw [index] at high
    have emitted := folded_emission_no_overflow R W j (by omega) admR.2.2.2.1 flatR
    rw [mapR j (by omega)] at emitted
    omega
  have portsQ := nine_prefix_ports W i Q admQ room prefixQ
  have qLow : carry Q i=1 := (portsQ i (by omega) (Nat.le_refl i)).1.trans qOne
  have qRow := next_column_no_overflow R W i room admR.2.2.2.1 flatR
  rw [mapR i room] at qRow
  have rNext : carry R (i+1)=R i/10 := by
    change (R i+carry R i)/10=R i/10
    rw [rLow,Nat.add_zero]
  have qEquation : Q i+10*(R i/10+1)=2*R i+carry R (W-1-i) := by omega
  have last : P (W-1)=2 := (admP.2.2.2.1 0 admP.1).symm.trans pHead
  have sourceRoom : i<K := by
    by_cases same : i=W-1
    · rw [same,last] at fourteen
      omega
    · omega
  have sourcePrefix := source_nine_prefix K W i S P admS widthS growS mapS sSecond sourceRoom prefixP
  have previous := sourcePrefix (i-1) (by omega) (by omega)
  have sourceRow := growing_row K W S P admS widthS growS mapS i (by omega) sourceRoom
  have sourceIndex : i-1+1=i := by omega
  have sourceOrdinary : carry S i=(S (i-1)+carry S (i-1))/10 := by
    calc
      carry S i=carry S (i-1+1) := congrArg (carry S) sourceIndex.symm
      _=(S (i-1)+carry S (i-1))/10 := rfl
  have sourceReflected := (folded_carry_transition S K i sourceRoom admS.2.2.2.1).2
  have sourcePreviousBit := carry_bounded S K admS.2.2.1 (i-1) (by omega)
  have sourceInnerBit := carry_bounded S K admS.2.2.1 (K-1-i) (by omega)
  have sourceOuterBit := carry_bounded S K admS.2.2.1 (K-i) (by omega)
  have sourceFirstDigitBound : (S i+carry S i)%10≤9 := by
    have bounded := Nat.mod_lt (S i+carry S i) (by decide : 0<10)
    omega
  have sourceCurrentBound := admS.2.2.1 i sourceRoom
  have sourcePreviousBound := admS.2.2.1 (i-1) (by omega)
  have even : i%2=0 := by
    by_cases odd : i%2=1
    · have alternatives := previous.2 (by omega)
      rcases alternatives with previousTwo | previousEleven
      · have delayedBound : (S (i-1)+carry S (K-i))%10≤3 := by
          rw [previousTwo]
          exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left sourceOuterBit 2)
        have emittedBound : P i≤12 := calc
          P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := sourceRow
          _≤9+3 := Nat.add_le_add sourceFirstDigitBound delayedBound
          _=12 := rfl
        omega
      · have delayedBound : (S (i-1)+carry S (K-i))%10≤2 := by
          rw [previousEleven]
          have outerSmall : carry S (K-i)<10 :=
            Nat.lt_of_le_of_lt sourceOuterBit (by decide : 1<10)
          rw [Nat.add_mod, Nat.mod_eq_of_lt outerSmall]
          change (1+carry S (K-i))%10≤2
          exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add_left sourceOuterBit 1)
        have emittedBound : P i≤11 := calc
          P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := sourceRow
          _≤9+2 := Nat.add_le_add sourceFirstDigitBound delayedBound
          _=11 := rfl
        omega
    · omega
  have sourcePrevious : S (i-1)=7 ∨ S (i-1)=16 := previous.1 (by omega)
  have seventeen : P i≤17 := by
    rcases sourcePrevious with a | a <;> omega
  have sourceException : P i=17 →
      S (i-1)=7 ∧ S i=9 ∧ carry S i=0 ∧ carry S (i+1)=0 ∧
      carry S (K-i)=1 ∧ carry S (K-1-i)=1 := by
    intro high
    have next : carry S (i+1)=(S i+carry S i)/10 := rfl
    rcases sourcePrevious with previousSeven | previousSixteen
    · have lowZero : carry S i=0 := by
        rw [previousSeven] at sourceOrdinary
        omega
      have delayed : (S (i-1)+carry S (K-i))%10=7+carry S (K-i) := by
        rw [previousSeven]
        omega
      have selectedRow : 17=S i%10+7+carry S (K-i) := by
        simpa only [high,lowZero,Nat.add_zero,delayed,Nat.add_assoc] using sourceRow
      rw [lowZero,Nat.add_zero] at sourceFirstDigitBound
      have outerOne : carry S (K-i)=1 := by omega
      have residueNine : S i%10=9 := by omega
      have currentNine : S i=9 := by omega
      have nextZero : carry S (i+1)=0 := by
        simpa only [currentNine,lowZero] using next
      have innerOne : carry S (K-1-i)=1 := by
        rw [currentNine,outerOne] at sourceReflected
        omega
      exact ⟨previousSeven,currentNine,lowZero,nextZero,outerOne,innerOne⟩
    · have delayedBound : (S (i-1)+carry S (K-i))%10≤7 := by
        rw [previousSixteen]
        omega
      have emittedBound : P i≤16 := calc
        P i=(S i+carry S i)%10+(S (i-1)+carry S (K-i))%10 := sourceRow
        _≤9+7 := Nat.add_le_add sourceFirstDigitBound delayedBound
        _=16 := rfl
      omega
  have qBound : Q i≤11 := by omega
  have current := restrictions i (by omega) room
  have qRef := current.1.2.2.1
  have qInnerBit := carry_bounded Q W admQ.2.2.1 (W-1-i) (by omega)
  have previousQ : Q (i-1)=9 := prefixQ (i-1) (by omega) (by omega)
  have residue := current.2.1
  have notThree : Q i≠3 := by intro bad; omega
  have notEight : Q i≠8 := by intro bad; omega
  have fifteenBits : P i=15 → carry P (W-1-i)+carry R (W-1-i)≤1 := by
    intro fifteen
    omega
  have seventeenBits : P i=17 → 1≤carry P (W-1-i)+carry R (W-1-i) := by
    intro high
    omega
  have beforeCenter : 2*i+1≤W := by
    have mirrored := admP.2.2.2.1 i room
    by_cases zero : W-1-i=0
    · rw [zero,pHead] at mirrored
      omega
    · by_cases earlier : W-1-i<i
      · have nine := prefixP (W-1-i) (by omega) earlier
        omega
      · omega
  have smallPrefix := growth_small_prefix W L i Q B admQ widthQ growQ mapQ qHead room two prefixQ
  obtain ⟨bLow,cLow⟩ := guarded_small_prefix L i B admB flatB (by omega) guard smallPrefix

  have notOddCenter : W≠2*i+1 := by
    intro centered
    have index : W-1-i=i := by omega
    have centerEven := admP.2.2.2.2 i room (by omega)
    have pInner : carry P (W-1-i)=0 := by rw [index,pLow]
    have rInner : carry R (W-1-i)=0 := by rw [index,rLow]
    have pValue : P i=16 := by omega
    have rValue : R i=12 := by omega
    have qValue : Q i=4 := by omega
    have qNext : carry Q (i+1)=0 := by
      change (Q i+carry Q i)/10=0
      omega
    have qOut : carry Q (W-i)=0 := by
      have joined : W-i=i+1 := by omega
      rw [joined,qNext]
    have bRow := growing_row W L Q B admQ widthQ growQ mapQ i (by omega) room
    have bValue : B i=14 := by omega
    have bNext : carry B (i+1)=1 := by change (B i+carry B i)/10=1; omega
    have cRow := folded_emission_no_overflow B L i (by omega) admB.2.2.2.1 flatB
    have inner : L-1-i=i+1 := by omega
    rw [inner] at cRow
    have cValue : nextColumns B L i=9 := by omega
    have cNext : carry (nextColumns B L) (i+1)=0 := by
      change (nextColumns B L i+carry (nextColumns B L) i)/10=0
      omega
    have guarded := guard i (by omega)
    rw [inner] at guarded
    unfold DoubleLowGuard at guarded
    omega
  have notEvenCenter : W≠2*i+2 := by
    intro centered
    have mirror : W-1-i=i+1 := by omega
    have pMirror : P (i+1)=P i := by
      have h := admP.2.2.2.1 i room
      rw [mirror] at h
      exact h.symm
    have rMirror : R (i+1)=R i := by
      have h := admR.2.2.2.1 i room
      rw [mirror] at h
      exact h.symm
    have qMirror : Q (i+1)=Q i := by
      have h := admQ.2.2.2.1 i room
      rw [mirror] at h
      exact h.symm
    have pInner : carry P (W-1-i)=1 := by rw [mirror,pNext]
    have rDouble : carry R (i+2)=(R (i+1)+carry R (i+1))/10 := rfl
    have outIndex : W-i=i+2 := by omega
    have rMore : 10≤R i := by
      have bound := admR.2.2.1 i room
      rw [outIndex] at rOut
      omega
    have rInner : carry R (W-1-i)=1 := by rw [mirror,rNext]; omega
    have alternatives : P i=16 ∨ P i=17 := by omega
    rcases alternatives with sixteen | high
    · have qValue : Q i=7 := by omega
      have qNext : carry Q (i+1)=0 := by change (Q i+carry Q i)/10=0; omega
      have qDouble : carry Q (i+2)=0 := by
        change (Q (i+1)+carry Q (i+1))/10=0
        omega
      have qOut : carry Q (W-i)=0 := by rw [outIndex,qDouble]
      have bRow := growing_row W L Q B admQ widthQ growQ mapQ i (by omega) room
      have bValue : B i=17 := by omega
      have centerRow := growing_row W L Q B admQ widthQ growQ mapQ (i+1) (by omega) (by omega)
      have centerPrevious : i+1-1=i := by omega
      have centerReflection : W-(i+1)=i+1 := by omega
      rw [centerPrevious,centerReflection] at centerRow
      have centerValue : B (i+1)=14 := by omega
      have bNext : carry B (i+1)=1 := by change (B i+carry B i)/10=1; omega
      have bDouble : carry B (i+2)=1 := by
        change (B (i+1)+carry B (i+1))/10=1
        omega
      have inner : L-1-i=i+2 := by omega
      have guarded := guard i (by omega)
      rw [inner] at guarded
      unfold DoubleLowGuard at guarded
      omega
    · have qValue : Q i=11 := by omega
      have alphabet : ∀ j,j<W → Q j=9 ∨ Q j=11 := by
        intro j jr
        by_cases zero : j=0
        · subst j
          exact Or.inr qHead
        · by_cases left : j<i
          · exact Or.inl (prefixQ j (by omega) left)
          · by_cases first : j=i
            · subst j
              exact Or.inr qValue
            · by_cases second : j=i+1
              · subst j
                exact Or.inr (qMirror.trans qValue)
              · have reflection := admQ.2.2.2.1 j jr
                by_cases endpoint : W-1-j=0
                · exact Or.inr (reflection.trans (by rw [endpoint,qHead]))
                · have nine := prefixQ (W-1-j) (by omega) (by omega)
                  exact Or.inl (reflection.trans nine)
      have low := nine_eleven_low_next W L Q B admQ widthQ growQ mapQ qHead alphabet
      obtain ⟨j,jr,large⟩ := earlierHigh
      have small := low j jr
      omega
  refine ⟨i,two,sourceRoom,by omega,even,?_,sourcePrefix,
    pLow,pOut,rLow,rOut,qLow,fourteen,seventeen,rLarge,qBound,
    pBit,rBit,rEquation,qEquation,notThree,notEight,fifteenBits,?_⟩
  · intro j positive small
    exact ⟨prefixP j positive small,prefixR j positive small,prefixQ j positive small⟩
  · intro high
    exact ⟨seventeenBits high,sourceException high⟩

private theorem temporal_admissible (t W : Nat) (g : Nat → Nat)
    (temporal : ElevenTemporalData t W g) (u : Nat) (before : u≤t) :
    Admissible (ActualWidth u) (ActualColumns u) := by
  obtain ⟨f,canonical,mapped⟩ := temporal.2.2.1 u before
  exact NormalizationBridge.admissible_congr (ActualWidth u)
    (columnSum f (ActualWidth u)) (ActualColumns u)
    (NormalizationBridge.canonical_admissible (orbit 196 u) f (ActualWidth u) canonical)
    mapped

/-- Every supplied count-one edge is refined at the same r, W, g and e.
No first-non-nine hypothesis, new predecessor, or replacement count is supplied. -/
private theorem same_selected_count_one_interior
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1)
    (selected : IncomingAdjacentData W L g e)
    (outer : columnSum g W 0=11)
    (r : Nat) (time : t-3=r+3) (edge : ThreeStepElevenReturn r) :
    ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      (columnSum g W) (columnSum e L) ∧
    ∃ i,ReturnInteriorAt (ActualWidth r) W
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      (columnSum g W) i := by
  have sourceSeven := same_actual_eleven_return_source_seven r edge
  have temporal := same_actual196_outer_eleven_temporal_descent (t-3) g W canonical outer
  have sourceAdm := temporal_admissible (t-3) W g temporal r (by omega)
  have pAdm := temporal_admissible (t-3) W g temporal (r+1) (by omega)
  have rAdm := temporal_admissible (t-3) W g temporal (r+2) (by omega)
  have sStep := temporal.2.2.2.1 r (by omega)
  have pStep := temporal.2.2.2.1 (r+1) (by omega)
  have rStep := temporal.2.2.2.1 (r+2) (by omega)
  rcases edge with
    ⟨sHead,pHead,rHead,qHead,growS,flatP,flatR,pHigh,rHigh,widthReturn⟩
  have endpointWidth : ActualWidth (r+3)=W := by rw [←time]; exact temporal.1
  have widthS : ActualWidth r+1=W := widthReturn.symm.trans endpointWidth
  have widthP : ActualWidth (r+1)=W := by
    have next := sStep.1
    change carry (ActualColumns r) (ActualWidth r)=1 at growS
    simpa only [nextWidth,growS,Nat.one_ne_zero,if_false,widthS] using next
  have joinP : r+1+1=r+2 := by omega
  have widthR : ActualWidth (r+2)=W := by
    have next := pStep.1
    rw [joinP] at next
    change carry (ActualColumns (r+1)) (ActualWidth (r+1))=0 at flatP
    rw [widthP] at flatP next
    simpa only [nextWidth,flatP,if_true,widthP] using next
  change carry (ActualColumns r) (ActualWidth r)=1 at growS
  change carry (ActualColumns (r+1)) (ActualWidth (r+1))=0 at flatP
  change carry (ActualColumns (r+2)) (ActualWidth (r+2))=0 at flatR
  change carry (ActualColumns (r+1)) (ActualWidth (r+1)-1)=1 at pHigh
  change carry (ActualColumns (r+2)) (ActualWidth (r+2)-1)=1 at rHigh
  rw [widthP] at pAdm flatP pHigh
  rw [widthR] at rAdm flatR rHigh
  have mapS : ∀ j,j<W → nextColumns (ActualColumns r) (ActualWidth r) j=ActualColumns (r+1) j := by
    intro j jr
    exact (sStep.2 j (by rw [widthP]; exact jr)).symm
  have mapP : ∀ j,j<W → nextColumns (ActualColumns (r+1)) W j=ActualColumns (r+2) j := by
    intro j jr
    have h := pStep.2 j (by rw [joinP,widthR]; exact jr)
    simpa only [joinP,widthP] using h.symm
  have mapR : ∀ j,j<W → nextColumns (ActualColumns (r+2)) W j=columnSum g W j := by
    intro j jr
    have joinR : r+2+1=r+3 := by omega
    have h := rStep.2 j (by rw [joinR,endpointWidth]; exact jr)
    rw [joinR,widthR] at h
    have exactQ := temporal.2.1 j jr
    rw [time] at exactQ
    exact h.symm.trans exactQ
  have highB : ∃ j,j<L ∧ 10≤columnSum e L j := by
    simpa only [iterPairs] using old.strong.entry.full.profiled.earlier_high 0 (by decide)
  have flatB : carry (columnSum e L) L=0 :=
    old.strong.entry.full.profiled.run.zero 0 (by decide)
  have rows : ReturnRows (ActualWidth r) W L
      (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
      (columnSum g W) (columnSum e L) :=
    ⟨sourceAdm,pAdm,rAdm,selected.1,selected.2.1,widthS,selected.2.2.1,
      growS,flatP,flatR,growing,flatB,mapS,mapP,mapR,selected.2.2.2.1,
      sHead,sourceSeven.2,pHead,sourceSeven.1.2.1,rHead,sourceSeven.1.2.2.1,
      outer,(by
        have qNine := sourceSeven.1.2.2.2
        have mapped := temporal.2.1 1 (by have pos := sourceAdm.1; omega)
        rw [time] at mapped
        exact mapped.symm.trans qNine),
      pHigh,rHigh,selected.2.2.2.2.2.2.1,highB,selected.2.2.2.2.2.2.2⟩
  exact ⟨rows,return_rows_interior _ _ _ _ _ _ _ _ rows⟩

/-- The existential is the original SevenReturnTerminalData witness,
with every old field retained before its conditional interior refinement. -/
def CountOneTerminalData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  ∃ r count : Nat,
    (t-3=r+3*count ∧ OuterElevenEntry r ∧
      (∀ j,j≤count → ActualHead (r+3*j)=11) ∧
      (∀ j,j<count → ThreeStepElevenReturn (r+3*j)) ∧
      W=ActualWidth r+count ∧ count≤1 ∧
      ((∀ u,u<t-3 → ActualHead u≠11) → r=t-3 ∧ count=0) ∧
      (count=1 → ActualColumns r 1=7 ∧ columnSum g W 1=9 ∧ columnSum d L 0=8) ∧
      (columnSum d L 0=9 → count=0)) ∧
    (count=1 →
      ReturnRows (ActualWidth r) W L
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) (columnSum e L) ∧
      ∃ i,ReturnInteriorAt (ActualWidth r) W
        (ActualColumns r) (ActualColumns (r+1)) (ActualColumns (r+2))
        (columnSum g W) i)

/-- Whole original selected profile, all-column incoming guard, and full
source-seven parent first. Head11 and count1 are conclusion guards. -/
def SelectedInteriorData (t L W : Nat) (d e g : Nat → Nat) : Prop :=
  (IncomingEntryProfiledRun t L 3 W d e g ∧ IncomingAdjacentData W L g e) ∧
  ((IncomingHeadData 3 L W e g ∧
      (3=3 → columnSum g W 0=11 → ElevenTemporalData (t-3) W g)) ∧
    (3=3 → columnSum g W 0=11 → SevenReturnTerminalData t L 3 W d g)) ∧
  (columnSum g W 0=11 → CountOneTerminalData t L W d e g)

theorem same_selected_eleven_return_interior
    (t L W : Nat) (d e g : Nat → Nat)
    (old : IncomingEntryProfiledRun t L 3 W d e g)
    (canonical : Canonical (orbit 196 (t-3)) g W)
    (growing : carry (columnSum g W) W=1) :
    SelectedInteriorData t L W d e g := by
  have adjacent := same_selected_three_incoming_adjacent t L W d e g old canonical growing
  have parent := same_selected_eleven_return_terminal_eight
    t L 3 W d e g old.strong.entry.full.profiled.run canonical growing
  refine ⟨adjacent,parent,?_⟩
  intro outer
  obtain ⟨r,count,time,entry,heads,edges,width,bound,first,oneResult,nineResult⟩ :=
    parent.2 rfl outer
  refine ⟨r,count,⟨time,entry,heads,edges,width,bound,first,oneResult,nineResult⟩,?_⟩
  intro one
  have edge : ThreeStepElevenReturn r := by
    simpa only [Nat.mul_zero,Nat.add_zero] using edges 0 (by omega)
  have sameTime : t-3=r+3 := by omega
  exact same_selected_count_one_interior t L W d e g old canonical growing
    adjacent.2 outer r sameTime edge

/-- The exact seven original first-hit inputs retain the old complete
frontier. Every selected k3/head11/count1 witness receives the same
conditional all-width refinement; other coarse categories are untouched. -/
theorem first_hit_eleven_return_interior
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u,u≤t → ¬Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1))) :
    (IncomingEntryCases t L d ∧ IncomingAdjacentCases t L d) ∧
    (∀ (W : Nat) (e g : Nat → Nat),
      IncomingEntryProfiledRun t L 3 W d e g →
      Canonical (orbit 196 (t-3)) g W →
      carry (columnSum g W) W=1 → SelectedInteriorData t L W d e g) := by
  refine ⟨first_hit_incoming_adjacent_cases t L d time canonical minimal palindrome,?_⟩
  intro W e g old incoming growing
  exact same_selected_eleven_return_interior t L W d e g old incoming growing

#print axioms return_rows_interior
#print axioms same_selected_eleven_return_interior
#print axioms first_hit_eleven_return_interior

end Direct196Nongrowth.ThreeEntryElevenReturnInterior
