import P196.NeutralNineCap.EightBulkOddEighteenPredecessor

/-!
SOURCE ONLY, UNCOMPILED.

This separate extension uses the unchanged Adjacent18 provider. It does not
replace that provider or assume its native acceptance. The accepted
LocalColumns recurrences are attached to the SAME phase-six and phase-seven
full rows. The phase-six head is zero and its actual reverse inlet is one.

The two scan inductions remove the exceptional mixed-bit all-nine source
triple from the even-edge nine fiber. They retain the actual output-row
scans supplied by the odd phase-seven edge. The remaining balance is a
necessary condition, not a source-row realization or a six-clock supplier.
In particular the scalar source triple [4,5,4] is not discarded.
-/
namespace NeutralNineCap.EightBulkEvenNineBalance

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkOddEighteenPredecessor

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private structure EvenScanData (N : Nat)
    (A B L H U V : Nat → Nat) : Prop where
  source_bound : ∀ i, A i<=18
  low_bound : ∀ i, L i<=1
  high_bound : ∀ i, H i<=1
  low_step : ∀ i, i<N → L (i+1)=(A i+L i)/10
  high_step : ∀ i, i<N → H i=(A i+H (i+1))/10
  row_step : ∀ i, 0<i → i<N →
    B i=(A i+L i)%10+(A (i-1)+H i)%10
  target_low_step : ∀ i, i<N → U (i+1)=(B i+U i)/10
  target_high_step : ∀ i, i<N → V i=(B i+V (i+1))/10
  target_low_bound : ∀ i, U i<=1
  target_high_bound : ∀ i, V i<=1
  head_ne_nine : A 0≠9
  high_end : H N=1

/-- The first non-nine to the left starts an actual target carry one.
It then passes through the actual target nines. No source or target
carry is chosen independently. -/
private theorem left_scan_transport
    {N : Nat} {A B L H U V : Nat → Nat}
    (d : EvenScanData N A B L H U V) :
    ∀ n, n<=N → 0<n → A (n-1)=9 → L n=0 → H n=1 → U n=1 := by
  intro n
  induction n with
  | zero =>
      intro _ hpos
      omega
  | succ n ih =>
      intro hn _ ha hl hh
      cases n with
      | zero =>
          have hzero : A 0=9 := by simpa using ha
          exact False.elim (d.head_ne_nine hzero)
      | succ m =>
          change m+2<=N at hn
          change A (m+1)=9 at ha
          change L (m+2)=0 at hl
          change H (m+2)=1 at hh
          change U (m+2)=1
          have hindex : m+1<N := by omega
          have lo1 : L (m+2)=(A (m+1)+L (m+1))/10 :=
            d.low_step (m+1) hindex
          have hi1 : H (m+1)=(A (m+1)+H (m+2))/10 :=
            d.high_step (m+1) hindex
          have low1 : L (m+1)=0 := by omega
          have high1 : H (m+1)=1 := by omega
          have lo0 : L (m+1)=(A m+L m)/10 :=
            d.low_step m (by omega)
          have bound : A m<=9 := by omega
          have step : B (m+1)=
              (A (m+1)+L (m+1))%10+(A m+H (m+1))%10 := by
            simpa only [Nat.add_sub_cancel] using
              d.row_step (m+1) (by omega) hindex
          have out : U (m+2)=(B (m+1)+U (m+1))/10 :=
            d.target_low_step (m+1) hindex
          by_cases hx : A m=9
          · have previous : U (m+1)=1 :=
              ih (by omega) (by omega)
                (by simpa only [Nat.add_sub_cancel] using hx) low1 high1
            have target : B (m+1)=9 := by omega
            omega
          · have target : 10<=B (m+1) := by omega
            have output_bound : U (m+2)<=1 := d.target_low_bound (m+2)
            omega

/-- The reverse induction terminates at the actual source reverse
inlet one. A source nine with low one and high zero forces the actual
target reverse scan one immediately to its right. -/
private theorem right_scan_transport
    {N : Nat} {A B L H U V : Nat → Nat}
    (d : EvenScanData N A B L H U V) :
    ∀ n, n<N → A n=9 → L n=1 → H (n+1)=0 → V (n+1)=1 := by
  have walk : ∀ offset n, n+offset=N → n<N →
      A n=9 → L n=1 → H (n+1)=0 → V (n+1)=1 := by
    intro offset
    induction offset with
    | zero =>
        intro n hsum hlt
        omega
    | succ offset ih =>
        intro n hsum hn ha hl hh
        by_cases hlast : n+1=N
        · have ending : H (n+1)=1 := by
            rw [hlast]
            exact d.high_end
          omega
        · have next_index : n+1<N := by omega
          have hi1 : H (n+1)=(A (n+1)+H (n+2))/10 :=
            d.high_step (n+1) next_index
          have bound : A (n+1)<=9 := by omega
          have lo0 : L (n+1)=(A n+L n)/10 := d.low_step n hn
          have next_low : L (n+1)=1 := by omega
          have step : B (n+1)=
              (A (n+1)+L (n+1))%10+(A n+H (n+1))%10 := by
            simpa only [Nat.add_sub_cancel] using
              d.row_step (n+1) (by omega) next_index
          have out : V (n+1)=(B (n+1)+V (n+2))/10 :=
            d.target_high_step (n+1) next_index
          by_cases hx : A (n+1)=9
          · have next_high : H (n+2)=0 := by omega
            have following : V (n+2)=1 :=
              ih (n+1) (by omega) next_index hx next_low next_high
            have target : B (n+1)=9 := by omega
            omega
          · have target : 10<=B (n+1) := by omega
            have output_bound : V (n+1)<=1 := d.target_high_bound (n+1)
            omega
  intro n hn ha hl hh
  exact walk (N-n) n (by omega) hn ha hl hh

/-- The isolated nine fiber has one exceptional all-nine source branch.
Its outer bits are opposite. All other branches obey the displayed
two-step coefficient/carry balance. -/
private theorem adjacent_nine_scalar
    (a b c l h p q r s : Nat)
    (ha : a<=18) (hb : b<=18) (hc : c<=18)
    (hl : l<=1) (hh : h<=1)
    (lo0 : p=(a+l)/10) (lo1 : r=(b+p)/10)
    (hi1 : q=(b+s)/10) (hi2 : s=(c+h)/10)
    (e0 : (b+p)%10+(a+q)%10=9)
    (e1 : (c+r)%10+(b+s)%10=9) :
    (a=9 ∧ b=9 ∧ c=9 ∧ l+h=1) ∨ a+9*s=c+9*p := by
  have hp : p=0 ∨ p=1 := by omega
  have hs : s=0 ∨ s=1 := by omega
  have hq : q=0 ∨ q=1 := by omega
  by_cases hb9 : b=9
  · subst b
    rcases hp with hp | hp <;> rcases hs with hs | hs <;> omega
  · right
    have qr : q=r := by omega
    subst r
    rcases hp with hp | hp <;> rcases hs with hs | hs <;>
      rcases hq with hq | hq <;> omega

private theorem adjacent_nine_balance
    {N : Nat} {A B L H U V : Nat → Nat}
    (d : EvenScanData N A B L H U V) (j : Nat)
    (hmargin : j+2<N)
    (hpair : B (j+1)=9 ∧ B (j+2)=9)
    (hleft : U (j+1)=0) (hright : V (j+3)=0) :
    A j+9*H (j+2)=A (j+2)+9*L (j+1) := by
  have lo0 : L (j+1)=(A j+L j)/10 := d.low_step j (by omega)
  have lo1 : L (j+2)=(A (j+1)+L (j+1))/10 :=
    d.low_step (j+1) (by omega)
  have hi1 : H (j+1)=(A (j+1)+H (j+2))/10 :=
    d.high_step (j+1) (by omega)
  have hi2 : H (j+2)=(A (j+2)+H (j+3))/10 :=
    d.high_step (j+2) hmargin
  have step0 : (A (j+1)+L (j+1))%10+(A j+H (j+1))%10=9 := by
    have step := d.row_step (j+1) (by omega) (by omega)
    simpa only [Nat.add_sub_cancel] using step.symm.trans hpair.1
  have predecessor : j+2-1=j+1 := by omega
  have step1 :
      (A (j+2)+L (j+2))%10+(A (j+1)+H (j+2))%10=9 := by
    have step := d.row_step (j+2) (by omega) hmargin
    simpa only [predecessor] using step.symm.trans hpair.2
  have result := adjacent_nine_scalar
    (A j) (A (j+1)) (A (j+2)) (L j) (H (j+3))
    (L (j+1)) (H (j+1)) (L (j+2)) (H (j+2))
    (d.source_bound j) (d.source_bound (j+1)) (d.source_bound (j+2))
    (d.low_bound j) (d.high_bound (j+3)) lo0 lo1 hi1 hi2 step0 step1
  rcases result with exceptional | balanced
  · rcases exceptional with ⟨ha,hb,hc,hbits⟩
    have bits : (L j=0 ∧ H (j+3)=1) ∨ (L j=1 ∧ H (j+3)=0) := by
      omega
    rcases bits with left_bits | right_bits
    · have source_low : L (j+1)=0 := by omega
      have middle_high : H (j+2)=1 := by omega
      have source_high : H (j+1)=1 := by omega
      have forced : U (j+1)=1 :=
        left_scan_transport d (j+1) (by omega) (by omega)
          (by simpa only [Nat.add_sub_cancel] using ha) source_low source_high
      omega
    · have first_low : L (j+1)=1 := by omega
      have source_low : L (j+2)=1 := by omega
      have forced : V (j+3)=1 :=
        right_scan_transport d (j+2) hmargin hc source_low right_bits.2
      omega
  · exact balanced

/-- One attachment of both rows and all six arrays to the actual
phase-six edge. The target scan bounds come from the SAME outgoing
phase-seven edge; bounded target coefficients are not inferred from
the source-only part of Accept. -/
private theorem actual_phase_six_scans
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) :
    EvenScanData (fullRow k R 6).length
      (cell (fullRow k R 6)) (cell (fullRow k R 7))
      (lowAt (fullRow k R 6) (rightFrameAt 6).lowIn)
      (highAt (fullRow k R 6) (rightFrameAt 6).highIn)
      (lowAt (fullRow k R 7) (rightFrameAt 7).lowIn)
      (highAt (fullRow k R 7) (rightFrameAt 7).highIn) := by
  have edge6 : Accept (rightFrameAt 6) (fullRow k R 6) (fullRow k R 7) :=
    existingEighteenEdge k R hk h 6
  have edge7 : Accept (rightFrameAt 7) (fullRow k R 7) (fullRow k R 8) :=
    existingEighteenEdge k R hk h 7
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingEighteenPorts u).1
    have hr := existingEighteenWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  have same_length : (fullRow k R 6).length=(fullRow k R 7).length := by
    rw [hlen,hlen]
  refine {
    source_bound := fun i => existingEighteenCellBound _ edge6.1 i
    low_bound := fun i => existingEighteenLowBound _ edge6.1 _ i (low_in_le 6)
    high_bound := fun i => existingEighteenHighBound _ edge6.1 _ i
      (existingEighteenFrameHigh 6)
    low_step := fun i hi => existingEighteenLowSucc _ _ i hi
    high_step := fun i hi => existingEighteenHighSucc _ _ i hi
    row_step := ?_
    target_low_step := ?_
    target_high_step := ?_
    target_low_bound := fun i => existingEighteenLowBound _ edge7.1 _ i (low_in_le 7)
    target_high_bound := fun i => existingEighteenHighBound _ edge7.1 _ i
      (existingEighteenFrameHigh 7)
    head_ne_nine := ?_
    high_end := ?_
  }
  · intro i hpos hsource
    have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
    have target_index : i-(rightFrameAt 6).targetLeft.length<
        (fullRow k R 7).length := by
      rw [crop,Nat.sub_zero]
      omega
    have step := right_cap_interior_step 6 i
      (fullRow k R 6) (fullRow k R 7) edge6 hpos hsource
      (by rw [crop] <;> omega) target_index
    rw [if_pos (show 6%2=0 from rfl)] at step
    simpa only [cell,crop,Nat.sub_zero] using step
  · intro i hi
    exact existingEighteenLowSucc _ _ i (by omega)
  · intro i hi
    exact existingEighteenHighSucc _ _ i (by omega)
  · change 0≠9
    decide
  · simpa only [highAt,List.drop_length,List.reverse_nil,exitCarry] using
      (show (rightFrameAt 6).highIn=1 from rfl)

/-- The actual all-nine phase-seven pair with its actual outer zero scans
forces a balance across the three actual phase-six coefficients. The SAME
positive 304*k return supplies the two rows and both scan boundaries. -/
theorem returning_phase_seven_nine_pair_balance
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hmargin : r+2<(R 0).length)
    (hpair : cell (fullRow k R 7) (8+r+1)=9 ∧
      cell (fullRow k R 7) (8+r+2)=9)
    (hscans :
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=0) :
    cell (fullRow k R 6) (8+r)+
        9*highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+2)=
      cell (fullRow k R 6) (8+r+2)+
        9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+1) := by
  have hlen : (fullRow k R 6).length=8+(R 0).length := by
    have hw : (word 6).length=8 := (existingEighteenPorts 6).1
    have hr := existingEighteenWidth k R hk h 6
    simp only [fullRow,List.length_append,hw,hr]
  exact adjacent_nine_balance (actual_phase_six_scans k R hk h) (8+r)
    (by rw [hlen] <;> omega) hpair hscans.1 hscans.2

/-- Strengthen only the nine branch of the frozen actual odd-edge
pullback. The phase-seven crop offset remains +1. The eighteen branch
is retained, and no occurrence of an eighteen interval is asserted. -/
theorem returning_phase_eight_eighteen_pair_balanced_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r : Nat) (hmargin : r+2<(R 0).length)
    (hpair : cell (fullRow k R 8) (8+r)=18 ∧
      cell (fullRow k R 8) (8+r+1)=18) :
    ((cell (fullRow k R 7) (8+r+1)=9 ∧
      cell (fullRow k R 7) (8+r+2)=9 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=0) ∧
     cell (fullRow k R 6) (8+r)+
         9*highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+2)=
       cell (fullRow k R 6) (8+r+2)+
         9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+1)) ∨
    (cell (fullRow k R 7) (8+r+1)=18 ∧
      cell (fullRow k R 7) (8+r+2)=18 ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+3)=1) := by
  rcases returning_phase_eight_eighteen_pair_predecessor
    k R hk h r hmargin hpair with nine | eighteen
  · left
    exact ⟨nine,returning_phase_seven_nine_pair_balance k R hk h r hmargin
      ⟨nine.1,nine.2.1⟩ ⟨nine.2.2.1,nine.2.2.2⟩⟩
  · right
    exact eighteen


/-!
Supplied-interval extension. Adjacent predecessor pairs refer to the SAME
physical coefficient at their overlap. No interval occurrence is supplied.
-/

private theorem interval_constant_of_adjacent_equal
    (A : Nat → Nat) (n : Nat)
    (pairs : ∀ i, i+1<n → A (i+1)=A i) :
    ∀ i, i<n → A i=A 0 := by
  intro i
  induction i with
  | zero =>
      intro _
      rfl
  | succ i ih =>
      intro hi
      exact (pairs i (by omega)).trans (ih (by omega))

private theorem odd_interval_overlap
    (A L H : Nat → Nat) (n : Nat) (hn : 2<=n)
    (pairs : ∀ i, i+1<n →
      (A i=9 ∧ A (i+1)=9 ∧ L i=0 ∧ H (i+2)=0) ∨
      (A i=18 ∧ A (i+1)=18 ∧ L i=1 ∧ H (i+2)=1)) :
    ((∀ i, i<n → A i=9) ∧ L 0=0 ∧ H n=0) ∨
    ((∀ i, i<n → A i=18) ∧ L 0=1 ∧ H n=1) := by
  have equal_next : ∀ i, i+1<n → A (i+1)=A i := by
    intro i hi
    rcases pairs i hi with nine | eighteen
    · exact nine.2.1.trans nine.1.symm
    · exact eighteen.2.1.trans eighteen.1.symm
  have uniform := interval_constant_of_adjacent_equal A n equal_next
  have end_index : n-2+2=n := by omega
  have first := pairs 0 (by omega)
  have last := pairs (n-2) (by omega)
  rw [end_index] at last
  rcases first with nine | eighteen
  · left
    refine ⟨fun i hi => (uniform i hi).trans nine.1,nine.2.2.1,?_⟩
    rcases last with last_nine | last_eighteen
    · exact last_nine.2.2.2
    · have value : A (n-2)=9 := (uniform (n-2) (by omega)).trans nine.1
      omega
  · right
    refine ⟨fun i hi => (uniform i hi).trans eighteen.1,eighteen.2.2.1,?_⟩
    rcases last with last_nine | last_eighteen
    · have value : A (n-2)=18 := (uniform (n-2) (by omega)).trans eighteen.1
      omega
    · exact last_eighteen.2.2.2

private theorem even_interval_overlap
    (A L H : Nat → Nat) (n : Nat) (hn : 3<=n)
    (fibers : ∀ i, i+1<n →
      (A i=9 ∧ A (i+1)=9 ∧ A (i+2)=9 ∧ L i=0 ∧ H (i+3)=0) ∨
      (A i=9 ∧ A (i+1)=8 ∧ A (i+2)=9 ∧ L i=1 ∧ H (i+3)=1) ∨
      (A i=18 ∧ A (i+1)=18 ∧ A (i+2)=18)) :
    ((∀ i, i<=n → A i=9) ∧ L 0=0 ∧ H (n+1)=0) ∨
    (∀ i, i<=n → A i=18) := by
  have pure_pairs : ∀ i, i+1<n →
      (A i=9 ∧ A (i+1)=9 ∧ A (i+2)=9 ∧ L i=0 ∧ H (i+3)=0) ∨
      (A i=18 ∧ A (i+1)=18 ∧ A (i+2)=18) := by
    intro i hi
    rcases fibers i hi with nine | middle | eighteen
    · exact Or.inl nine
    · exfalso
      by_cases hzero : i=0
      · subst i
        have middle_eight : A 1=8 := middle.2.1
        have neighbor : A 1=9 ∨ A 1=18 := by
          rcases fibers 1 (by omega) with nine1 | middle1 | eighteen1
          · exact Or.inl nine1.1
          · exact Or.inl middle1.1
          · exact Or.inr eighteen1.1
        rcases neighbor with nine1 | eighteen1 <;> omega
      · have previous_index : i-1+2=i+1 := by omega
        have neighbor : A (i+1)=9 ∨ A (i+1)=18 := by
          rcases fibers (i-1) (by omega) with nine0 | middle0 | eighteen0
          · left
            simpa only [previous_index] using nine0.2.2.1
          · left
            simpa only [previous_index] using middle0.2.2.1
          · right
            simpa only [previous_index] using eighteen0.2.2
        have middle_eight : A (i+1)=8 := middle.2.1
        rcases neighbor with nine0 | eighteen0 <;> omega
    · exact Or.inr eighteen
  have equal_next : ∀ i, i+1<n → A (i+1)=A i := by
    intro i hi
    rcases pure_pairs i hi with nine | eighteen
    · exact nine.2.1.trans nine.1.symm
    · exact eighteen.2.1.trans eighteen.1.symm
  have uniform := interval_constant_of_adjacent_equal A n equal_next
  have final_cell : n-2+2=n := by omega
  have final_scan : n-2+3=n+1 := by omega
  have first := pure_pairs 0 (by omega)
  have last := pure_pairs (n-2) (by omega)
  simp only [final_cell,final_scan] at last
  rcases first with nine | eighteen
  · left
    have ending : A n=9 ∧ H (n+1)=0 := by
      rcases last with last_nine | last_eighteen
      · exact ⟨last_nine.2.2.1,last_nine.2.2.2.2⟩
      · have value : A (n-2)=9 := (uniform (n-2) (by omega)).trans nine.1
        omega
    refine ⟨?_,nine.2.2.2.1,ending.2⟩
    intro i hi
    by_cases hinterior : i<n
    · exact (uniform i hinterior).trans nine.1
    · have heq : i=n := by omega
      simpa only [heq] using ending.1
  · right
    have ending : A n=18 := by
      rcases last with last_nine | last_eighteen
      · have value : A (n-2)=18 := (uniform (n-2) (by omega)).trans eighteen.1
        omega
      · exact last_eighteen.2.2
    intro i hi
    by_cases hinterior : i<n
    · exact (uniform i hinterior).trans eighteen.1
    · have heq : i=n := by omega
      simpa only [heq] using ending

private theorem actual_odd_seven_interval_pairs
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    ∀ i, i+1<n →
      (cell (fullRow k R 7) (8+r+1+i)=9 ∧
       cell (fullRow k R 7) (8+r+1+(i+1))=9 ∧
       lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1+i)=0 ∧
       highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+(i+2))=0) ∨
      (cell (fullRow k R 7) (8+r+1+i)=18 ∧
       cell (fullRow k R 7) (8+r+1+(i+1))=18 ∧
       lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1+i)=1 ∧
       highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+(i+2))=1) := by
  intro i hi
  have pair : cell (fullRow k R 8) (8+(r+i))=18 ∧
      cell (fullRow k R 8) (8+(r+i)+1)=18 := by
    constructor
    · simpa only [Nat.add_assoc] using hrun i (by omega)
    · simpa only [Nat.add_assoc] using hrun (i+1) hi
  have pullback := returning_phase_eight_eighteen_pair_predecessor
    k R hk h (r+i) (by omega) pair
  have index0 : 8+(r+i)+1=8+r+1+i := by omega
  have index1 : 8+(r+i)+2=8+r+1+(i+1) := by omega
  have index2 : 8+(r+i)+3=8+r+1+(i+2) := by omega
  simpa only [index0,index1,index2] using pullback

/-- A supplied actual phase-eight eighteen interval of length at least two
has one uniform phase-seven predecessor branch. Pair choices cannot change
at a shared actual coefficient. The crop offset and both actual outer
scans are retained. -/
theorem returning_phase_eight_eighteen_interval_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 2<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    ((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9) ∧
     lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∨
    ((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=18) ∧
     lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧
     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=1) := by
  exact odd_interval_overlap
    (fun i => cell (fullRow k R 7) (8+r+1+i))
    (fun i => lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1+i))
    (fun i => highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+i))
    n hn (actual_odd_seven_interval_pairs k R hk h r n hmargin hrun)

/-- A supplied eighteen interval of length at least three has a correlated
two-edge profile. The phase-seven nine branch obeys the actual phase-six
balance at every adjacent pair. In the eighteen branch, overlap eliminates
the isolated middle-eight triple, so the phase-six interval of length n+1
is uniformly nine or uniformly eighteen. No interval occurrence is asserted. -/
theorem returning_phase_eight_eighteen_interval_two_edge_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18) :
    (((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9) ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∧
     (∀ i, i+1<n →
       cell (fullRow k R 6) (8+r+i)+
           9*highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i+2)=
         cell (fullRow k R 6) (8+r+i+2)+
           9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1))) ∨
    (((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=18) ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=1 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=1) ∧
     (((∀ i, i<=n → cell (fullRow k R 6) (8+r+i)=9) ∧
       lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r)=0 ∧
       highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+(n+1))=0) ∨
      (∀ i, i<=n → cell (fullRow k R 6) (8+r+i)=18))) := by
  have odd_pairs := actual_odd_seven_interval_pairs k R hk h r n hmargin hrun
  rcases returning_phase_eight_eighteen_interval_predecessor
    k R hk h r n (by omega) hmargin hrun with nine | eighteen
  · left
    refine ⟨nine,?_⟩
    intro i hi
    have index0 : 8+(r+i)+1=8+r+1+i := by omega
    have index1 : 8+(r+i)+2=8+r+1+(i+1) := by omega
    have index2 : 8+(r+i)+3=8+r+1+(i+2) := by omega
    rcases odd_pairs i hi with pair_nine | pair_eighteen
    · have pair : cell (fullRow k R 7) (8+(r+i)+1)=9 ∧
          cell (fullRow k R 7) (8+(r+i)+2)=9 := by
        constructor
        · simpa only [index0] using pair_nine.1
        · simpa only [index1] using pair_nine.2.1
      have scans :
          lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+(r+i)+1)=0 ∧
          highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+(r+i)+3)=0 := by
        constructor
        · simpa only [index0] using pair_nine.2.2.1
        · simpa only [index2] using pair_nine.2.2.2
      have result := returning_phase_seven_nine_pair_balance
        k R hk h (r+i) (by omega) pair scans
      simpa only [Nat.add_assoc] using result
    · have value := nine.1 i (by omega)
      omega
  · right
    refine ⟨eighteen,?_⟩
    have fibers : ∀ i, i+1<n →
        (cell (fullRow k R 6) (8+r+i)=9 ∧
         cell (fullRow k R 6) (8+r+(i+1))=9 ∧
         cell (fullRow k R 6) (8+r+(i+2))=9 ∧
         lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i)=0 ∧
         highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+(i+3))=0) ∨
        (cell (fullRow k R 6) (8+r+i)=9 ∧
         cell (fullRow k R 6) (8+r+(i+1))=8 ∧
         cell (fullRow k R 6) (8+r+(i+2))=9 ∧
         lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i)=1 ∧
         highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+(i+3))=1) ∨
        (cell (fullRow k R 6) (8+r+i)=18 ∧
         cell (fullRow k R 6) (8+r+(i+1))=18 ∧
         cell (fullRow k R 6) (8+r+(i+2))=18) := by
      intro i hi
      have pair : cell (fullRow k R 8) (8+(r+i))=18 ∧
          cell (fullRow k R 8) (8+(r+i)+1)=18 := by
        constructor
        · simpa only [Nat.add_assoc] using hrun i (by omega)
        · simpa only [Nat.add_assoc] using hrun (i+1) hi
      have result := returning_phase_eight_eighteen_pair_two_edge_predecessor
        k R hk h (r+i) (by omega) pair
      rcases result with pair_nine | pair_eighteen
      · have index0 : 8+(r+i)+1=8+r+1+i := by omega
        have value : cell (fullRow k R 7) (8+(r+i)+1)=18 := by
          simpa only [index0] using eighteen.1 i (by omega)
        omega
      · simpa only [Nat.add_assoc] using pair_eighteen.2
    exact even_interval_overlap
      (fun i => cell (fullRow k R 6) (8+r+i))
      (fun i => lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i))
      (fun i => highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i))
      n hn fibers

#print axioms returning_phase_eight_eighteen_interval_predecessor
#print axioms returning_phase_eight_eighteen_interval_two_edge_profile

private theorem balance_mod_nine (a b l h : Nat)
    (balance : a+9*h=b+9*l) : a%9=b%9 := by
  omega

private theorem interval_stride_mod_nine
    (A : Nat → Nat) (n : Nat)
    (step : ∀ i, i+1<n → A i%9=A (i+2)%9) :
    ∀ start count, start+2*count<=n → A (start+2*count)%9=A start%9 := by
  intro start count
  induction count with
  | zero =>
      intro _
      rfl
  | succ count ih =>
      intro hbound
      have hi : start+2*count+1<n := by omega
      have adjacent := step (start+2*count) hi
      have end_index : start+2*Nat.succ count=start+2*count+2 := by omega
      have back : A (start+2*Nat.succ count)%9=A (start+2*count)%9 := by
        simpa only [end_index] using adjacent.symm
      exact back.trans (ih (by omega))

/-- In the explicitly observed nine predecessor branch, each of the two
spatial offset classes has one residue modulo nine. The low and high
boundary scans remain actual. Offset is a spatial index, not a selected
temporal parity, and the conclusion does not assert constant coefficients. -/
theorem returning_phase_eight_eighteen_interval_nine_residue
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9) :
    (lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
     highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∧
    (∀ offset count, offset<=1 → offset+2*count<=n →
      cell (fullRow k R 6) (8+r+(offset+2*count))%9=
        cell (fullRow k R 6) (8+r+offset)%9) := by
  rcases returning_phase_eight_eighteen_interval_two_edge_profile
    k R hk h r n hn hmargin hrun with nine | eighteen
  · refine ⟨nine.1.2,?_⟩
    intro offset count _hoffset hbound
    have step : ∀ i, i+1<n →
        cell (fullRow k R 6) (8+r+i)%9=
          cell (fullRow k R 6) (8+r+(i+2))%9 := by
      intro i hi
      have equation := nine.2 i hi
      have residue := balance_mod_nine _ _ _ _ equation
      simpa only [Nat.add_assoc] using residue
    exact interval_stride_mod_nine
      (fun i => cell (fullRow k R 6) (8+r+i)) n step offset count hbound
  · have value : cell (fullRow k R 7) (8+r+1)=18 := by
      simpa only [Nat.add_zero] using eighteen.1.1 0 (by omega)
    omega

#print axioms returning_phase_eight_eighteen_interval_nine_residue

#print axioms returning_phase_seven_nine_pair_balance
#print axioms returning_phase_eight_eighteen_pair_balanced_predecessor

end NeutralNineCap.EightBulkEvenNineBalance
