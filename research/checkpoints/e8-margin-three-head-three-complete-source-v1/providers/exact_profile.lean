import P196.NeutralNineCap.EightBulkEighteenIntervalPullback

/-!
SOURCE ONLY, UNCOMPILED.

This separate successor refines only the explicitly supplied phase-seven
nine branch of a same-return phase-eight eighteen interval. The frozen
Adjacent18, NineScan, and Interval modules are unchanged pending providers.

The actual low exit after every phase-six source coefficient equals the
actual reverse exit including that coefficient. Removing nine times this
common bit gives exact alternating complements d and 9-d, with d<=9.
Coefficients themselves need not be spatially two-periodic. The two final
local results explain this distinction without constructing an Accept or
a positive return. No interval occurrence or global exclusion is supplied.
-/
namespace NeutralNineCap.EightBulkNineIntervalExactProfile

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkOddEighteenPredecessor
open NeutralNineCap.EightBulkEighteenIntervalPullback

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem balanced_pair_exits
    (a b c l h p q r s : Nat)
    (_ha : a<=18) (_hb : b<=18) (_hc : c<=18)
    (_hl : l<=1) (_hh : h<=1)
    (_lo0 : p=(a+l)/10) (_lo1 : r=(b+p)/10)
    (_hi1 : q=(b+s)/10) (_hi2 : s=(c+h)/10)
    (_e0 : (b+p)%10+(a+q)%10=9)
    (_e1 : (c+r)%10+(b+s)%10=9)
    (_balance : a+9*s=c+9*p) :
    q=r ∧ (a+q)/10=p ∧ (c+r)/10=s := by
  have hp : p=0 ∨ p=1 := by omega
  have hs : s=0 ∨ s=1 := by omega
  have hq : q=0 ∨ q=1 := by omega
  by_cases hb9 : b=9
  · subst b
    rcases hp with hp | hp <;> rcases hs with hs | hs <;> omega
  · have qr : q=r := by omega
    refine ⟨qr,?_,?_⟩
    · rcases hp with hp | hp <;> rcases hq with hq | hq <;> omega
    · rcases hs with hs | hs <;> rcases hq with hq | hq <;> omega

private theorem normalized_coefficient
    (a l c : Nat) (_ha : a<=18) (_hl : l<=1)
    (_hc : c=(a+l)/10) :
    9*c<=a ∧ a-9*c<=9 ∧ a=(a-9*c)+9*c := by
  have bit : c=0 ∨ c=1 := by omega
  rcases bit with bit | bit <;> omega

private theorem complement_alternation
    (F : Nat → Nat) (n : Nat)
    (bound : ∀ i, i<=n → F i<=9)
    (step : ∀ i, i<n → F i+F (i+1)=9) :
    ∀ i, i<=n → F i=(if i%2=0 then F 0 else 9-F 0) := by
  intro i
  induction i with
  | zero =>
      intro _
      simp only [Nat.zero_mod,ite_true]
  | succ i ih =>
      intro hi
      have previous := ih (by omega)
      have equation := step i (by omega)
      have first_bound := bound 0 (by omega)
      by_cases even : i%2=0
      · have odd : ¬(i+1)%2=0 := by omega
        simp only [if_pos even] at previous
        simp only [show Nat.succ i=i+1 from rfl,if_neg odd]
        omega
      · have next_even : (i+1)%2=0 := by omega
        simp only [if_neg even] at previous
        simp only [show Nat.succ i=i+1 from rfl,if_pos next_even]
        omega

private theorem interval_exact_profile
    (A L H : Nat → Nat) (n : Nat) (hn : 2<=n)
    (abound : ∀ i, i<=n → A i<=18)
    (lbound : ∀ i, L i<=1) (hbound : ∀ i, H i<=1)
    (low : ∀ i, i<=n → L (i+1)=(A i+L i)/10)
    (high : ∀ i, i<=n → H i=(A i+H (i+1))/10)
    (row : ∀ i, i<n →
      (A (i+1)+L (i+1))%10+(A i+H (i+1))%10=9)
    (balance : ∀ i, i+1<n → A i+9*H (i+2)=A (i+2)+9*L (i+1)) :
    ∃ d, d<=9 ∧
      ∀ i, i<=n →
        H i=L (i+1) ∧
        A i=(if i%2=0 then d else 9-d)+9*L (i+1) ∧
        (A i=9 → L i=L (i+1) ∧ H (i+1)=L (i+1)) := by
  have triples : ∀ i, i+1<n →
      H i=L (i+1) ∧ H (i+1)=L (i+2) ∧ H (i+2)=L (i+3) := by
    intro i hi
    have lo0 := low i (by omega)
    have lo1 : L (i+2)=(A (i+1)+L (i+1))/10 := by
      simpa only [Nat.add_assoc] using low (i+1) (by omega)
    have lo2 : L (i+3)=(A (i+2)+L (i+2))/10 := by
      simpa only [Nat.add_assoc] using low (i+2) (by omega)
    have hi0 := high i (by omega)
    have hi1 : H (i+1)=(A (i+1)+H (i+2))/10 := by
      simpa only [Nat.add_assoc] using high (i+1) (by omega)
    have hi2 : H (i+2)=(A (i+2)+H (i+3))/10 := by
      simpa only [Nat.add_assoc] using high (i+2) (by omega)
    have row1 :
        (A (i+2)+L (i+2))%10+(A (i+1)+H (i+2))%10=9 := by
      simpa only [Nat.add_assoc] using row (i+1) hi
    have result := balanced_pair_exits
      (A i) (A (i+1)) (A (i+2)) (L i) (H (i+3))
      (L (i+1)) (H (i+1)) (L (i+2)) (H (i+2))
      (abound i (by omega)) (abound (i+1) (by omega))
      (abound (i+2) (by omega)) (lbound i) (hbound (i+3))
      lo0 lo1 hi1 hi2 (row i (by omega)) row1 (balance i hi)
    exact ⟨hi0.trans result.2.1,result.1,result.2.2.symm.trans lo2.symm⟩
  have sync : ∀ i, i<=n → H i=L (i+1) := by
    intro i hi
    by_cases hzero : i=0
    · subst i
      exact (triples 0 (by omega)).1
    · by_cases hend : i=n
      · subst i
        have final := (triples (n-2) (by omega)).2.2
        have index0 : n-2+2=n := by omega
        have index1 : n-2+3=n+1 := by omega
        simpa only [index0,index1] using final
      · have middle := (triples (i-1) (by omega)).2.1
        have index0 : i-1+1=i := by omega
        have index1 : i-1+2=i+1 := by omega
        simpa only [index0,index1] using middle
  let F : Nat → Nat := fun i => A i-9*L (i+1)
  have normalized : ∀ i, i<=n → F i<=9 ∧ A i=F i+9*L (i+1) := by
    intro i hi
    have fact := normalized_coefficient (A i) (L i) (L (i+1))
      (abound i hi) (lbound i) (low i hi)
    exact ⟨fact.2.1,fact.2.2⟩
  have complement : ∀ i, i<n → F i+F (i+1)=9 := by
    intro i hi
    have output := row i hi
    have lo : L (i+2)=(A (i+1)+L (i+1))/10 := by
      simpa only [Nat.add_assoc] using low (i+1) (by omega)
    have hi0 := high i (by omega)
    have sync0 := sync i (by omega)
    have sync1 : H (i+1)=L (i+2) := by
      simpa only [Nat.add_assoc] using sync (i+1) (by omega)
    have norm0 := (normalized i (by omega)).2
    have norm1 : A (i+1)=F (i+1)+9*L (i+2) := by
      simpa only [Nat.add_assoc] using (normalized (i+1) (by omega)).2
    omega
  have alternating := complement_alternation F n
    (fun i hi => (normalized i hi).1) complement
  refine ⟨F 0,(normalized 0 (by omega)).1,?_⟩
  intro i hi
  refine ⟨sync i hi,?_,?_⟩
  · rw [(normalized i hi).2,alternating i hi]
  · intro nine
    have lo := low i hi
    have rev := high i hi
    have equal := sync i hi
    have before := lbound i
    have after := hbound (i+1)
    omega

/-- This attachment uses only actual phase-six scans and the same-return
pair balances already supplied by the pending NineScan/Interval chain. -/
private theorem actual_nine_interval_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 2<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9)
    (balance : ∀ i, i+1<n →
      cell (fullRow k R 6) (8+r+i)+
        9*highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i+2)=
      cell (fullRow k R 6) (8+r+i+2)+
        9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1)) :
    ∃ d, d<=9 ∧
      ∀ i, i<=n →
        highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i)=
          lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1) ∧
        cell (fullRow k R 6) (8+r+i)=
          (if i%2=0 then d else 9-d)+
            9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1) ∧
        (cell (fullRow k R 6) (8+r+i)=9 →
          lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i)=
            lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1) ∧
          highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i+1)=
            lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1)) := by
  have edge6 : Accept (rightFrameAt 6) (fullRow k R 6) (fullRow k R 7) :=
    existingEighteenEdge k R hk h 6
  have hlen (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have hw : (word u).length=8 := (existingEighteenPorts u).1
    have hr := existingEighteenWidth k R hk h u
    simp only [fullRow,List.length_append,hw,hr]
  let A := fun i => cell (fullRow k R 6) (8+r+i)
  let L := fun i => lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i)
  let H := fun i => highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i)
  have low : ∀ i, i<=n → L (i+1)=(A i+L i)/10 := by
    intro i hi
    have step := existingEighteenLowSucc
      (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i)
      (by rw [hlen] <;> omega)
    simpa only [A,L,Nat.add_assoc] using step
  have high : ∀ i, i<=n → H i=(A i+H (i+1))/10 := by
    intro i hi
    have step := existingEighteenHighSucc
      (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i)
      (by rw [hlen] <;> omega)
    simpa only [A,H,Nat.add_assoc] using step
  have row : ∀ i, i<n →
      (A (i+1)+L (i+1))%10+(A i+H (i+1))%10=9 := by
    intro i hi
    have crop : (rightFrameAt 6).targetLeft.length=0 := rfl
    have step := right_cap_interior_step 6 (8+r+i+1)
      (fullRow k R 6) (fullRow k R 7) edge6 (by omega)
      (by rw [hlen] <;> omega) (by rw [crop] <;> omega)
      (by rw [crop,Nat.sub_zero,hlen] <;> omega)
    rw [if_pos (show 6%2=0 from rfl)] at step
    have before : 8+r+i+1-1=8+r+i := by omega
    rw [crop,Nat.sub_zero,before] at step
    have target : cell (fullRow k R 7) (8+r+i+1)=9 := by
      have index : 8+r+1+i=8+r+i+1 := by omega
      simpa only [index] using hrun i hi
    have output :
        cell (fullRow k R 7) (8+r+i+1)=
          (A (i+1)+L (i+1))%10+(A i+H (i+1))%10 := by
      simpa only [A,L,H,cell,Nat.add_assoc] using step
    exact output.symm.trans target
  have balanced : ∀ i, i+1<n → A i+9*H (i+2)=A (i+2)+9*L (i+1) := by
    intro i hi
    simpa only [A,L,H,Nat.add_assoc] using balance i hi
  have result := interval_exact_profile A L H n hn
    (fun i _hi => existingEighteenCellBound _ edge6.1 (8+r+i))
    (fun i => existingEighteenLowBound _ edge6.1 _ (8+r+i) (low_in_le 6))
    (fun i => existingEighteenHighBound _ edge6.1 _ (8+r+i)
      (existingEighteenFrameHigh 6))
    low high row balanced
  simpa only [A,L,H,Nat.add_assoc] using result

/-- Exact classification of the explicitly observed nine branch. The
returned bits are the actual scans, not new independently chosen inputs.
The supplied eighteen interval and strict margin are retained. -/
theorem returning_phase_eight_eighteen_interval_nine_exact_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9) :
    ((∀ i, i<n → cell (fullRow k R 7) (8+r+1+i)=9) ∧
      lowAt (fullRow k R 7) (rightFrameAt 7).lowIn (8+r+1)=0 ∧
      highAt (fullRow k R 7) (rightFrameAt 7).highIn (8+r+1+n)=0) ∧
    (∃ d, d<=9 ∧
      ∀ i, i<=n →
        highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i)=
          lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1) ∧
        cell (fullRow k R 6) (8+r+i)=
          (if i%2=0 then d else 9-d)+
            9*lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1) ∧
        (cell (fullRow k R 6) (8+r+i)=9 →
          lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i)=
            lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1) ∧
          highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i+1)=
            lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1))) := by
  rcases returning_phase_eight_eighteen_interval_two_edge_profile
    k R hk h r n hn hmargin hrun with nine | eighteen
  · exact ⟨nine.1,actual_nine_interval_profile
      k R hk h r n (by omega) hmargin nine.1.1 nine.2⟩
  · have value : cell (fullRow k R 7) (8+r+1)=18 := by
      simpa only [Nat.add_zero] using eighteen.1.1 0 (by omega)
    omega

/-- The nine predecessor branch cannot contain an adjacent equal pair
in its phase-six source interval. This is conditional on the same
supplied phase-eight interval and observed phase-seven nine branch. -/
theorem returning_phase_eight_eighteen_interval_nine_no_equal_neighbors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (r n : Nat) (hn : 3<=n) (hmargin : r+n<(R 0).length)
    (hrun : ∀ i, i<n → cell (fullRow k R 8) (8+r+i)=18)
    (hnine : cell (fullRow k R 7) (8+r+1)=9) :
    ∀ i, i<n →
      cell (fullRow k R 6) (8+r+i)≠
        cell (fullRow k R 6) (8+r+(i+1)) := by
  have result := returning_phase_eight_eighteen_interval_nine_exact_profile
    k R hk h r n hn hmargin hrun hnine
  rcases result.2 with ⟨d,hd,profile⟩
  intro i hi equal
  have first := profile i (by omega)
  have next := profile (i+1) (by omega)
  have edge6 : Accept (rightFrameAt 6) (fullRow k R 6) (fullRow k R 7) :=
    existingEighteenEdge k R hk h 6
  have ub := existingEighteenLowBound (fullRow k R 6) edge6.1
    (rightFrameAt 6).lowIn (8+r+i+1) (low_in_le 6)
  have vb := existingEighteenLowBound (fullRow k R 6) edge6.1
    (rightFrameAt 6).lowIn (8+r+(i+1)+1) (low_in_le 6)
  have sum :
      cell (fullRow k R 6) (8+r+i)+
        cell (fullRow k R 6) (8+r+(i+1))=
      9+9*(lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+i+1)+
        lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+(i+1)+1)) := by
    have e0 := first.2.1
    have e1 := next.2.1
    by_cases even : i%2=0
    · have odd : ¬(i+1)%2=0 := by omega
      simp only [if_pos even] at e0
      simp only [if_neg odd] at e1
      omega
    · have next_even : (i+1)%2=0 := by omega
      simp only [if_neg even] at e0
      simp only [if_pos next_even] at e1
      omega
  have nine : cell (fullRow k R 6) (8+r+i)=9 := by omega
  have transparent := first.2.2 nine
  have index : 8+r+(i+1)=8+r+i+1 := by omega
  have next_exit :
      highAt (fullRow k R 6) (rightFrameAt 6).highIn (8+r+i+1)=
        lowAt (fullRow k R 6) (rightFrameAt 6).lowIn (8+r+(i+1)+1) := by
    simpa only [index] using next.1
  omega

/-- For an interior normalized value 1<=d<=8, either bit lift of each
coefficient is locally possible. This is a scalar identity for arbitrary
binary l,h,u,v, not an actual return or an Accept witness. -/
theorem complementary_lift_pair
    (d u v l h : Nat) (_hd0 : 1<=d) (_hd1 : d<=8)
    (_hu : u<=1) (_hv : v<=1) (_hl : l<=1) (_hh : h<=1) :
    let a := d+9*u
    let b := (9-d)+9*v
    a<=18 ∧ b<=18 ∧
    (a+l)/10=u ∧ (b+h)/10=v ∧
    (b+u)/10=v ∧ (a+v)/10=u ∧
    (b+u)%10+(a+v)%10=9 := by
  dsimp only
  have ub : u=0 ∨ u=1 := by omega
  have vb : v=0 ∨ v=1 := by omega
  rcases ub with ub | ub <;> rcases vb with vb | vb <;> omega

/-- Concrete local counterexample to coefficient two-periodicity.
All five interior even-edge equations use the actual scans of one finite
source list. The target has three consecutive nines with outside scans
zero; the source has unequal coefficients in both stride-two classes.
The source head is zero and its reverse inlet is one. This deliberately
does not claim an E8 fixed-bulk row, Accept, or returning history. -/
theorem nonuniform_zero_scan_nine_strip :
    let Q : List Nat := [0,4,5,13,14,0]
    let Z : List Nat := [1,4,9,9,9,5]
    (∀ i : Fin 5,
      cell Z (i.val+1)=
        (cell Q (i.val+1)+lowAt Q 0 (i.val+1))%10+
        (cell Q i.val+highAt Q 1 (i.val+1))%10) ∧
    (∀ i : Fin 3, cell Z (i.val+2)=9) ∧
    lowAt Z 0 2=0 ∧ highAt Z 0 5=0 ∧
    cell Q 0=0 ∧ highAt Q 1 6=1 ∧
    cell Q 1≠cell Q 3 ∧ cell Q 2≠cell Q 4 := by
  decide

#print axioms returning_phase_eight_eighteen_interval_nine_exact_profile
#print axioms returning_phase_eight_eighteen_interval_nine_no_equal_neighbors
#print axioms complementary_lift_pair
#print axioms nonuniform_zero_scan_nine_strip

end NeutralNineCap.EightBulkNineIntervalExactProfile
