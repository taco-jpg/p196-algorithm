import P196.Foundations.LychrelDigitSums
import P196.Core.OuterCharge

/-! An exact local reset adapter for the original physical row.
Two consecutive 6/12 coefficients beyond a prefix determine both
reverse-scan boundary values. The remaining center is unrestricted.
The result identifies one original Charge.step, including its trim;
it does not assume or prove persistent bands or bounded future caps. -/
namespace NeutralNineCap.ActualLocalResetCap
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent3
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

/-- The actual coefficients on [a,a+n), in increasing index order. -/
def rowSlice (q : Nat→Nat) : Nat→Nat→List Nat
  | _,0 => []
  | a,n+1 => q a :: rowSlice q (a+1) n

private theorem rowSlice_snoc (q : Nat→Nat) (a n : Nat) :
    rowSlice q a (n+1)=rowSlice q a n ++ [q (a+n)] := by
  induction n generalizing a with
  | zero => simp [rowSlice]
  | succ n ih =>
    change q a :: rowSlice q (a+1) (n+1)=
      (q a :: rowSlice q (a+1) n) ++ [q (a+(n+1))]
    rw [ih (a+1)]
    simp only [List.cons_append,show (a+1)+n=a+(n+1) by omega]

private theorem rowSlice_congr (q r : Nat→Nat) (a n : Nat)
    (h : ∀ i,a≤i→i<a+n→q i=r i) :
    rowSlice q a n=rowSlice r a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change q a :: rowSlice q (a+1) n = r a :: rowSlice r (a+1) n
    apply congrArg2 List.cons
    · exact h a (by omega) (by omega)
    · apply ih
      intro i hi hj
      exact h i (by omega) (by omega)

private theorem rowSlice_zip (q r : Nat→Nat) (a n : Nat) :
    List.zipWith (fun x y=>x+y) (rowSlice q a n) (rowSlice r a n)=
      rowSlice (fun i=>q i+r i) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (q a+r a) ::
        List.zipWith (fun x y=>x+y) (rowSlice q (a+1) n) (rowSlice r (a+1) n)=
      (q a+r a) :: rowSlice (fun i=>q i+r i) (a+1) n
    exact congrArg (List.cons (q a+r a)) (ih (a+1))

/-- The original list normalizer reads the actual forward carry scan. -/
private theorem normalize_forward (q : Nat→Nat) (a n : Nat) :
    Charge.normalize (rowSlice q a n) (carry q a)=
      (rowSlice (output q) a n,carry q (a+n)) := by
  induction n generalizing a with
  | zero => simp [rowSlice,Charge.normalize]
  | succ n ih =>
    change
      (output q a ::
        (Charge.normalize (rowSlice q (a+1) n) (carry q (a+1))).1,
        (Charge.normalize (rowSlice q (a+1) n) (carry q (a+1))).2)=
      (output q a :: rowSlice (output q) (a+1) n,carry q (a+(n+1)))
    rw [ih (a+1)]
    simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

private def backDigit (q : Nat→Nat) (L i : Nat) : Nat :=
  (q i+carry q (L-1-i))%10

/-- Reversing the selected prefix follows the original reflected scan.
Its inlet is the actual carry at L-n, not the global overflow. -/
private theorem normalize_reverse (q : Nat→Nat) (L n : Nat)
    (hn : n≤L) (hs : ∀ i,i<L→q i=q (L-1-i)) :
    Charge.normalize (rowSlice q 0 n).reverse (carry q (L-n))=
      ((rowSlice (backDigit q L) 0 n).reverse,carry q L) := by
  revert hn
  induction n with
  | zero =>
    intro _
    simp [rowSlice,Charge.normalize]
  | succ n ih =>
    intro hn
    have hi : n<L := by omega
    have hsub : L-(n+1)=L-1-n := by omega
    have hsuc : (q n+carry q (L-(n+1)))/10=carry q (L-n) := by
      rw [hsub]
      exact (folded_carry_transition q L n hi hs).2.symm
    have hrec:=ih (by omega)
    rw [rowSlice_snoc q 0 n,rowSlice_snoc (backDigit q L) 0 n]
    simp only [Nat.zero_add,List.reverse_append]
    change
      ((q n+carry q (L-(n+1)))%10 ::
        (Charge.normalize (rowSlice q 0 n).reverse
          ((q n+carry q (L-(n+1)))/10)).1,
        (Charge.normalize (rowSlice q 0 n).reverse
          ((q n+carry q (L-(n+1)))/10)).2)=
      (backDigit q L n :: (rowSlice (backDigit q L) 0 n).reverse,carry q L)
    rw [hsuc,hrec]
    simp only [backDigit,hsub]

private theorem reverse_reset (L : Nat) (q : Nat→Nat)
    (hAd : Admissible L q) (k c : Nat) (hk : k<L)
    (hc : c=6 ∨ c=12) (hq : q k=c) :
    carry q (L-k)=c/10 := by
  have hb:=carry_bounded q L hAd.2.2.1 (L-1-k) (by omega)
  have he:=(folded_carry_transition q L k hk hAd.2.2.2.1).2
  rw [hq] at he
  rcases hc with rfl | rfl <;> omega

/-- One actual resetting coefficient identifies the original global
overflow with the reverse normalizer of the selected complete cap. -/
theorem actual_local_reset_clock (L : Nat) (q : Nat→Nat)
    (hAd : Admissible L q) (k c : Nat) (hk : k<L)
    (hc : c=6 ∨ c=12) (hq : q k=c) :
    (Charge.normalize (rowSlice q 0 k).reverse (if c<9 then 0 else 1)).2=
      carry q L := by
  have hbit : (if c<9 then 0 else 1)=c/10 := by
    rcases hc with rfl | rfl <;> rfl
  have hreset:=reverse_reset L q hAd k c hk hc hq
  have hr:=normalize_reverse q L k (by omega) hAd.2.2.2.1
  rw [hreset] at hr
  simpa only [hbit] using congrArg Prod.snd hr

private theorem delayed_reverse_prefix (q : Nat→Nat) (L k : Nat)
    (hk : k<L) (hs : ∀ i,i<L→q i=q (L-1-i))
    (hg : carry q L=1) :
    rowSlice (fun i=>extended q L (L-i)) 0 (k+1)=
      1 :: rowSlice (backDigit q L) 0 k := by
  revert hk
  induction k with
  | zero =>
    intro _
    simp [rowSlice,extended,hg]
  | succ k ih =>
    intro hk
    have hd : extended q L (L-(k+1))=backDigit q L k :=
      folded_delay_update q L k (by omega) hs
    rw [rowSlice_snoc (fun i=>extended q L (L-i)) 0 (k+1)]
    rw [ih (by omega)]
    rw [rowSlice_snoc (backDigit q L) 0 k]
    simp only [Nat.zero_add,hd,List.cons_append]

/-- Two consecutive local resetting coefficients give the exact next
cap. The original output prefix has k+1 cells; Charge.step then removes
only its trailing copies of the new bulk label. No representation of
the unrestricted interior or the opposite stock is assumed. -/
theorem actual_local_reset_cap_step (L : Nat) (q : Nat→Nat)
    (hAd : Admissible L q) (k c : Nat) (hk : k+1<L)
    (hc : c=6 ∨ c=12) (hfirst : q k=c) (hsecond : q (k+1)=c) :
    Charge.step c (rowSlice q 0 k)=
      (2*(c-9*(c/10)),
       Charge.trim (2*(c-9*(c/10))) (rowSlice (nextColumns q L) 0 (k+1))) := by
  have hbit : (if c<9 then 0 else 1)=c/10 := by
    rcases hc with rfl | rfl <;> rfl
  have hreset:=reverse_reset L q hAd k c (by omega) hc hfirst
  have hresetNext:=reverse_reset L q hAd (k+1) c hk hc hsecond
  have hback : carry q (L-1-k)=c/10 := by
    simpa only [show L-(k+1)=L-1-k by omega] using hresetNext
  have hlowBound:=carry_bounded q L hAd.2.2.1 k (by omega)
  have hglobalBound:=carry_bounded q L hAd.2.2.1 L (by omega)
  have hlow : output q k=c+carry q k-10*(c/10) := by
    simp only [output,hfirst]
    rcases hc with rfl | rfl <;> omega
  have hhigh : backDigit q L k=c-9*(c/10) := by
    simp only [backDigit,hfirst,hback]
    rcases hc with rfl | rfl <;> rfl
  have hl : Charge.normalize (rowSlice q 0 k) 0=
      (rowSlice (output q) 0 k,carry q k) := by
    simpa only [carry,Nat.zero_add] using normalize_forward q 0 k
  have hr : Charge.normalize (rowSlice q 0 k).reverse (c/10)=
      ((rowSlice (backDigit q L) 0 k).reverse,carry q L) := by
    simpa only [hreset] using normalize_reverse q L k (by omega) hAd.2.2.2.1
  have hlowList :
      rowSlice (output q) 0 k ++ [c+carry q k-10*(c/10)]=
        rowSlice (output q) 0 (k+1) := by
    rw [rowSlice_snoc]
    simp only [Nat.zero_add,hlow]
  have hhighList :
      rowSlice (backDigit q L) 0 k ++ [c-9*(c/10)]=
        rowSlice (backDigit q L) 0 (k+1) := by
    rw [rowSlice_snoc]
    simp only [Nat.zero_add,hhigh]
  have hrawFlat (hg : carry q L=0) :
      List.zipWith (fun x y=>x+y)
        (rowSlice (output q) 0 k ++ [c+carry q k-10*(c/10)])
        (rowSlice (backDigit q L) 0 k ++ [c-9*(c/10)])=
        rowSlice (nextColumns q L) 0 (k+1) := by
    rw [hlowList,hhighList,rowSlice_zip]
    symm
    apply rowSlice_congr
    intro i hi hj
    exact folded_emission_no_overflow q L i (by omega) hAd.2.2.2.1 hg
  have hrawGrow (hg : carry q L=1) :
      List.zipWith (fun x y=>x+y)
        (rowSlice (output q) 0 k ++ [c+carry q k-10*(c/10)])
        (1 :: rowSlice (backDigit q L) 0 k)=
        rowSlice (nextColumns q L) 0 (k+1) := by
    rw [hlowList,← delayed_reverse_prefix q L k (by omega) hAd.2.2.2.1 hg,
      rowSlice_zip]
    symm
    apply rowSlice_congr
    intro i hi hj
    exact folded_emission_overflow q L i (by omega) hg
  unfold Charge.step
  simp only [hbit,hl,hr,List.reverse_reverse]
  by_cases hg : carry q L=0
  · rw [if_neg (show carry q L≠1 by omega),hrawFlat hg]
  · have hg1 : carry q L=1 := by omega
    rw [if_pos hg1,hrawGrow hg1]

#print axioms actual_local_reset_clock
#print axioms actual_local_reset_cap_step
end NeutralNineCap.ActualLocalResetCap
