import P196.Periodic.Bulk.PeriodicCarry.Fields
import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Local

/-! The complete anchored bulk map and its actual finite/ordinary bridge.
The overflow flag in the ordinary endpoint is the computed final carry. -/

namespace PaperPeriodicCarry

open Agent109 PaperRunRewrite PaperIsolatedInterfaces

def bulk (p : Nat) (q : Row) (d : Bool) (i : Int) : Nat :=
  g (q i) (left p q i)+g (q (i-offset d)) (right p q (i-offset d))

theorem bulk_periodic (p : Nat) (q : Row) (h : Periodic p q) (d : Bool) :
    Periodic p (bulk p q d) := by
  intro i
  rw [bulk,bulk,h,left_periodic p q h,
    show i+(p:Int)-offset d=(i-offset d)+(p:Int) by omega,
    h,right_periodic p q h]

theorem bulk_bounded (p : Nat) (q : Row) (d : Bool) (i : Int) : bulk p q d i≤18 := by
  unfold bulk g
  omega

theorem actual_local_bulk (u : Profile) (p : Nat) (hp : 0<p) (q : Row)
    (hq : ∀ i,q i≤18) (hr : ResetEvery p q) (d : Bool) (lo hi i : Int)
    (hmatch : ∀ j,lo≤j → j<hi → u.row j=q j)
    (hli : lo+(p:Int)≤i) (hih : i+(p:Int)<hi) :
    (u.update d).row i=bulk p q d i := by
  have hd : offset d=0 ∨ offset d=1 := by cases d <;> simp [offset]
  have hl:=local_left p q u.row u.left hq hr u.left_spec i
    (fun j hj0 hj1=>hmatch j (by omega) (by omega))
  have hh:=local_right p q u.row u.right hq hr u.right_spec (i-offset d)
    (fun j hj0 hj1=>hmatch j (by omega) (by omega))
  change updateRow d u i=bulk p q d i
  rw [updateRow,bulk,hmatch i (by omega) (by omega),
    hmatch (i-offset d) (by omega) (by omega),hl,hh]

theorem finite_periodic_step (W : Word) (hW : Bounded W) (hsym : W.reverse=W)
    (p : Nat) (hp : 0<p) (w : Nat→Nat)
    (hw : ∀ j,j<p → w j≤18) (hn : ∃ j,j<p ∧ w j≠9)
    (d : Bool) (hclock : (norm W 0).2=if d then 1 else 0) (lo hi i : Int)
    (hmatch : ∀ j,lo≤j → j<hi → extend W j=row p w j)
    (hli : lo+(p:Int)≤i) (hih : i+(p:Int)<hi) :
    extend (stepWord W) i=bulk p (row p w) d i := by
  rw [←actual_finite_step W hW hsym d hclock]
  exact actual_local_bulk (finiteProfile W hW) p hp _ (row_bounded p hp w hw)
    (row_resets p hp w hn) d lo hi i hmatch hli hih

theorem ordinary_periodic_step (n p : Nat) (hp : 0<p) (w : Nat→Nat)
    (hw : ∀ j,j<p → w j≤18) (hn : ∃ j,j<p ∧ w j≠9) (lo hi i : Int)
    (hmatch : ∀ j,lo≤j → j<hi → (ordinaryProfile n).row j=row p w j)
    (hli : lo+(p:Int)≤i) (hih : i+(p:Int)<hi) :
    (ordinaryProfile (Lychrel196.step n)).row i=bulk p (row p w) (clock n) i := by
  rw [←PaperIsolatedInterfaces.ordinary_step]
  exact actual_local_bulk (ordinaryProfile n) p hp _ (row_bounded p hp w hw)
    (row_resets p hp w hn) (clock n) lo hi i hmatch hli hih

theorem neutral_band_step (u : Profile) (d : Bool) (lo hi i : Int)
    (h : ∀ j,lo≤j → j<hi → u.row j=9)
    (hli : lo+1≤i) (hih : i<hi) :
    (u.update d).row i=18-9*(u.left lo+u.right (hi-1)) := by
  have hd : offset d=0 ∨ offset d=1 := by cases d <;> simp [offset]
  change updateRow d u i=_
  rw [updateRow,h i (by omega) (by omega),h (i-offset d) (by omega) (by omega),
    PaperPeriodTwoBound.neutral_left u lo hi i h (by omega) (by omega),
    PaperPeriodTwoBound.neutral_right u lo hi (i-offset d) h (by omega) (by omega)]
  exact neutral_sum _ _ (u.left_spec.1 _) (u.right_spec.1 _)

theorem ordinary_neutral_step (n : Nat) (lo hi i : Int)
    (h : ∀ j,lo≤j → j<hi → (ordinaryProfile n).row j=9)
    (hli : lo+1≤i) (hih : i<hi) :
    (ordinaryProfile (Lychrel196.step n)).row i=
      18-9*((ordinaryProfile n).left lo+(ordinaryProfile n).right (hi-1)) := by
  rw [←PaperIsolatedInterfaces.ordinary_step]
  exact neutral_band_step _ _ lo hi i h hli hih

theorem neutral_four_cases :
    (18-9*(0+0):Nat)=18 ∧ (18-9*(0+1):Nat)=9 ∧
    (18-9*(1+0):Nat)=9 ∧ (18-9*(1+1):Nat)=0 := by decide

end PaperPeriodicCarry
