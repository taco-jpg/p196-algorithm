import P196.AffineReturnDynamics.PeriodicCarry.Windows

/-! Unique actual directional fields on a nonneutral periodic row.
No cyclic carry is supplied as a premise: one period of actual scanning
constructs it, and reset synchronization proves uniqueness. -/

namespace PaperPeriodicCarry

open Agent109 PaperRunRewrite PaperIsolatedInterfaces

def left (p : Nat) (q : Row) (i : Int) : Nat := scan q (i-(p:Int)) 0 p
def right (p : Nat) (q : Row) (i : Int) : Nat := left p (reflect q) (-i)

theorem left_spec (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) : LeftCarry q (left p q) := by
  refine ⟨fun i=>scan_bit q _ 0 p hq (by omega),?_⟩
  intro i
  have hh:=scan_head q (i-(p:Int)) 0 p
  rw [scan_succ,show i-(p:Int)+(p:Int)=i by omega] at hh
  have he:=scan_independent q (i+1-(p:Int)) p (f (q (i-(p:Int))) 0) 0 hq
    (f_bit _ _ (hq _) (by omega)) (by omega) (hr _)
  rw [show i-(p:Int)+1=i+1-(p:Int) by omega,he] at hh
  exact hh.symm

theorem right_spec (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) : RightCarry q (right p q) := by
  have hh:=reflect_left (reflect q) (left p (reflect q))
    (left_spec p (reflect q) (fun i=>hq (-i)) (reflected_resets p q hr))
  simpa only [reflect_twice] using hh

theorem left_unique (p : Nat) (q c : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (hc : LeftCarry q c) : c=left p q := by
  funext i
  have hh:=field_scan q c hc (i-(p:Int)) p
  rw [show i-(p:Int)+(p:Int)=i by omega] at hh
  rw [hh]
  exact scan_independent q _ p _ 0 hq (hc.1 _) (by omega) (hr _)

theorem right_unique (p : Nat) (q c : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (hc : RightCarry q c) : c=right p q := by
  have hh:=left_unique p (reflect q) (reflect c) (fun i=>hq (-i))
    (reflected_resets p q hr) (reflect_right q c hc)
  funext i
  have he:=congrFun hh (-i)
  simpa only [reflect,Int.neg_neg,right] using he

theorem left_periodic (p : Nat) (q : Row) (hp : Periodic p q) :
    Periodic p (left p q) := by
  intro i
  apply scan_congr
  intro j _
  have hh:=hp (i-(p:Int)+(j:Int))
  simpa only [show i-(p:Int)+(j:Int)+(p:Int)=i+(p:Int)-(p:Int)+(j:Int) by omega] using hh

theorem right_periodic (p : Nat) (q : Row) (hp : Periodic p q) :
    Periodic p (right p q) := by
  intro i
  have hh:=left_periodic p (reflect q) (reflected_periodic p q hp) (-i-(p:Int))
  simpa only [right,show -(i+(p:Int))= -i-(p:Int) by omega,
    show -i-(p:Int)+(p:Int)= -i by omega] using hh.symm

theorem local_left (p : Nat) (q u c : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (hc : LeftCarry u c) (i : Int)
    (hmatch : ∀ j,i-(p:Int)≤j → j<i → u j=q j) : c i=left p q i := by
  have hh:=field_scan u c hc (i-(p:Int)) p
  rw [show i-(p:Int)+(p:Int)=i by omega] at hh
  rw [hh,scan_congr u q _ _ _ p (by intro j hj; exact hmatch _ (by omega) (by omega))]
  exact scan_independent q _ p _ 0 hq (hc.1 _) (by omega) (hr _)

theorem local_right (p : Nat) (q u c : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (hc : RightCarry u c) (i : Int)
    (hmatch : ∀ j,i<j → j≤i+(p:Int) → u j=q j) : c i=right p q i := by
  have hh:=local_left p (reflect q) (reflect u) (reflect c) (fun j=>hq (-j))
    (reflected_resets p q hr) (reflect_right u c hc) (-i) (by
      intro j hj0 hj1
      exact hmatch (-j) (by omega) (by omega))
  simpa only [reflect,Int.neg_neg,right] using hh

theorem cyclic_fields (p : Nat) (hp : 0<p) (w : Nat→Nat)
    (hw : ∀ j,j<p → w j≤18) (hn : ∃ j,j<p ∧ w j≠9) :
    LeftCarry (row p w) (left p (row p w)) ∧
    RightCarry (row p w) (right p (row p w)) ∧
    Periodic p (left p (row p w)) ∧ Periodic p (right p (row p w)) ∧
    (∀ c,LeftCarry (row p w) c → c=left p (row p w)) ∧
    (∀ c,RightCarry (row p w) c → c=right p (row p w)) := by
  have hb:=row_bounded p hp w hw
  have hr:=row_resets p hp w hn
  exact ⟨left_spec p _ hb hr,right_spec p _ hb hr,
    left_periodic p _ (row_periodic p w),right_periodic p _ (row_periodic p w),
    fun c hc=>left_unique p _ c hb hr hc,fun c hc=>right_unique p _ c hb hr hc⟩

end PaperPeriodicCarry
