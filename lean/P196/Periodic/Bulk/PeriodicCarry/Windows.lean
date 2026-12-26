import P196.Bands.Interfaces.IsolatedInterfaces.Ordinary
import P196.DigitCarry.IncomingCarry

/-! Arbitrary-period reset windows, using the existing actual carry scanner.
The indices are integers so both directions and every boundary phase are kept. -/

namespace PaperPeriodicCarry

open Agent109 PaperRunRewrite PaperIsolatedInterfaces

def Periodic (p : Nat) (q : Row) : Prop := ∀ i,q (i+(p:Int))=q i
def ResetEvery (p : Nat) (q : Row) : Prop :=
  ∀ a,∃ j,a≤j ∧ j<a+(p:Int) ∧ q j≠9

def row (p : Nat) (w : Nat→Nat) (i : Int) : Nat := w ((i%(p:Int)).toNat)

theorem residue_bound (p : Nat) (hp : 0<p) (i : Int) :
    0≤i%(p:Int) ∧ i%(p:Int)<(p:Int) :=
  ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem row_periodic (p : Nat) (w : Nat→Nat) : Periodic p (row p w) := by
  intro i
  simp only [row,Int.add_emod_self]

theorem row_at (p j : Nat) (w : Nat→Nat) (hj : j<p) : row p w j=w j := by
  rw [row,Int.emod_eq_of_lt (by omega) (by omega)]
  rfl

theorem row_bounded (p : Nat) (hp : 0<p) (w : Nat→Nat)
    (hw : ∀ j,j<p → w j≤18) : ∀ i,row p w i≤18 := by
  intro i
  have hh:=residue_bound p hp i
  exact hw _ (by omega)

theorem row_resets (p : Nat) (hp : 0<p) (w : Nat→Nat)
    (hne : ∃ j,j<p ∧ w j≠9) : ResetEvery p (row p w) := by
  obtain ⟨j,hj,hn⟩:=hne
  intro a
  let k := ((j:Int)-a)%(p:Int)
  have hk:=residue_bound p hp ((j:Int)-a)
  refine ⟨a+k,(by dsimp only [k]; omega),(by dsimp only [k]; omega),?_⟩
  have he : (a+k)%(p:Int)=(j:Int) := by
    dsimp only [k]
    rw [Int.add_emod_emod,show a+((j:Int)-a)=(j:Int) by omega]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  simpa only [row,he] using hn

theorem reflected_periodic (p : Nat) (q : Row) (h : Periodic p q) :
    Periodic p (reflect q) := by
  intro i
  have hh:=h (-i-(p:Int))
  simpa only [reflect,show -(i+(p:Int))= -i-(p:Int) by omega,
    show -i-(p:Int)+(p:Int)= -i by omega] using hh.symm

theorem reflected_resets (p : Nat) (q : Row) (h : ResetEvery p q) :
    ResetEvery p (reflect q) := by
  intro a
  obtain ⟨j,hj0,hj1,hjn⟩:=h (-a-(p:Int)+1)
  refine ⟨-j,(by omega),(by omega),?_⟩
  simpa only [reflect,Int.neg_neg] using hjn

theorem scan_eq_carryIn (q : Row) (a : Int) (e n : Nat) :
    scan q a e n=IncomingCarry.carryIn (fun j=>q (a+(j:Int))) e n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan_succ,IncomingCarry.carryIn,ih]; rfl

theorem scan_congr (u v : Row) (a b : Int) (e n : Nat)
    (h : ∀ j,j<n → u (a+(j:Int))=v (b+(j:Int))) : scan u a e n=scan v b e n := by
  rw [scan_eq_carryIn,scan_eq_carryIn]
  exact IncomingCarry.carryIn_congr _ _ _ _ h

theorem scan_add (q : Row) (a : Int) (e m n : Nat) :
    scan q a e (m+n)=scan q (a+(m:Int)) (scan q a e m) n := by
  rw [scan_eq_carryIn,IncomingCarry.carryIn_add,scan_eq_carryIn,scan_eq_carryIn]
  apply IncomingCarry.carryIn_congr
  intro j _
  congr 1
  omega

theorem scan_head (q : Row) (a : Int) (e n : Nat) :
    scan q a e (n+1)=scan q (a+1) (f (q a) e) n := by
  rw [Nat.add_comm n 1,scan_add]
  simp only [scan_succ,scan_zero,Int.natCast_zero,Int.add_zero,Int.natCast_one]

theorem scan_independent (q : Row) (a : Int) (n e d : Nat)
    (hq : ∀ i,q i≤18) (he : e≤1) (hd : d≤1)
    (hr : ∃ j,a≤j ∧ j<a+(n:Int) ∧ q j≠9) : scan q a e n=scan q a d n := by
  obtain ⟨j,hj0,hj1,hjn⟩:=hr
  rw [scan_eq_carryIn,scan_eq_carryIn]
  apply IncomingCarry.carryIn_eq_of_nonNine _ e d n (j-a).toNat he hd
  · intro i _; exact hq _
  · omega
  · simpa only [show a+((j-a).toNat:Int)=j by omega] using hjn

theorem field_scan (q c : Row) (hc : LeftCarry q c) (a : Int) (n : Nat) :
    c (a+(n:Int))=scan q a (c a) n := by
  induction n with
  | zero => simp only [scan_zero,Int.natCast_zero,Int.add_zero]
  | succ n ih =>
    rw [show a+((n+1:Nat):Int)=a+(n:Int)+1 by omega,hc.2,scan_succ,ih]

end PaperPeriodicCarry
