import P196.AffineReturnDynamics.PeriodicCarry.Bulk
import P196.BulkCarryArithmetic.LinearCharges.Actual

/-! The source's expanded carry formulas, nonneutral simplification,
and complete neutral exception, with the actual overflow endpoints. -/

namespace PaperPeriodicCarry

open Agent109 PaperRunRewrite PaperIsolatedInterfaces

theorem first_period_sync (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (a : Int) (e : Nat) (he : e≤1) :
    scan q a e p=left p q (a+(p:Int)) := by
  unfold left
  rw [show a+(p:Int)-(p:Int)=a by omega]
  exact scan_independent q a p e 0 hq he (by omega) (hr a)

theorem period_normalization (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (hp : Periodic p q) (a : Int) :
    scan q a (left p q a) p=left p q a := by
  rw [first_period_sync p q hq hr a _ ((left_spec p q hq hr).1 a),left_periodic p q hp]

theorem bulk_zero_formula (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (i : Int) :
    (bulk p q false i:Int)=2*(q i:Int)+left p q i+right p q i-
      10*((left p q (i+1):Int)+right p q (i-1)) := by
  have hl:=(left_spec p q hq hr).2 i
  have hh:=(right_spec p q hq hr).2 i
  have hd0:=PaperBulkLinearCharges.digit_balance 10 (q i) (left p q i) (left p q (i+1)) hl.symm
  have hd1:=PaperBulkLinearCharges.digit_balance 10 (q i) (right p q i) (right p q (i-1)) hh.symm
  simp only [bulk,offset,Bool.false_eq_true,if_false,Int.sub_zero,g,Int.natCast_add]
  omega

theorem bulk_one_formula (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (i : Int) :
    (bulk p q true i:Int)=(q i:Int)+q (i-1)+left p q i+right p q (i-1)-
      10*((left p q (i+1):Int)+right p q (i-2)) := by
  have hl:=(left_spec p q hq hr).2 i
  have hh:=(right_spec p q hq hr).2 (i-1)
  rw [show i-1-1=i-2 by omega] at hh
  have hd0:=PaperBulkLinearCharges.digit_balance 10 (q i) (left p q i) (left p q (i+1)) hl.symm
  have hd1:=PaperBulkLinearCharges.digit_balance 10 (q (i-1)) (right p q (i-1))
    (right p q (i-2)) hh.symm
  simp only [bulk,offset,if_true,g,Int.natCast_add]
  omega

theorem nonneutral_carries (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (hn : ∀ i,q i≠9) (i : Int) :
    left p q i=kOf (q (i-1)) ∧ right p q i=kOf (q (i+1)) :=
  ⟨reset_left q _ (left_spec p q hq hr) i (hq _) (hn _),
    reset_right q _ (right_spec p q hq hr) i (hq _) (hn _)⟩

theorem nonneutral_zero (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (hn : ∀ i,q i≠9) (i : Int) :
    (bulk p q false i:Int)=2*(q i:Int)-20*kOf (q i)+kOf (q (i-1))+kOf (q (i+1)) := by
  rw [bulk_zero_formula p q hq hr]
  have h0:=nonneutral_carries p q hq hr hn i
  have h1:=(nonneutral_carries p q hq hr hn (i+1)).1
  have hm:=(nonneutral_carries p q hq hr hn (i-1)).2
  rw [show i+1-1=i by omega] at h1
  rw [show i-1+1=i by omega] at hm
  rw [h0.1,h0.2,h1,hm]
  omega

theorem nonneutral_one (p : Nat) (q : Row) (hq : ∀ i,q i≤18)
    (hr : ResetEvery p q) (hn : ∀ i,q i≠9) (i : Int) :
    (bulk p q true i:Int)=((q i:Int)-9*kOf (q i))+
      ((q (i-1):Int)-9*kOf (q (i-1))) := by
  rw [bulk_one_formula p q hq hr]
  have h0:=(nonneutral_carries p q hq hr hn i).1
  have h1:=(nonneutral_carries p q hq hr hn (i+1)).1
  have hm:=(nonneutral_carries p q hq hr hn (i-1)).2
  have hm2:=(nonneutral_carries p q hq hr hn (i-2)).2
  rw [show i+1-1=i by omega] at h1
  rw [show i-1+1=i by omega] at hm
  rw [show i-2+1=i-1 by omega] at hm2
  rw [h0,h1,hm,hm2]
  omega

theorem neutral_left_constant (c : Row) (hc : LeftCarry (fun _=>9) c) :
    ∀ i,c i=c 0 := by
  have hseg (a : Int) (n : Nat) : c (a+(n:Int))=c a := by
    rw [field_scan _ c hc,scan_eq_carryIn]
    exact IncomingCarry.carryIn_nines _ _ _ (hc.1 a) (by intro _ _; rfl)
  intro i
  by_cases hi : 0≤i
  · simpa only [show (0:Int)+(i.toNat:Int)=i by omega] using hseg 0 i.toNat
  · have hh:=hseg i (-i).toNat
    rw [show i+((-i).toNat:Int)=0 by omega] at hh
    exact hh.symm

theorem neutral_right_constant (c : Row) (hc : RightCarry (fun _=>9) c) :
    ∀ i,c i=c 0 := by
  have hh:=neutral_left_constant (reflect c) (reflect_right _ c hc)
  intro i
  simpa only [reflect,Int.neg_neg,Int.neg_zero] using hh (-i)

theorem neutral_carries_iff (a b : Row) :
    LeftCarry (fun _=>9) a ∧ RightCarry (fun _=>9) b ↔
      ∃ A B : Nat,A≤1 ∧ B≤1 ∧ a=(fun _=>A) ∧ b=(fun _=>B) := by
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨a 0,b 0,ha.1 0,hb.1 0,funext (neutral_left_constant a ha),
      funext (neutral_right_constant b hb)⟩
  · rintro ⟨A,B,hA,hB,rfl,rfl⟩
    exact ⟨⟨fun _=>hA,fun _=>(f_nine A hA).symm⟩,
      ⟨fun _=>hB,fun _=>(f_nine B hB).symm⟩⟩

theorem finite_overflow_edges (W : Word) (hW : Bounded W) (hsym : W.reverse=W)
    (ho : (norm W 0).2=1) :
    extend (stepWord W) 0=extend W 0%10+1 ∧
    extend (stepWord W) (W.length:Int)=extend W 0%10+1 := by
  have he:=actual_finite_step W hW hsym true (by simpa using ho)
  have hf0 : finiteLeft W 0=0 := by
    simpa only [prefixCarry,List.take_zero,norm] using finiteLeft_nat W 0 (Nat.zero_le _)
  have h0 : extend (stepWord W) 0=extend W 0%10+1 := by
    rw [←he]
    change updateRow true (finiteProfile W hW) 0=_
    rw [updateRow,finite_left W hW,finite_right W hW hsym]
    simp only [offset,if_true,Int.zero_sub]
    change g (extend W 0) (finiteLeft W 0)+
      g (extend W (-1)) (finiteLeft W ((W.length:Int)-1-(-1)))=_
    rw [hf0,
      extend_negative W (-1) (by omega),
      show (W.length:Int)-1-(-1)=(W.length:Int) by omega,
      finiteLeft_nat W W.length (by omega),prefixCarry,List.take_length,ho]
    simp only [g,Nat.add_zero]
  have hl : (stepWord W).length=W.length+1 := by
    rw [stepWord,pair,zipAdd_length _ _ (by simp),normalize_length W hW,ho]
  have hs : (stepWord W).reverse=stepWord W := by
    rw [stepWord,pair,zipAdd_reverse _ _ (by simp),List.reverse_reverse,zipAdd_comm]
  have hh:=finite_symmetry (stepWord W) hs 0
  rw [hl] at hh
  simp only [Int.natCast_add,Int.natCast_one,Int.add_sub_cancel,Int.sub_zero] at hh
  exact ⟨h0,hh.symm.trans h0⟩

end PaperPeriodicCarry
