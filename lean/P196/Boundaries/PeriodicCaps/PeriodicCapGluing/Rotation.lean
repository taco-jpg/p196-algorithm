import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.Core

/-! Moving a periodic cut by one cell preserves a complete finite cap.
The actual physical exterior guard retains its recursively computed carry. -/
namespace PeriodicCapGluing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem normalize_snoc (A : List Nat) (a li hi cL cR dl dh : Nat)
    (hL : exitCarry A li=cL) (hld : (a+cL)%10=dl)
    (hR : (a+hi)/10=cR) (hhd : (a+hi)%10=dh) :
    digits (A++[a]) li=digits A li++[dl] ∧
    (digits (A++[a]).reverse hi).reverse=
      (digits A.reverse cR).reverse++[dh] ∧
    exitCarry (A++[a]).reverse hi=exitCarry A.reverse cR := by
  refine ⟨?_,?_,?_⟩
  · rw [digits_append,hL]
    simp only [digits,hld,List.append_nil]
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,hR,hhd,List.reverse_cons]
  · simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,exitCarry,hR]

theorem normalize_cons (B : List Nat) (a li hi cL cR dl dh : Nat)
    (hL : (a+li)/10=cL) (hld : (a+li)%10=dl)
    (hR : exitCarry B.reverse hi=cR) (hhd : (a+cR)%10=dh) :
    digits (a::B) li=dl::digits B cL ∧
    (digits (a::B).reverse hi).reverse=dh::(digits B.reverse hi).reverse ∧
    exitCarry (a::B) li=exitCarry B cL := by
  refine ⟨?_,?_,?_⟩
  · simp only [digits,hL,hld]
  · rw [List.reverse_cons,digits_append,hR]
    simp only [digits,hhd,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append]
  · simp only [exitCarry,hL]

theorem left_window_extend (f : CapFrame) (A : List Nat)
    (a cL cR cR' lowA lowNew highA highNew vOld vNew : Nat)
    (hleft : f.highLeft1.length=f.highLeft0.length)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (hL : exitCarry A f.lowIn=cL) (hld : (a+cL)%10=lowA)
    (hR : (a+cR')/10=cR) (hhd : (a+cR')%10=highA) :
    frameWindow (leftFrame f cR' lowNew highNew vNew) (A++[a])=
      frameWindow (leftFrame f cR lowA highA vOld) A ++
        [lowNew + (if f.highLeft0.length=0 then highNew else highA)] := by
  obtain ⟨hlo,hhi,hex⟩ := normalize_snoc A a f.lowIn cR' cL cR lowA highA hL hld hR hhd
  let H := if exitCarry A.reverse cR=0 then f.highLeft0 else f.highLeft1
  have hH : H.length=f.highLeft0.length := by
    dsimp only [H]
    split
    · rfl
    · exact hleft
  have hlen : (digits A f.lowIn++[lowA]).length=
      (H++(digits A.reverse cR).reverse++List.replicate f.highRight0.length highA).length := by
    simp only [List.length_append,List.length_cons,List.length_nil,
      digits_length,List.length_reverse,List.length_replicate,hH]
    omega
  have hj := @List.zipWith_append Nat Nat Nat (·+·)
    (digits A f.lowIn++[lowA]) [lowNew]
    (H++(digits A.reverse cR).reverse++List.replicate f.highRight0.length highA)
    [if f.highLeft0.length=0 then highNew else highA] hlen
  by_cases hh : f.highLeft0.length=0
  · have hr : f.highRight0.length=1 := by omega
    simpa only [frameWindow,window,leftFrame,hlo,hhi,hex,ite_self,H,hh,hr,
      if_pos,List.replicate_succ,List.replicate_zero,List.nil_append,
      List.append_nil,List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.append_assoc] using hj
  · have hr : f.highRight0.length=0 := by omega
    simpa only [frameWindow,window,leftFrame,hlo,hhi,hex,ite_self,H,hh,hr,
      if_neg,List.replicate_zero,List.nil_append,List.append_nil,
      List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,
      List.append_assoc] using hj

theorem right_window_extend (f : CapFrame) (B : List Nat)
    (a cL cL' cR lowA highA highNew vOld vNew : Nat)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (hL : (a+cL')/10=cL) (hld : (a+cL')%10=lowA)
    (hR : exitCarry B.reverse f.highIn=cR) (hhd : (a+cR)%10=highA) :
    frameWindow (rightFrame f cL' highNew vNew) (a::B)=
      (lowA + (if f.highLeft0.length=0 then highA else highNew)) ::
      frameWindow (rightFrame f cL highA vOld) B := by
  obtain ⟨hlo,hhi,hex⟩ := normalize_cons B a cL' f.highIn cL cR lowA highA hL hld hR hhd
  by_cases hh : f.highLeft0.length=0
  · simp only [frameWindow,window,rightFrame,hlo,hhi,hex,ite_self,hh,if_pos,
      List.replicate_zero,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.append_assoc]
  · have hl : f.highLeft0.length=1 := by omega
    simp only [frameWindow,window,rightFrame,hlo,hhi,hex,ite_self,hh,hl,if_neg,
      Nat.one_ne_zero,ite_false,
      List.replicate_succ,List.replicate_zero,List.nil_append,List.cons_append,
      List.zipWith_cons_cons,List.append_assoc]

/-- A rightward cut shift preserves the complete left-cap transition. -/
theorem left_accept_extend (f : CapFrame) (A Z : List Nat)
    (a cL cR cR' lowA lowNew highA highNew vOld vNew : Nat)
    (ha : a≤18) (hleft : f.highLeft1.length=f.highLeft0.length)
    (hsum : f.highLeft0.length+f.highRight0.length=1)
    (htarget : f.targetLeft.length+f.targetRight.length=1)
    (hL : exitCarry A f.lowIn=cL) (hld : (a+cL)%10=lowA)
    (hR : (a+cR')/10=cR) (hhd : (a+cR')%10=highA)
    (hboundary : lowNew + (if f.highLeft0.length=0 then highNew else highA)=
      (if f.targetLeft.length=0 then vNew else vOld))
    (h : Accept (leftFrame f cR lowA highA vOld) A Z) :
    Accept (leftFrame f cR' lowNew highNew vNew) (A++[a]) (Z++[vOld]) := by
  have he := (normalize_snoc A a f.lowIn cR' cL cR lowA highA hL hld hR hhd).2.2
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact h.1 x hx
    · have heq : x=a := by simpa only [List.mem_cons,List.mem_nil_iff,or_false] using hx
      simpa only [heq] using ha
  · simpa only [leftFrame,he] using h.2.1
  · rw [left_window_extend f A a cL cR cR' lowA lowNew highA highNew vOld vNew
      hleft hsum hL hld hR hhd,hboundary,h.2.2.1]
    by_cases ht : f.targetLeft.length=0
    · have hr : f.targetRight.length=1 := by omega
      simp only [leftFrame,ht,hr,if_pos,List.replicate_succ,List.replicate_zero,
        List.nil_append,List.cons_append,List.append_nil,List.append_assoc]
    · have hr : f.targetRight.length=0 := by omega
      simp only [leftFrame,ht,hr,if_neg,ite_false,List.replicate_zero,
        List.nil_append,List.append_nil,List.append_assoc]
  · simp only [leftFrame,ite_self]

/-- A leftward cut shift preserves the complete right-cap transition. -/
theorem right_accept_extend (f : CapFrame) (B Z : List Nat)
    (a cL cL' cR lowA highA highNew vOld vNew : Nat)
    (ha : a≤18) (hsum : f.highLeft0.length+f.highRight0.length=1)
    (htarget : f.targetLeft.length+f.targetRight.length=1)
    (hL : (a+cL')/10=cL) (hld : (a+cL')%10=lowA)
    (hR : exitCarry B.reverse f.highIn=cR) (hhd : (a+cR)%10=highA)
    (hboundary : lowA + (if f.highLeft0.length=0 then highA else highNew)=
      (if f.targetLeft.length=0 then vOld else vNew))
    (h : Accept (rightFrame f cL highA vOld) B Z) :
    Accept (rightFrame f cL' highNew vNew) (a::B) (vOld::Z) := by
  have he := (normalize_cons B a cL' f.highIn cL cR lowA highA hL hld hR hhd).2.2
  refine ⟨?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ha
    · exact h.1 x hx
  · simp only [rightFrame,ite_self]
  · rw [right_window_extend f B a cL cL' cR lowA highA highNew vOld vNew
      hsum hL hld hR hhd,hboundary,h.2.2.1]
    by_cases ht : f.targetLeft.length=0
    · simp only [rightFrame,ht,if_pos,List.replicate_zero,
        List.nil_append,List.cons_append,List.append_assoc]
    · have hl : f.targetLeft.length=1 := by omega
      simp only [rightFrame,ht,hl,if_neg,Nat.one_ne_zero,ite_false,
        List.replicate_succ,List.replicate_zero,
        List.nil_append,List.cons_append,List.append_assoc]
  · simpa only [rightFrame,he] using h.2.2.2

#print axioms left_accept_extend
#print axioms right_accept_extend
end PeriodicCapGluing
