import ControlledCapRadixCanonical
namespace Fusion196.ControlledCapRadix.Advance
open Agent107.FoldedTransducer
open Fusion196.ControlledCapRadix
open Fusion196.ControlledCapRadix.Canonical
set_option autoImplicit false
set_option warningAsError true

theorem hi_append (xs:List Nat) (a:Nat):hiVal (xs++[a])=10*hiVal xs+a:=by
  induction xs with
  |nil=>simp [hiVal]
  |cons x xs ih=>
    simp only [List.cons_append,hiVal,List.length_append,List.length_singleton,Nat.pow_add,ih]
    rw [show x*(10^xs.length*10)=10*(x*10^xs.length) by ac_rfl]
    omega

theorem mirror_pad (xs:List Nat):mirror (xs++[9])=10*mirror xs:=by
  simp [mirror,hi_append];omega

theorem hi_last_mod (xs:List Nat):hiVal xs%10=(xs.getLastD 0)%10:=by
  induction xs with
  |nil=>rfl
  |cons x xs ih=>
    cases xs with
    |nil=>simp [hiVal]
    |cons y ys=>
      change hiVal (x::y::ys)%10=(y::ys).getLastD 0%10
      rw [←ih]
      simp only [hiVal,List.length_cons,Nat.pow_succ]
      rw [show x*(10^ys.length*10)=10*(x*10^ys.length) by ac_rfl]
      omega

theorem low_next_bit {s t:State} {x:Nat} (h:Transition s x t) (hs:s.low≤1):t.low≤1:=by
  have he:t.low=(x+s.low)/10:=by rw [h.2.2.2.2];rfl
  have hx:=h.1
  omega

theorem tail9_low {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys)
    (hS:s.low≤1) (hQ:xs.getLastD 0=9):
    t.low≤1∧as.getLastD 0=9*(1-t.low):=by
  induction h with
  |nil=>simp at hQ
  |@cons s t u x xs as bs ys hT hW ih=>
    have ht:=low_next_bit hT hS
    cases xs with
    |nil=>
      cases hW with
      |nil=>
        simp at hQ
        subst x
        have he:t.low=(9+s.low)/10:=by rw [hT.2.2.2.2];rfl
        refine ⟨ht,?_⟩
        change (9+s.low)%10=9*(1-t.low)
        rcases (show s.low=0∨s.low=1 by omega) with hh|hh
        · rw [hh] at he ⊢;omega
        · rw [hh] at he ⊢;omega
    |cons a xs=>
      have hq: (a::xs).getLastD 0=9:=by simpa using hQ
      have hIH:=ih ht hq
      have hl:as.length=(a::xs).length:=(lens hW).1
      cases as with
      |nil=>simp at hl
      |cons b as=>simpa using hIH

theorem lowMirror_mod {s t:State} {xs as bs ys:List Nat} (h:Trace s t xs as bs ys)
    (hS:s.low≤1) (hQ:xs.getLastD 0=9):lowMirror as t.low%10=0:=by
  obtain ⟨ht,ha⟩:=tail9_low h hS hQ
  have he:=hi_last_mod as
  rw [ha] at he
  unfold lowMirror
  omega

/-- Global G increases the canonical support by exactly one ordinary
column, even if the inner local cap had no overflow. The source is
padded by one actual wire9; source and output delays are true. -/
theorem growth_defect_advance {s t:State} {xs as bs ys:List Nat}
    (h:Trace s t (xs++[9]) as bs ys)
    (hG:s.overflow=1) (hS:s.low=0) (hD:s.delay.toNat=s.high)
    (hT:t.low+t.high=1) (hTail:t.delay.toNat=9*t.low)
    (hx:xs≠[]) (hLast:xs.getLastD 0≠9) (hB:Bounded 18 xs):
    ys.length=xs.length+1 ∧ ys.getLastD 0≠9:=by
  have hLen:ys.length=xs.length+1:=by simpa using (lens h).2.2
  have hZ:=growth_values h hG hS hD hT hTail
  rw [mirror_pad] at hZ
  have he:mirror ys=lowMirror as t.low+mirror xs:=by omega
  have hm:=lowMirror_mod h (by omega : s.low≤1) (by simp)
  have hLastB:xs.getLastD 0≤18:=by
    apply hB
    cases xs with
    |nil=>contradiction
    |cons a xs=>exact List.getLast_mem (by simp)
  have hMod:mirror xs%10≠0:=by
    unfold mirror
    have hh:=hi_last_mod xs
    omega
  refine ⟨hLen,?_⟩
  intro hBad
  have hh:=hi_last_mod ys
  rw [hBad] at hh
  unfold mirror at he hMod
  omega

#print axioms growth_defect_advance
end Fusion196.ControlledCapRadix.Advance
