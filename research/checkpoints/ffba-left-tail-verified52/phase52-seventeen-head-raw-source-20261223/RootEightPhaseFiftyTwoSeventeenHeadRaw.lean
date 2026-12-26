import P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
import P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts
import Lean.PrivateName

/-! First-cell classification for the actual phase52 shifted word.
Both predecessor words and all residual ports remain literal. The nonempty
G premise is explicit: exitCarry [] 1 is one, not zero. This generic result
does not assert existence or exclusion of a returning orbit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyTwoSeventeenHeadRaw

macro "ffba_seventeen_head_reverse_digits_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond
    `UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))

def HeadRows (p a b t r v : Nat) : Prop :=
  (p=5 ∧ a=9 ∧ b=9 ∧ t=1 ∧ r=0 ∧ v=0) ∨
  (p=5 ∧ a=14 ∧ b=9 ∧ t=1 ∧ r=0 ∧ v=0) ∨
  (p=7 ∧ a=10 ∧ b=1 ∧ t=1 ∧ r=0) ∨
  (p=7 ∧ a=15 ∧ b=10 ∧ t=0 ∧ r=1)

private theorem head_rows_scalar (p a b t r v : Nat)
    (ha : a≤18) (hb : b≤18) (ht : t≤1) (hr : r≤1) (hv : v≤1)
    (hsource : (a+t)/10=1)
    (haligned : b=a%10+(a+t)%10)
    (hreflected : r=(b+v)/10)
    (hhead : p=(b+1)%10+5+r)
    (hp : p=5 ∨ p=7) : HeadRows p a b t r v := by
  unfold HeadRows
  have hamin : 9≤a := by omega
  by_cases ha9 : a=9
  · have ht1 : t=1 := by omega
    have hb9 : b=9 := by
      simpa only [ha9,ht1,Nat.reduceAdd,Nat.reduceMod] using haligned
    have hr0 : r=0 := by omega
    have hp5 : p=5 := by omega
    have hv0 : v=0 := by omega
    exact Or.inl ⟨hp5,ha9,hb9,ht1,hr0,hv0⟩
  · have ha10 : 10≤a := by omega
    have hma : a%10+10=a := by omega
    have hmat : (a+t)%10+10=a+t := by omega
    have hlinear : b+20=a+a+t := by omega
    rcases hp with hp5 | hp7
    · have hr0 : r=0 := by omega
      have hb9 : b=9 := by omega
      have ha14 : a=14 := by omega
      have ht1 : t=1 := by omega
      have hv0 : v=0 := by omega
      exact Or.inr (Or.inl ⟨hp5,ha14,hb9,ht1,hr0,hv0⟩)
    · by_cases hr0 : r=0
      · have hb1 : b=1 := by omega
        have haeq : a=10 := by omega
        have ht1 : t=1 := by omega
        exact Or.inr (Or.inr (Or.inl ⟨hp7,haeq,hb1,ht1,hr0⟩))
      · have hr1 : r=1 := by omega
        have hb10 : b=10 := by omega
        have ha15 : a=15 := by omega
        have ht0 : t=0 := by omega
        exact Or.inr (Or.inr (Or.inr ⟨hp7,ha15,hb10,ht0,hr1⟩))

/-- The entire residual after the first cell, with its genuine low inlet,
reflected carry and pad. No truncation of either digit list is used. -/
theorem wordOne_cons_factor (b : Nat) (B : List Nat) (p : Nat) :
    ShiftedZeroPrefix.wordOne (b::B) p =
      ((b+1)%10+p)::
        List.zipWith (·+·) (digits B ((b+1)/10)++[0])
          (((b+exitCarry B.reverse 0)%10)::(digits B.reverse 0).reverse) := by
  unfold ShiftedZeroPrefix.wordOne
  rw [ffba_seventeen_head_reverse_digits_cons b B 0] <;> rfl

/-- Four possible first-cell configurations of the same aligned predecessor.
All tail words, bounds, inlets and reflected carries are retained. -/
theorem phase52_head_rows (G W P : List Nat)
    (hG : bounded G) (hW : bounded W) (hGne : G≠[])
    (hG0 : exitCarry G 0=0) (hGr1 : exitCarry G.reverse 1=1)
    (hW1 : exitCarry W 1=1)
    (hWdef : W=aligned G 0 1)
    (hPdef : P=ShiftedZeroPrefix.wordOne W (5+exitCarry W.reverse 0))
    (hhead : P.headD 0=5 ∨ P.headD 0=7) :
    ∃ (a b : Nat) (A B : List Nat),
      G=a::A ∧ W=b::B ∧ bounded A ∧ bounded B ∧
      B=aligned A (a/10) 1 ∧
      exitCarry A (a/10)=0 ∧ exitCarry B ((b+1)/10)=1 ∧
      exitCarry A.reverse 1≤1 ∧ exitCarry B.reverse 0≤1 ∧
      HeadRows (P.headD 0) a b (exitCarry A.reverse 1)
        (exitCarry W.reverse 0) (exitCarry B.reverse 0) ∧
      P.tail=List.zipWith (·+·) (digits B ((b+1)/10)++[0])
        (((b+exitCarry B.reverse 0)%10)::(digits B.reverse 0).reverse) := by
  cases G with
  | nil => exact False.elim (hGne rfl)
  | cons a A =>
    let b := a%10+(a+exitCarry A.reverse 1)%10
    let B := aligned A (a/10) 1
    have hshape : W=b::B := by
      simpa only [aligned_cons,Nat.add_zero,b,B] using hWdef
    have hA : bounded A := by
      intro x hx
      exact hG x (List.mem_cons_of_mem a hx)
    have hB : bounded B := by
      intro x hx
      apply hW x
      rw [hshape]
      exact List.mem_cons_of_mem b hx
    have ha : a≤18 := hG a (by simp only [List.mem_cons]; exact Or.inl rfl)
    have hb : b≤18 := hW b (by
      rw [hshape]
      simp only [List.mem_cons]
      exact Or.inl rfl)
    have ht : exitCarry A.reverse 1≤1 :=
      exit_bound A.reverse 1 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hv : exitCarry B.reverse 0≤1 :=
      exit_bound B.reverse 0 (by decide)
        (fun x hx => hB x (List.mem_reverse.mp hx))
    have hr : exitCarry W.reverse 0≤1 :=
      exit_bound W.reverse 0 (by decide)
        (fun x hx => hW x (List.mem_reverse.mp hx))
    have hgr : (a+exitCarry A.reverse 1)/10=1 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hGr1
    have hwr : exitCarry W.reverse 0=(b+exitCarry B.reverse 0)/10 := by
      simp only [hshape,List.reverse_cons,exit_append,exitCarry]
    have hh : P.headD 0=(b+1)%10+(5+exitCarry W.reverse 0) := by
      rw [hPdef,hshape,wordOne_cons_factor] <;> rfl
    have hh' : P.headD 0=(b+1)%10+5+exitCarry W.reverse 0 := by omega
    have hAf : exitCarry A (a/10)=0 := by
      simpa only [exitCarry,Nat.add_zero] using hG0
    have hBf : exitCarry B ((b+1)/10)=1 := by
      simpa only [hshape,exitCarry] using hW1
    have htail :
        P.tail=List.zipWith (·+·) (digits B ((b+1)/10)++[0])
          (((b+exitCarry B.reverse 0)%10)::(digits B.reverse 0).reverse) := by
      rw [hPdef,hshape,wordOne_cons_factor] <;> rfl
    refine ⟨a,b,A,B,rfl,hshape,hA,hB,rfl,hAf,hBf,ht,hv,?_,htail⟩
    exact head_rows_scalar (P.headD 0) a b
      (exitCarry A.reverse 1) (exitCarry W.reverse 0) (exitCarry B.reverse 0)
      ha hb ht hr hv hgr rfl hwr hh' hhead

/-- On the actual head-five branch the next reflected inlet is forced to
zero and the full residual is exactly wordOne B 9. -/
theorem phase52_five_tail (G W P : List Nat)
    (hG : bounded G) (hW : bounded W) (hGne : G≠[])
    (hG0 : exitCarry G 0=0) (hGr1 : exitCarry G.reverse 1=1)
    (hW1 : exitCarry W 1=1)
    (hWdef : W=aligned G 0 1)
    (hPdef : P=ShiftedZeroPrefix.wordOne W (5+exitCarry W.reverse 0))
    (hhead : P.headD 0=5) :
    ∃ (a : Nat) (A B : List Nat),
      (a=9 ∨ a=14) ∧ G=a::A ∧ W=9::B ∧ bounded A ∧ bounded B ∧
      B=aligned A (a/10) 1 ∧ exitCarry A (a/10)=0 ∧
      exitCarry A.reverse 1=1 ∧ exitCarry B 1=1 ∧
      exitCarry B.reverse 0=0 ∧ P.tail=ShiftedZeroPrefix.wordOne B 9 := by
  obtain ⟨a,b,A,B,hGa,hWb,hA,hB,hBA,hAf,hBf,_,_,hrows,htail⟩ :=
    phase52_head_rows G W P hG hW hGne hG0 hGr1 hW1 hWdef hPdef
      (Or.inl hhead)
  have hdata : (a=9 ∨ a=14) ∧ b=9 ∧ exitCarry A.reverse 1=1 ∧
      exitCarry B.reverse 0=0 := by
    rcases hrows with h | h | h | h
    · exact ⟨Or.inl h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩
    · exact ⟨Or.inr h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2⟩
    · have hp7 := h.1
      omega
    · have hp7 := h.1
      omega
  rcases hdata with ⟨ha,hb9,ht1,hv0⟩
  subst b
  refine ⟨a,A,B,ha,hGa,hWb,hA,hB,hBA,hAf,ht1,?_,hv0,?_⟩
  · simpa only [Nat.reduceAdd,Nat.reduceDiv] using hBf
  · rw [htail,hv0] <;> rfl

#print axioms wordOne_cons_factor
#print axioms phase52_head_rows
#print axioms phase52_five_tail

end PhaseFiftyTwoSeventeenHeadRaw
end UniformCapLeftTailDynamics
