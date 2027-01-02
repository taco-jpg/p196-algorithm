import DerivativeQClosure
import QCoefficientGrammar

namespace Fusion196.DerivativeQFamily
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
open Fusion196.DerivativeNumericAdapter
open Fusion196.DerivativeMaskGeometry
open Fusion196.DerivativeQClosure
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The coefficient is supplied by the verified digit grammar, so
there is an actual Q edge for every admissible symmetric run mask. -/
theorem actual_Q_family (a A j h g : Nat) (rs : List Run)
    (ha:2≤a) (hj:a+2≤j)
    (hAlo:10^(a-1)≤A) (hAhi:A<10^a) (hAU:A%10≠0)
    (hAp:paddedReverse a A=A)
    (hGood:Good (a+2) ((h,g)::rs))
    (hTop:highGap ((h,g)::rs)=j+1)
    (hpal:paddedReverse (rank j h g rs-1) (bits9 j h g rs)=bits9 j h g rs) :
    ∃ q : Nat,
      let n:=N a A A (10^a-1) j h g rs
      step (step n)=step q ∧
      ¬Palindrome n ∧ ¬Palindrome (step n) ∧ ¬Palindrome q ∧ ¬Palindrome (step q) ∧
      10^(rank j h g rs+a-1)≤n ∧ n<10^(rank j h g rs+a) ∧
      10^(rank j h g rs+a)≤q ∧ q<10^(rank j h g rs+a+1) ∧
      SafeComponent.Connected step Palindrome n q := by
  obtain ⟨C,hCpos,hC,hCU,hCoef⟩:=Fusion196.QCoefficientGrammar.smallgrammar a ha
  exact actual_Q_edge a A C j h g rs ha hj hAlo hAhi hAU hAp hGood hTop hpal hCpos hC hCU hCoef

/-- Explicit nonempty family of physical masks; a seed for each
isolated edge, not a shared root across parameter choices. -/
theorem single_run_Q_family (a j h : Nat) (ha:2≤a) (hj:a+2≤j) (hh:a+2≤h) :
    ∃ q : Nat,
      let n:=N a (10^a-1) (10^a-1) (10^a-1) j h (j+1) []
      step (step n)=step q ∧
      ¬Palindrome n ∧ ¬Palindrome (step n) ∧ ¬Palindrome q ∧ ¬Palindrome (step q) ∧
      10^(h+2*j+a)≤n ∧ n<10^(h+2*j+a+1) ∧
      10^(h+2*j+a+1)≤q ∧ q<10^(h+2*j+a+2) ∧
      SafeComponent.Connected step Palindrome n q := by
  let A:=10^a-1
  have he : 10^a=10^(a-1)*10 := by
    calc
      _ = 10^(a-1+1) := by congr 1; omega
      _ = _ := by rw [Nat.pow_succ]
  have hAlo:10^(a-1)≤A:=by unfold A;rw [he];have hp:0<10^(a-1):=Nat.pow_pos (by decide);omega
  have hAhi:A<10^a:=by unfold A;have hp:0<10^a:=Nat.pow_pos (by decide);omega
  have hAU:A%10≠0:=by unfold A;rw [he];omega
  have hAp:paddedReverse a A=A:=by unfold A;rw [reverse_nines]
  have hGood:Good (a+2) [(h,j+1)]:=⟨hh,by omega,True.intro⟩
  have hZ:bits9 j h (j+1) []=10^j*(10^h-1):=by simp [bits9,mask_cons,mask,maskWord,num]
  have hM:rank j h (j+1) []-1=j+(h+j):=by simp [rank,length];omega
  have hb:10^h-1<10^(h+j):=by
    have hp:0<10^h:=Nat.pow_pos (by decide)
    have he:10^h≤10^(h+j):=Nat.pow_le_pow_right (by decide :0<10) (by omega)
    omega
  have hrev:=reverse_low_zeros j (h+j) (10^h-1) hb
  have hrev':=reverse_high_zeros h j (10^h-1) (by have hp:0<10^h:=Nat.pow_pos (by decide);omega)
  rw [reverse_nines] at hrev'
  rw [hrev'] at hrev
  have hp:paddedReverse (rank j h (j+1) []-1) (bits9 j h (j+1) [])=bits9 j h (j+1) []:=by rw [hM,hZ,hrev]
  obtain ⟨q,hq⟩:=actual_Q_family a A j h (j+1) [] ha hj hAlo hAhi hAU hAp hGood rfl hp
  have hm:rank j h (j+1) []=h+2*j+1:=by simp [rank,length];omega
  rw [hm] at hq
  refine ⟨q,?_⟩
  simpa [A,show h+2*j+1+a-1=h+2*j+a by omega,
    show h+2*j+1+a=h+2*j+a+1 by omega,
    show h+2*j+1+a+1=h+2*j+a+2 by omega] using hq

#print axioms actual_Q_family
#print axioms single_run_Q_family
end Fusion196.DerivativeQFamily
