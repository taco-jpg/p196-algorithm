import P196.UniformCapLeftTailDynamics.FourthTail

/-! Exact fifth-output laws for the sixth-root opening analysis.
Both equations use the actual preceding prefix exit. The displayed
source lists supply every referenced coefficient; no pad replaces one.
Existing lower-tail extraction is imported rather than reproved. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- The actual fifth output at phase zero depends on the same sixth
source coefficient and its actual preceding low-normalization exit. -/
theorem phase0_sixth_fifth_output (P Z : List Nat)
    (m n n1 v1 : Nat)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[m,n,0,6,6,2,2,2]) (Z++[n1,v1,6,12,8,4,4])) :
    n1=(n+(m+exitCarry P (tableFrame 0).lowIn)/10)%10+
      (m+n/10)%10 := by
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hH0 : (tableFrame 0).highLeft0=[3] := rfl
  have hH1 : (tableFrame 0).highLeft1=[4] := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  have hm : m≤18 := h.1 m (by simp)
  have hn : n≤18 := h.1 n (by simp)
  have hp : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have hb : (m+exitCarry P 1)/10≤1 := by omega
  have hc : (n+(m+exitCarry P 1)/10)/10≤1 := by omega
  have hreset : ((n+(m+exitCarry P 1)/10)/10)/10=0 := by omega
  have hmod : ((n+(m+exitCarry P 1)/10)/10)%10=
      (n+(m+exitCarry P 1)/10)/10 := by omega
  let A := if exitCarry (P++[m,n,0,6,6,2,2,2]).reverse 0=0 then
    (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1
  obtain ⟨p,hA⟩ : ∃ p, A=[p] := by
    dsimp only [A]
    split
    · exact ⟨3,hH0⟩
    · exact ⟨4,hH1⟩
  have hlo : (digits (P++[m,n,0,6,6,2,2,2]) 1).reverse =
      2::2::2::6::6::((n+(m+exitCarry P 1)/10)/10)::
        ((n+(m+exitCarry P 1)/10)%10)::((m+exitCarry P 1)%10)::
        (digits P 1).reverse := by
    simp [digits_append,digits,hreset,hmod]
  have hhi : digits (P++[m,n,0,6,6,2,2,2]).reverse 0 =
      2::2::2::6::6::0::(n%10)::((m+n/10)%10)::
        digits P.reverse ((m+n/10)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hw : window (P++[m,n,0,6,6,2,2,2]) 1 0 [2] A [] =
      (Z++[n1,v1,6,12,8,4,4])++[4] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hA] at hw
  have hh := congrArg (fun B : List Nat => B.reverse.take 8) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  simpa only [hl] using (show n1=
    (n+(m+exitCarry P 1)/10)%10+(m+n/10)%10 from by omega)

/-- The next unshifted stationary edge retains the same actual fifth
source coefficient and actual incoming prefix carry. No next-row carry
is selected independently. -/
theorem phase1_fifth_output (P Z : List Nat)
    (n v n2 v2 w2 z2 x2 : Nat)
    (h : Accept (leftFrame (tableFrame 1) 0 4 8)
      (P++[n,v,6,12,8,4,4]) (Z++[n2,v2,w2,z2,x2,8,8])) :
    n2=(n+exitCarry P (tableFrame 1).lowIn)%10+(n+v/10)%10 := by
  have hl : (tableFrame 1).lowIn=1 := rfl
  have hH0 : (tableFrame 1).highLeft0=[] := rfl
  have hH1 : (tableFrame 1).highLeft1=[] := rfl
  have hR : (tableFrame 1).highRight0.length=1 := rfl
  have hTL : (tableFrame 1).targetLeft=[] := rfl
  have hTR : (tableFrame 1).targetRight.length=1 := rfl
  have hn : n≤18 := h.1 n (by simp)
  have hv : v≤18 := h.1 v (by simp)
  have hp : bounded P := by
    intro a ha
    exact h.1 a (List.mem_append_left _ ha)
  have ha : exitCarry P 1≤1 := exit_bound P 1 (by decide) hp
  have hb : (n+exitCarry P 1)/10≤1 := by omega
  have hc : (v+(n+exitCarry P 1)/10)/10≤1 := by omega
  have hreset : (6+(v+(n+exitCarry P 1)/10)/10)/10=0 := by omega
  have hlo : (digits (P++[n,v,6,12,8,4,4]) 1).reverse =
      4::4::9::2::((6+(v+(n+exitCarry P 1)/10)/10)%10)::
        ((v+(n+exitCarry P 1)/10)%10)::((n+exitCarry P 1)%10)::
        (digits P 1).reverse := by
    simp [digits_append,digits,hreset]
  have hhi : digits (P++[n,v,6,12,8,4,4]).reverse 0 =
      4::4::8::2::7::(v%10)::((n+v/10)%10)::
        digits P.reverse ((n+v/10)/10) := by
    simp [List.reverse_append,digits]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append] at hhi
  have hw : window (P++[n,v,6,12,8,4,4]) 1 0 [4] [] [4] =
      (Z++[n2,v2,w2,z2,x2,8,8])++[8] := by
    simpa only [frameWindow,leftFrame,hl,hH0,hH1,hR,hTL,hTR,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  have hh := congrArg (fun B : List Nat => B.reverse.take 8) hw
  dsimp only at hh
  unfold window at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  simpa only [hl] using (show n2=(n+exitCarry P 1)%10+(n+v/10)%10 from by omega)

#print axioms phase0_sixth_fifth_output
#print axioms phase1_fifth_output
end UniformCapLeftTailDynamics
