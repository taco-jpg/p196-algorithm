import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.Caps
import P196.ThreeLapSeamCycles.SpatialCollars.ThreeCellBulk.RootPinArithmetic

/-! Exact LEFT root pin from227to0to1. Nonempty root Z++[x], arbitrary
finite prefixes, actual low carries. DRAFT: verification pending. -/
namespace N228SpatialThreeBulk.RootPin
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk.RootPinArithmetic
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem moving_three_tail (P Z : List Nat) (u v w x q : Nat)
    (hu0 : 10≤u) (hu1 : u≤18) (hv0 : 10≤v) (hv1 : v≤18)
    (hw0 : 10≤w) (hw1 : w≤18) (hP : bounded P)
    (h : window (P++[u,v,w]) 1 1 [((u+1)%10)] [] [((u+1)%10)] =
      q::(Z++[x,((v+1)%10)+((v+1)%10),
        ((w+1)%10)+((w+1)%10),((u+1)%10)+((u+1)%10)])) :
    x=(u+exitCarry P 1)%10+(u+1)%10 := by
  have ha := exit_bound P 1 (by decide) hP
  have hu : (u+exitCarry P 1)/10=1 := by omega
  have hu' : (u+1)/10=1 := by omega
  have hv : (v+1)/10=1 := by omega
  have hw : (w+1)/10=1 := by omega
  have he : exitCarry [u,v,w].reverse 1=1 := by
    simp [exitCarry,hu',hv,hw]
  have hd : NeutralRunInverse.aligned [u,v,w] (exitCarry P 1) 1 =
      [(u+exitCarry P 1)%10+(u+1)%10,
       ((v+1)%10)+((v+1)%10),((w+1)%10)+((w+1)%10)] := by
    simp [NeutralRunInverse.aligned,digits,hu,hu',hv,hw]
  rw [odd_window,aligned_append,he,hd] at h
  have hz : List.zipWith (·+·) [((u+1)%10)] [((u+1)%10)] =
      [((u+1)%10)+((u+1)%10)] := rfl
  rw [hz] at h
  have hh := congrArg (fun A : List Nat => A.reverse.take 4) h
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,List.cons_append,List.take_succ_cons,
    List.take_zero,List.cons.injEq,true_and,and_true] using hh.symm

private theorem shifted_three_boundary (P Z : List Nat) (x u v w p out a b : Nat)
    (hx : x≤18) (hu : u≤8) (hv : v≤8) (hw : w≤8) (hP : bounded P)
    (h : window (P++[x,u,v,w]) 1 0 [u] [p] [] = Z++[out,a,b,out]) :
    (u+(x+exitCarry P 1)/10)%10+x%10=out := by
  have ha := exit_bound P 1 (by decide) hP
  have he : (x+exitCarry P 1)/10≤1 := by omega
  have huc : (u+(x+exitCarry P 1)/10)/10=0 := by omega
  have hu0 : u/10=0 := by omega
  have hv0 : v/10=0 := by omega
  have hw0 : w/10=0 := by omega
  have hum : u%10=u := by omega
  have hvm : v%10=v := by omega
  have hwm : w%10=w := by omega
  have hlo : (digits (P++[x,u,v,w]) 1).reverse =
      w::v::((u+(x+exitCarry P 1)/10)%10)::
        ((x+exitCarry P 1)%10)::(digits P 1).reverse := by
    simp only [digits_append,digits,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.cons_append,
      huc,hu0,hv0,hw0,hum,hvm,hwm,Nat.add_zero]
  have hhi : digits (P++[x,u,v,w]).reverse 0 =
      w::v::u::(x%10)::digits P.reverse (x/10) := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,List.cons_append,digits,
      hu0,hv0,hw0,hum,hvm,hwm,Nat.add_zero]
  have hh := congrArg (fun A : List Nat => A.reverse.take 4) h
  unfold window at hh
  dsimp only at hh
  rw [List.reverse_zipWith (by simp [digits_length])] at hh
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.reverse_reverse,List.singleton_append,List.append_nil,List.cons_append,
    hlo,hhi,digits,hu0,hv0,hw0,hum,hvm,hwm,Nat.add_zero,
    List.take_succ_cons,List.take_zero,List.zipWith_cons_cons,
    List.cons.injEq] at hh
  exact hh.2.2.2.1

private def movingFrame (d : Nat) : TerminalPrefixProduct.LiteralBridge.Frame :=
  { lowIn:=1, highIn:=1, move:=1,
    lowHead0:=[d],highLeft0:=[],highRight0:=[d],prefix0:=true,suffix0:=true,
    lowHead1:=[d],highLeft1:=[],highRight1:=[d],prefix1:=false,suffix1:=true,
    targetLeft:=[13],targetRight:=[] }

private def rootFrame (u v : Nat) : TerminalPrefixProduct.LiteralBridge.Frame :=
  { lowIn:=1, highIn:=0, move:=0,
    lowHead0:=[u],highLeft0:=[3],highRight0:=[],prefix0:=true,suffix0:=true,
    lowHead1:=[u],highLeft1:=[4],highRight1:=[],prefix1:=true,suffix1:=true,
    targetLeft:=[],targetRight:=[v] }

private theorem frame227_0 : leftFrameAt 227 0=movingFrame 2 := rfl
private theorem frame227_1 : leftFrameAt 227 1=movingFrame 3 := rfl
private theorem frame227_2 : leftFrameAt 227 2=movingFrame 4 := rfl
private theorem frame0_0 : leftFrameAt 0 0=rootFrame 6 10 := rfl
private theorem frame0_1 : leftFrameAt 0 1=rootFrame 8 14 := rfl
private theorem frame0_2 : leftFrameAt 0 2=rootFrame 4 12 := rfl

private theorem previous_tail (s : Nat) (hs : s<3) (P Z : List Nat) (x : Nat)
    (hcap : Accept (leftFrameAt 227 s) (P++word 227 s)
      ((Z++[x])++word 0 s)) :
    x=(11+s+exitCarry P 1)%10+(11+s+1)%10 := by
  have hP : bounded P := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ hy)
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hcases with rfl|rfl|rfl
  · rw [frame227_0] at hcap
    have hw := hcap.2.2.1
    simp only [frameWindow,movingFrame,ite_self,List.append_nil] at hw
    change window (P++[11,12,13]) 1 1 [2] [] [2] =
      [13]++((Z++[x])++[6,8,4]) at hw
    have hh := moving_three_tail P Z 11 12 13 x 13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP (by simpa only [List.singleton_append,List.append_assoc,
        List.cons_append,List.nil_append] using hw)
    simpa using hh
  · rw [frame227_1] at hcap
    have hw := hcap.2.2.1
    simp only [frameWindow,movingFrame,ite_self,List.append_nil] at hw
    change window (P++[12,13,11]) 1 1 [3] [] [3] =
      [13]++((Z++[x])++[8,4,6]) at hw
    have hh := moving_three_tail P Z 12 13 11 x 13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP (by simpa only [List.singleton_append,List.append_assoc,
        List.cons_append,List.nil_append] using hw)
    simpa using hh
  · rw [frame227_2] at hcap
    have hw := hcap.2.2.1
    simp only [frameWindow,movingFrame,ite_self,List.append_nil] at hw
    change window (P++[13,11,12]) 1 1 [4] [] [4] =
      [13]++((Z++[x])++[4,6,8]) at hw
    have hh := moving_three_tail P Z 13 11 12 x 13
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hP (by simpa only [List.singleton_append,List.append_assoc,
        List.cons_append,List.nil_append] using hw)
    simpa using hh

private theorem root_boundary (s : Nat) (hs : s<3) (P Z : List Nat) (x : Nat)
    (hcap : Accept (leftFrameAt 0 s) ((P++[x])++word 0 s)
      (Z++word 1 s)) :
    (rootFirst s+(x+exitCarry P 1)/10)%10+x%10=nextFirst s := by
  have hx : x≤18 := hcap.1 x (by simp)
  have hP : bounded P := by
    intro y hy
    exact hcap.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
  rcases hcases with rfl|rfl|rfl
  · rw [frame0_0] at hcap
    have hw := hcap.2.2.1
    simp only [frameWindow,rootFrame,ite_self,List.nil_append,
      List.append_assoc,List.cons_append,List.nil_append] at hw
    let H := if exitCarry (P++[x,6,8,4]).reverse 0=0 then [3] else [4]
    have hlen : H.length=1 := by dsimp [H]; split <;> rfl
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hlen
    change window (P++[x,6,8,4]) 1 0 [6] H [] =
      Z++[10,14,12,10] at hw
    rw [hp] at hw
    have hh := shifted_three_boundary P Z x 6 8 4 p 10 14 12
      hx (by decide) (by decide) (by decide) hP hw
    simpa [rootFirst,nextFirst] using hh
  · rw [frame0_1] at hcap
    have hw := hcap.2.2.1
    simp only [frameWindow,rootFrame,ite_self,List.nil_append,
      List.append_assoc,List.cons_append,List.nil_append] at hw
    let H := if exitCarry (P++[x,8,4,6]).reverse 0=0 then [3] else [4]
    have hlen : H.length=1 := by dsimp [H]; split <;> rfl
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hlen
    change window (P++[x,8,4,6]) 1 0 [8] H [] =
      Z++[14,12,10,14] at hw
    rw [hp] at hw
    have hh := shifted_three_boundary P Z x 8 4 6 p 14 12 10
      hx (by decide) (by decide) (by decide) hP hw
    simpa [rootFirst,nextFirst] using hh
  · rw [frame0_2] at hcap
    have hw := hcap.2.2.1
    simp only [frameWindow,rootFrame,ite_self,List.nil_append,
      List.append_assoc,List.cons_append,List.nil_append] at hw
    let H := if exitCarry (P++[x,4,6,8]).reverse 0=0 then [3] else [4]
    have hlen : H.length=1 := by dsimp [H]; split <;> rfl
    obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hlen
    change window (P++[x,4,6,8]) 1 0 [4] H [] =
      Z++[12,10,14,12] at hw
    rw [hp] at hw
    have hh := shifted_three_boundary P Z x 4 6 8 p 12 10 14
      hx (by decide) (by decide) (by decide) hP hw
    simpa [rootFirst,nextFirst] using hh

/-- Two complete actual edges pin the nonempty root cap's final coefficient
and both actual low cap exits. Prefix lengths are unrestricted. -/
theorem accepted_root_pin (s : Nat) (hs : s<3) (P Z T : List Nat) (x : Nat)
    (hprev : Accept (leftFrameAt 227 s) (P++word 227 s)
      ((Z++[x])++word 0 s))
    (hroot : Accept (leftFrameAt 0 s) ((Z++[x])++word 0 s)
      (T++word 1 s)) :
    x=cell 0 (s+2) ∧ exitCarry P 1=1 ∧ exitCarry (Z++[x]) 1=0 := by
  have hP : bounded P := by
    intro y hy
    exact hprev.1 y (List.mem_append_left _ hy)
  have hZ : bounded Z := by
    intro y hy
    exact hroot.1 y (List.mem_append_left _ (List.mem_append_left _ hy))
  have ha := exit_bound P 1 (by decide) hP
  have hb := exit_bound Z 1 (by decide) hZ
  have hp := previous_tail s hs P Z x hprev
  have hr := root_boundary s hs Z T x hroot
  obtain ⟨hx,hc,he⟩ := actual_two_edge_pin s (exitCarry P 1)
    (exitCarry Z 1) x hs ha hb hp hr
  have hcell : rootLast s=cell 0 (s+2) := by
    have hcases : s=0 ∨ s=1 ∨ s=2 := by omega
    rcases hcases with rfl|rfl|rfl <;> rfl
  refine ⟨hx.trans hcell,hc,?_⟩
  rw [exit_append]
  simpa only [exitCarry] using he

/-- Nonemptiness is explicit: the actual root row is Z++[x]. -/
theorem returning_left_root_pin (Q : Nat → List Nat) (s : Nat) (hs : s<3)
    (Z : List Nat) (x : Nat) (hzero : Q 0=Z++[x])
    (h : LeftCaps228 Q s) :
    x=cell 0 (s+2) ∧ exitCarry (Q 227) 1=1 ∧ exitCarry (Q 0) 1=0 := by
  have hp := h 227 (by decide)
  have hr := h 0 (by decide)
  change Accept (leftFrameAt 227 s) (Q 227++word 227 s)
    (Q 0++word 0 s) at hp
  change Accept (leftFrameAt 0 s) (Q 0++word 0 s)
    (Q 1++word 1 s) at hr
  rw [hzero] at hp hr ⊢
  exact accepted_root_pin s hs (Q 227) Z (Q 1) x hp hr

#print axioms accepted_root_pin
#print axioms returning_left_root_pin
end N228SpatialThreeBulk.RootPin
