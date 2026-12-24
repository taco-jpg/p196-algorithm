import P196.NeutralNineCap.EightBulkPreCropCarry
import P196.NeutralNineCap.Root114Gate

/-! A seven-cell physical suffix obstruction. The first five complete
opening windows force an actual phase5 suffix[u,8,11,6]. The checked
post-crop law, through the carry-sensitive predecessor adapter, requires
carry1 before[11,6], whereas the same actual prefix ends8 and emits0.

This strengthens the pending eight-cell suffix by removing its leading14
premise. It does not change or restart that pending gate. No finite table,
cap census, relaxed carry stream, or arbitrary-prefix six-tail exclusion
is introduced here.
-/
namespace NeutralNineCap.EightBulkSevenTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSevenTailOpeningWindows" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.Root114Gate
    `NeutralNineCap.Root114Gate.eight_opening_windows))

def rootSuffix : List Nat := [9,10,9,0,1,1,4]

private theorem calc0 (c : Nat) (hc : c≤1) :
    evenTail rootSuffix c 1 0=[c,0,10,1,2,5,5] := by
  have hq : (9+c)/10=c := by omega
  have hm : (10+c)%10=c := by omega
  have hd : (10+c)/10=1 := by omega
  simp [rootSuffix,evenTail,digits,exitCarry,hq,hm,hd]

private theorem calc1 (a c : Nat) (ha : a≤1) (hc : c≤1) :
    oddTail [a,0,10,1,2,5] c 5=[2*a+c,1,0,3,4,10,10] := by
  have hq : (a+c)/10=0 := by omega
  have hm : (a+c)%10=a+c := by omega
  have ha0 : a%10=a := by omega
  have hs : (a+c)+a=2*a+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,ha0,hs]

private theorem calc2 (b c : Nat) (hb : b≤3) (hc : c≤1) :
    evenTail [b,1,0,3,4,10] c 1 0=[b+1,1,3,7,5,2] := by
  have hq : (b+c)/10=0 := by omega
  have hm : b%10=b := by omega
  have hs : 1+b=b+1 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hs]

private theorem calc3 (p c : Nat) (hp : p≤4) (hc : c≤1) :
    oddTail [p,1,3,7,5] c 2=[2*p+c,2,6,14,10,4] := by
  have hq : (p+c)/10=0 := by omega
  have hm : (p+c)%10=p+c := by omega
  have hp0 : p%10=p := by omega
  have hs : (p+c)+p=2*p+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hp0,hs]

private theorem calc4 (q c : Nat) (hq : q≤9) (hc : c≤1) :
    evenTail [q,2,6,14,10] c 0 4=[q+2+(q+c)/10,8,11,6,5] := by
  have hdiv : (q+c)/10≤1 := by omega
  have hm : (2+(q+c)/10)%10=2+(q+c)/10 := by omega
  have hd : (2+(q+c)/10)/10=0 := by omega
  have hq0 : q%10=q := by omega
  have hs : (2+(q+c)/10)+q=q+2+(q+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hm,hd,hq0,hs]

/-- The first five actual opening windows retain the coefficient8
immediately before tail[11,6]. All five prefix carries are normalized
from their own independent actual source rows. -/
theorem five_window_tail (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (P : List Nat)
    (hroot : X 0=P++rootSuffix) :
    ∃ P5 u, X 5=P5++[u,8,11,6] := by
  let a := exitCarry P (C 0)
  have ha : a≤1 := exit_bound P (C 0) (h.low_binary 0 (by decide)) (by
    intro x hx
    apply h.source_bounded 0 (by decide) x
    rw [hroot]
    exact List.mem_append_left rootSuffix hx)
  have hw0 := h.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [10,9,0,1,1,4] 9 (C 0) 1 0 (J 0)
  have h1 : X 1=P1++[a,0,10,1,2,5] := by
    have hh := hP1.symm.trans (by simpa only [rootSuffix,Nat.zero_add] using hw0)
    change P1++evenTail rootSuffix a 1 0=X 1++[5] at hh
    rw [calc0 a ha] at hh
    have hh' : (P1++[a,0,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide)) (by
    intro x hx
    apply h.source_bounded 1 (by decide) x
    rw [h1]
    exact List.mem_append_left [a,0,10,1,2,5] hx)
  let b := 2*a+c1
  have hb : b≤3 := by omega
  have hw1 := h.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [a,0,10,1,2,5] (C 1) 5
  have h2 : X 2=P2++[b,1,0,3,4,10] := by
    have hh := hP2.symm.trans hw1
    change P2++oddTail [a,0,10,1,2,5] c1 5=X 2++[10] at hh
    rw [calc1 a c1 ha hc1] at hh
    have hh' : (P2++[b,1,0,3,4,10])++[10]=X 2++[10] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide)) (by
    intro x hx
    apply h.source_bounded 2 (by decide) x
    rw [h2]
    exact List.mem_append_left [b,1,0,3,4,10] hx)
  let p := b+1
  have hp0 : 1≤p := by omega
  have hp1 : p≤4 := by omega
  have hw2 := h.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [1,0,3,4,10] b (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[p,1,3,7,5] := by
    have hh := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [b,1,0,3,4,10] c2 1 0=X 3++[2] at hh
    rw [calc2 b c2 hb hc2] at hh
    have hh' : (P3++[p,1,3,7,5])++[2]=X 3++[2] := by
      simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (h.low_binary 3 (by decide)) (by
    intro x hx
    apply h.source_bounded 3 (by decide) x
    rw [h3]
    exact List.mem_append_left [p,1,3,7,5] hx)
  let q := 2*p+c3
  have hq0 : 2≤q := by omega
  have hq1 : q≤9 := by omega
  have hw3 := h.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [p,1,3,7,5] (C 3) 2
  have h4 : X 4=P4++[q,2,6,14,10] := by
    have hh := hP4.symm.trans hw3
    change P4++oddTail [p,1,3,7,5] c3 2=X 4++[4] at hh
    rw [calc3 p c3 hp1 hc3] at hh
    have hh' : (P4++[q,2,6,14,10])++[4]=X 4++[4] := by
      simpa only [q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (h.low_binary 4 (by decide)) (by
    intro x hx
    apply h.source_bounded 4 (by decide) x
    rw [h4]
    exact List.mem_append_left [q,2,6,14,10] hx)
  have hw4 := h.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [2,6,14,10] q (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[q+2+(q+c4)/10,8,11,6] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [q,2,6,14,10] c4 0 4=X 5++[5] at hh
    rw [calc4 q c4 hq1 hc4] at hh
    have hh' : (P5++[q+2+(q+c4)/10,8,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  exact ⟨P5,q+2+(q+c4)/10,h5⟩

private theorem actual_edge (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<11) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have he := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  simpa only [hm,existingEightTailWordNext] using he

/-- An arbitrary actual root prefix cannot repair this seven-cell suffix.
The full positive304*k return supplies every physical edge through10. -/
theorem no_returning_full_seven_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++rootSuffix) : False := by
  obtain ⟨P5,u,hX5⟩ := five_window_tail (fun t => word t++R t)
    (fun t => if t%2=0 then 1 else 0) (fun _ => 9)
    (existingSevenTailOpeningWindows k R hk h) P hroot
  have h5 := actual_edge k R hk h 5 (by decide)
  have h6 := actual_edge k R hk h 6 (by decide)
  have h7 := actual_edge k R hk h 7 (by decide)
  have h8 := actual_edge k R hk h 8 (by decide)
  have h9 := actual_edge k R hk h 9 (by decide)
  have h10 := actual_edge k R hk h 10 (by decide)
  have hroot5 : wordAt 0 5++R 5=(P5++[u,8])++[11,6] := by
    change word 5++R 5=(P5++[u,8])++[11,6]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hX5
  have hf := EightBulkPreCropCarry.first_crop_precrop_carry 0
    (R 5) (R 6) (R 7) (R 8) (R 9) (R 10) (R 11) (P5++[u,8]) 11
    (by simp) hroot5
    h5
    h6
    h7
    h8
    h9
    h10
  have hb : exitCarry (P5++[u]) (lowInAt 0 5)≤1 := by
    apply exit_bound (P5++[u]) (lowInAt 0 5) (lowInAt_le 0 5)
    intro x hx
    apply h5.1 x
    rw [hX5]
    have ha : P5++[u,8,11,6]=(P5++[u])++[8,11,6] := by
      simp only [List.append_assoc,List.singleton_append]
    rw [ha]
    exact List.mem_append_left [8,11,6] hx
  have hz : (8+exitCarry (P5++[u]) (lowInAt 0 5))/10=0 := by omega
  have he : exitCarry (P5++[u,8]) (lowInAt 0 5)=0 := by
    have ha : P5++[u,8]=(P5++[u])++[8] := by
      simp only [List.append_assoc,List.singleton_append]
    rw [ha]
    simpa only [exit_append,exitCarry] using hz
  have hone := hf.2.1
  omega

theorem no_returning_cap_seven_tail (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++rootSuffix) : False := by
  apply no_returning_full_seven_tail k R hk h (word 0++P)
  rw [hroot,List.append_assoc]

#print axioms five_window_tail
#print axioms no_returning_full_seven_tail
#print axioms no_returning_cap_seven_tail
end NeutralNineCap.EightBulkSevenTail
