import P196.N152CarrySeparation.SevenFrameLiteralBridge
import P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts

/-! Extract the reviewed generic phase54 trailing and boundary components.
All source/target bounds, actual carry outlets and last-cell hypotheses
remain explicit. The shortened residual retains the true v/10 inlet.
The boundary argument reuses the accepted shifted-zero obstruction.
This raw module contains no physical returning-trace or domain wrapper. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyFourTrailingRaw

private theorem nonempty_snoc
    (A : List Nat) (hA : A≠[]) : ∃ P a, A=P++[a] := by
  cases hr : A.reverse with
  | nil =>
    have hh := congrArg List.reverse hr
    have hnil : A=[] := by
      simpa only [List.reverse_reverse,List.reverse_nil] using hh
    exact False.elim (hA hnil)
  | cons a P =>
    refine ⟨P.reverse,a,?_⟩
    have hh := congrArg List.reverse hr
    simpa only [List.reverse_reverse,List.reverse_cons] using hh

private theorem aligned_snoc
    (P : List Nat) (a low high : Nat) :
    N152CarrySeparation.NeutralRunInverse.aligned (P++[a]) low high =
      N152CarrySeparation.NeutralRunInverse.aligned P low ((a+high)/10)++
        [(a+exitCarry P low)%10+(a+high)%10] := by
  have hsingle :
      N152CarrySeparation.NeutralRunInverse.aligned [a]
        (exitCarry P low) high =
        [(a+exitCarry P low)%10+(a+high)%10] := by rfl
  have hexit : exitCarry [a].reverse high=(a+high)/10 := by rfl
  simpa only [hsingle,hexit] using aligned_append P [a] low high

private theorem residual_last_cell
    (P T : List Nat) (a low high pad headpad terminal : Nat)
    (hmap :
      List.zipWith (·+·) (digits (P++[a]) low++[pad])
        (headpad::(digits (P++[a]).reverse high).reverse)=T++[terminal]) :
    pad+(a+high)%10=terminal := by
  let F := List.zipWith (fun a b : Nat => a+b)
    (digits P low++[(a+exitCarry P low)%10])
    (headpad::(digits P.reverse ((a+high)/10)).reverse)
  have hlo : digits (P++[a]) low=
      digits P low++[(a+exitCarry P low)%10] :=
    digits_append P [a] low
  have hhi : (digits (P++[a]).reverse high).reverse=
      (digits P.reverse ((a+high)/10)).reverse++[(a+high)%10] := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,digits]
  have hlen : (digits P low++[(a+exitCarry P low)%10]).length=
      (headpad::(digits P.reverse ((a+high)/10)).reverse).length := by
    simp [digits_length]
  have hfactor :
      List.zipWith (·+·) (digits (P++[a]) low++[pad])
        (headpad::(digits (P++[a]).reverse high).reverse)=
      F++[pad+(a+high)%10] := by
    rw [hlo,hhi]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [pad]) (l₂' := [(a+high)%10]) hlen
    simpa only [F,List.cons_append] using hz
  have hh := congrArg (fun A : List Nat => A.reverse.headD 0)
    (hfactor.symm.trans hmap)
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.headD_cons] using hh

private theorem residual_remove_last
    (P T : List Nat) (x low high pad headpad terminal : Nat)
    (hmap :
      List.zipWith (·+·) (digits (P++[x]) low++[pad])
        (headpad::(digits (P++[x]).reverse high).reverse)=T++[terminal]) :
    List.zipWith (·+·) (digits P low++[(x+exitCarry P low)%10])
      (headpad::(digits P.reverse ((x+high)/10)).reverse)=T := by
  let q := (x+high)/10
  let d := (x+exitCarry P low)%10
  let R := List.zipWith (fun a b : Nat => a+b) (digits P low++[d])
    (headpad::(digits P.reverse q).reverse)
  have hlo : digits (P++[x]) low=digits P low++[d] := by
    simpa only [d,digits,List.nil_append] using digits_append P [x] low
  have hhi : (digits (P++[x]).reverse high).reverse=
      (digits P.reverse q).reverse++[(x+high)%10] := by
    simp only [q,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,digits]
  have hlen : (digits P low++[d]).length=
      (headpad::(digits P.reverse q).reverse).length := by
    simp [digits_length]
  have hfactor :
      List.zipWith (·+·) (digits (P++[x]) low++[pad])
        (headpad::(digits (P++[x]).reverse high).reverse)=
      R++[pad+(x+high)%10] := by
    rw [hlo,hhi]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [pad]) (l₂' := [(x+high)%10]) hlen
    simpa only [R,List.cons_append,List.append_assoc,
      List.zipWith_cons_cons,List.zipWith_nil_left] using hz
  have hh := congrArg (fun A : List Nat => A.reverse.tail.reverse)
    (hfactor.symm.trans hmap)
  simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.tail_cons,List.reverse_reverse,R,q,d]
      using hh

def phase54Prefix (D : List Nat) : List Nat :=
  List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
    ((8+exitCarry D.reverse 0)::(digits D.reverse 0).reverse)

def FiftyFourTrailingRows (s c v f b : Nat) : Prop :=
  (s=10 ∧ c=1 ∧ v=2 ∧ f=0 ∧ b=4) ∨
  (s=12 ∧ c=1 ∧ v=6 ∧ f=0 ∧ b=8) ∨
  (s=15 ∧ c=0 ∧ v=11 ∧ f=1 ∧ b=4)

private theorem phase54_trailing_scalar
    (s c v e f b : Nat) (hs : s≤15) (hc : c≤1)
    (hv : v≤18) (he : e≤1)
    (hsource : (s+c)/10=1)
    (hcell : v=(s+c)%10+(s+1)%10)
    (hf : f=(v+e)/10)
    (hb : b=2+f+v%10) (hbset : b=4 ∨ b=8) :
    FiftyFourTrailingRows s c v f b := by
  have hs9 : 9≤s := by omega
  have hs10 : 10≤s := by
    by_cases h9 : s=9
    · have hc1 : c=1 := by omega
      have hv0 : v=0 := by omega
      have hf0 : f=0 := by omega
      rcases hbset with h4 | h8 <;> omega
    · omega
  have hm0 : (s+c)%10=s+c-10 := by omega
  have hm1 : (s+1)%10=s-9 := by omega
  have hlinear : v+19=2*s+c := by
    rw [hm0,hm1] at hcell
    omega
  have hfbound : f≤1 := by omega
  by_cases hv10 : v<10
  · have hmod : v%10=v := Nat.mod_eq_of_lt hv10
    have hf0 : f=0 := by
      rcases hbset with h4 | h8 <;> omega
    unfold FiftyFourTrailingRows
    rcases hbset with h4 | h8 <;> omega
  · have hmod : v%10=v-10 := by omega
    have hf1 : f=1 := by omega
    unfold FiftyFourTrailingRows
    rcases hbset with h4 | h8 <;> omega

abbrev Phase54TrailingSources (S V A : List Nat) : Prop :=
  bounded S ∧ bounded V ∧ bounded A ∧ S≠[] ∧
  exitCarry S 0=1 ∧ exitCarry S.reverse 1=0 ∧
  V=N152CarrySeparation.NeutralRunInverse.aligned S 0 1 ∧
  phase54Prefix V=A ∧
  ∃ (P C H : List Nat) (s c v e f b : Nat),
    S=P++[s] ∧ V=C++[v] ∧ A=H++[b] ∧
    bounded P ∧ bounded C ∧ bounded H ∧
    c=exitCarry P 0 ∧ e=exitCarry C 1 ∧ f=exitCarry V 1 ∧
    C=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 ∧
    exitCarry P.reverse 1=0 ∧ P≠[] ∧
    v=(s+c)%10+(s+1)%10 ∧ f=(v+e)/10 ∧ b=2+f+v%10 ∧
    C.length=P.length ∧ H.length=C.length+1 ∧
    List.zipWith (·+·) (digits C 1++[(v+exitCarry C 1)%10])
      ((8+exitCarry V.reverse 0)::(digits C.reverse (v/10)).reverse)=H ∧
    FiftyFourTrailingRows s c v f b

theorem phase54_trailing_sources
    (S V A : List Nat) (hS : bounded S) (hV : bounded V) (hA : bounded A)
    (hSf : exitCarry S 0=1) (hSr : exitCarry S.reverse 1=0)
    (hVword : V=N152CarrySeparation.NeutralRunInverse.aligned S 0 1)
    (hmap : phase54Prefix V=A)
    (hLastS : S.getLastD 0≤15)
    (hLastA : A.getLastD 0=4 ∨ A.getLastD 0=8) :
    Phase54TrailingSources S V A := by
  have hSne : S≠[] := by
    intro hn
    have hz : (0:Nat)=1 := by simpa only [hn,exitCarry] using hSf
    omega
  obtain ⟨P,s,hSsnoc⟩ := nonempty_snoc S hSne
  let c := exitCarry P 0
  let C := N152CarrySeparation.NeutralRunInverse.aligned P 0 ((s+1)/10)
  let v := (s+c)%10+(s+1)%10
  have hVsnoc : V=C++[v] := by
    rw [hVword,hSsnoc]
    simpa only [C,v,c] using aligned_snoc P s 0 1
  have hP : bounded P := by
    intro x hx
    apply hS x
    rw [hSsnoc]
    exact List.mem_append.mpr (Or.inl hx)
  have hC : bounded C := by
    intro x hx
    apply hV x
    rw [hVsnoc]
    exact List.mem_append.mpr (Or.inl hx)
  have hcv : c≤1 := exit_bound P 0 (by decide) hP
  have hv : v≤18 := hV v (by
    rw [hVsnoc]
    exact List.mem_append.mpr (Or.inr (by simp)))
  have hs : s≤15 := by
    simpa only [hSsnoc,List.getLastD_concat] using hLastS
  have hsout : (s+c)/10=1 := by
    have hh := hSf
    rw [hSsnoc,exit_append] at hh
    simpa only [exitCarry,c] using hh
  have hAne : A≠[] := by
    intro hn
    simpa [hn] using hLastA
  obtain ⟨H,b,hAsnoc⟩ := nonempty_snoc A hAne
  have hH : bounded H := by
    intro x hx
    apply hA x
    rw [hAsnoc]
    exact List.mem_append.mpr (Or.inl hx)
  have hbset : b=4 ∨ b=8 := by
    simpa only [hAsnoc,List.getLastD_concat] using hLastA
  let e := exitCarry C 1
  let f := exitCarry V 1
  have he : e≤1 := exit_bound C 1 (by decide) hC
  have hf : f=(v+e)/10 := by
    change exitCarry V 1=(v+exitCarry C 1)/10
    rw [hVsnoc,exit_append]
    rfl
  have hresV :
      List.zipWith (·+·) (digits V 1++[2+f])
        ((8+exitCarry V.reverse 0)::(digits V.reverse 0).reverse)=H++[b] := by
    simpa only [phase54Prefix,f,hAsnoc] using hmap
  have hres :
      List.zipWith (·+·) (digits (C++[v]) 1++[2+f])
        ((8+exitCarry V.reverse 0)::(digits (C++[v]).reverse 0).reverse)=H++[b] := by
    simpa only [hVsnoc] using hresV
  have hb : b=2+f+v%10 := by
    symm
    simpa only [Nat.add_zero] using
      residual_last_cell C H v 1 0 (2+f)
        (8+exitCarry V.reverse 0) b hres
  have hrows := phase54_trailing_scalar s c v e f b hs hcv hv he
    hsout rfl hf hb hbset
  have hhigh : (s+1)/10=1 := by
    rcases hrows with ⟨rfl,_,_,_,_⟩ | ⟨rfl,_,_,_,_⟩ | ⟨rfl,_,_,_,_⟩ <;> decide
  have hCaligned : C=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 := by
    change N152CarrySeparation.NeutralRunInverse.aligned P 0 ((s+1)/10)=
      N152CarrySeparation.NeutralRunInverse.aligned P 0 1
    rw [hhigh]
  have hPr : exitCarry P.reverse 1=0 := by
    simpa only [hSsnoc,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exitCarry,hhigh] using hSr
  have hPne : P≠[] := by
    intro hn
    have hz : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hPr
    omega
  have hcut :
      List.zipWith (·+·) (digits C 1++[(v+exitCarry C 1)%10])
        ((8+exitCarry V.reverse 0)::(digits C.reverse (v/10)).reverse)=H := by
    simpa only [Nat.add_zero] using
      residual_remove_last C H v 1 0 (2+f)
        (8+exitCarry V.reverse 0) b hres
  have hClen : C.length=P.length := by
    rw [hCaligned]
    simp only [N152CarrySeparation.NeutralRunInverse.aligned,List.length_zipWith,
      digits_length,List.length_reverse,Nat.min_self]
  have hHlen : H.length=C.length+1 := by
    have hh := congrArg List.length hcut
    simp only [List.length_zipWith,List.length_append,List.length_cons,
      List.length_nil,digits_length,List.length_reverse,Nat.add_assoc,
      Nat.reduceAdd,Nat.min_self] at hh
    omega
  exact ⟨hS,hV,hA,hSne,hSf,hSr,hVword,hmap,
    P,C,H,s,c,v,e,f,b,hSsnoc,hVsnoc,hAsnoc,hP,hC,hH,
    rfl,rfl,rfl,hCaligned,hPr,hPne,rfl,hf,hb,hClen,hHlen,hcut,hrows⟩

theorem one_inlet_eight_source_one_target_zero
    (P : List Nat) (hP : bounded P) (hone : exitCarry P 1=1)
    (hB : bounded (ShiftedZeroPrefix.wordOne P
      (8+exitCarry P.reverse 0))) :
    exitCarry (ShiftedZeroPrefix.wordOne P
      (8+exitCarry P.reverse 0)) 1=0 := by
  let c := exitCarry P.reverse 0
  have hrev : bounded P.reverse := by
    intro x hx
    exact hP x (List.mem_reverse.mp hx)
  have hc : c≤1 := exit_bound P.reverse 0 (by decide) hrev
  have hm : (18+c)%10=8+c := by omega
  have hd : digits (18::P).reverse 0 =
      digits P.reverse 0++[8+c] := by
    rw [List.reverse_cons,digits_append]
    change digits P.reverse 0++[(18+c)%10] =
      digits P.reverse 0++[8+c]
    rw [hm]
  have hh : (digits (18::P).reverse 0).reverse =
      (8+c)::(digits P.reverse 0).reverse := by
    rw [hd]
    simp
  have hw : ShiftedZeroPrefix.word (18::P) 2 =
      10::ShiftedZeroPrefix.wordOne P (8+c) := by
    unfold ShiftedZeroPrefix.word ShiftedZeroPrefix.wordOne
    rw [hh]
    rfl
  have hsource : exitCarry (18::P) 0=1 := by
    change exitCarry P 1=1
    exact hone
  have hsourceB : bounded (18::P) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    · decide
    · exact hP x hx
  have htargetB : bounded (ShiftedZeroPrefix.word (18::P) 2) := by
    intro x hx
    rw [hw] at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|hx
    · decide
    · exact hB x hx
  have hout := ShiftedZeroPrefix.source_one_target_zero
    (18::P) 2 hsourceB hsource htargetB
  rw [hw] at hout
  change exitCarry (ShiftedZeroPrefix.wordOne P (8+c)) 1=0 at hout
  exact hout

theorem phase54_nine_six_prefix_zero
    (F H : List Nat) (hF : bounded F) (hH : bounded H)
    (hFf : exitCarry F 1=1)
    (hmap : phase54Prefix (F++[9,6])=H++[16,8]) :
    exitCarry H 1=0 := by
  have hrev : exitCarry (F++[9,6]).reverse 0 =
      exitCarry F.reverse 0 := by
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv]
  have hcut1 := residual_remove_last (F++[9]) (H++[16])
    6 1 0 (2+exitCarry (F++[9,6]) 1)
    (8+exitCarry (F++[9,6]).reverse 0) 8
    (by simpa only [phase54Prefix,List.append_assoc,List.cons_append,
      List.nil_append] using hmap)
  rw [hrev] at hcut1
  have hshort :
      List.zipWith (·+·) (digits (F++[9]) 1++[7])
        ((8+exitCarry F.reverse 0)::
          (digits (F++[9]).reverse 0).reverse)=H++[16] := by
    simpa only [exit_append,exitCarry,hFf,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hcut1
  have hcut2 := residual_remove_last F H 9 1 0 7
    (8+exitCarry F.reverse 0) 16 hshort
  have hword :
      ShiftedZeroPrefix.wordOne F (8+exitCarry F.reverse 0)=H := by
    simpa only [ShiftedZeroPrefix.wordOne,hFf,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hcut2
  have hB : bounded (ShiftedZeroPrefix.wordOne F
      (8+exitCarry F.reverse 0)) := by
    simpa only [hword] using hH
  have hout := one_inlet_eight_source_one_target_zero F hF hFf hB
  simpa only [hword] using hout

#print axioms phase54_trailing_sources
#print axioms one_inlet_eight_source_one_target_zero
#print axioms phase54_nine_six_prefix_zero

end PhaseFiftyFourTrailingRaw
end UniformCapLeftTailDynamics
