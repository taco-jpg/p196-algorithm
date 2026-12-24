import Lean.PrivateName
import P196.NeutralNineCap.EightBulkElevenPredecessorArithmetic
import P196.NeutralNineCap.EightBulkThirteenClosing
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! The scalar route is extracted from actual complete rows5...19.
Both original crops and every corresponding physical border are
retained. The predecessor carry is the exit of its own source prefix. -/
namespace NeutralNineCap.EightBulkElevenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.EightBulkCorridorRefinement
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingElevenWindow13" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenClosing
    `NeutralNineCap.EightBulkThirteenClosing.window13))
macro "existingElevenWindow14" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenClosing
    `NeutralNineCap.EightBulkThirteenClosing.window14))

private theorem quotient_bit (a c : Nat) (ha : a≤18) (hc : c≤1) :
    (a+c)/10≤1 := by omega

private theorem odd_five (D c : Nat) (hD : D≤18) (hc : c≤1) :
    oddTail [D,11,11,11,6] c 5=
      [(D+c)%10+(D+1)%10,3+(D+c)/10,4,3,13,10] := by
  have hq : (D+c)/10≤1 := quotient_bit D c hD hc
  have hm : (11+(D+c)/10)%10=1+(D+c)/10 := by omega
  have hd : (11+(D+c)/10)/10=1 := by omega
  have hs : (1+(D+c)/10)+2=3+(D+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hs]

private theorem even_six (t q c : Nat) (ht : t≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [t,3+q,4,3,13] c 1 0=
      [3+q+(t+c)/10+t%10,7+q,7,7,5] := by
  have he : (t+c)/10≤1 := quotient_bit t c ht hc
  have hm : (3+q+(t+c)/10)%10=3+q+(t+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hd : (3+q+(t+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (3+q)%10=3+q := Nat.mod_eq_of_lt (by omega)
  have hd' : (3+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : 4+(3+q)=7+q := by omega
  simp [evenTail,digits,exitCarry,hm,hd,hm',hd',hs]

private theorem aligned_seven (U q c : Nat)
    (hU : U≤18) (hq : q≤1) (hc : c≤1) :
    NeutralRunInverse.aligned [U,7+q,7,7] c 0=
      [(U+c)%10+U%10,14+2*q+(U+c)/10,14,14] := by
  have he : (U+c)/10≤1 := quotient_bit U c hU hc
  have hm : (7+q+(U+c)/10)%10=7+q+(U+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  have hd : (7+q+(U+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : (7+q)%10=7+q := Nat.mod_eq_of_lt (by omega)
  have hd' : (7+q)/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : 7+q+(U+c)/10+(7+q)=14+2*q+(U+c)/10 := by omega
  simp [NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm',hd',hs]

private theorem seven_reverse_reset (U q : Nat) (hq : q≤1) :
    exitCarry [U,7+q,7,7].reverse 0=U/10 := by
  have hd : (7+q)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [exitCarry,hd]

private theorem even_eight (Y a c : Nat) (hY : Y≤18)
    (ha : 14≤a ∧ a≤17) (hc : c≤1) :
    evenTail [Y,a,14,14,10] c 0 4=
      [a-10+(Y+c)/10+(Y+1)%10,a-4,10,6,5] := by
  have hq : (Y+c)/10≤1 := quotient_bit Y c hY hc
  have hm : (a+(Y+c)/10)%10=a-10+(Y+c)/10 := by omega
  have hd : (a+(Y+c)/10)/10=1 := by omega
  have hm' : (a+1)%10=a-9 := by omega
  have hd' : (a+1)/10=1 := by omega
  have hs : 5+(a-9)=a-4 := by omega
  simp [evenTail,digits,exitCarry,hm,hd,hm',hd',hs]

private theorem odd_nine (k x c : Nat) (hx : 10≤x ∧ x≤12)
    (hz : (k+c)/10=0) :
    oddTail [k,x,10,6] c 5=
      [(k+c)%10+(k+1)%10,2*x-19,1,13,10] := by
  have hxd : x/10=1 := by omega
  have hxm : x%10=x-10 := by omega
  have hxd' : (x+1)/10=1 := by omega
  have hxm' : (x+1)%10=x-9 := by omega
  have hs : (x-10)+(x-9)=2*x-19 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hz,hxd,hxm,hxd',hxm',hs]

private theorem even_ten (T z c : Nat) (hT : T≤18)
    (hz : z=1 ∨ z=3 ∨ z=5) (hc : c≤1) :
    evenTail [T,z,1,13] c 1 0=
      [z+(T+c)/10+T%10,z+1,5,5] := by
  have hq : (T+c)/10≤1 := quotient_bit T c hT hc
  have hm : (z+(T+c)/10)%10=z+(T+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (z+(T+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : z%10=z := Nat.mod_eq_of_lt (by omega)
  have hd' : z/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : 1+z=z+1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd,hm',hd',hs]

private theorem odd_eleven (A b c : Nat) (hA : A≤18)
    (hb : b=2 ∨ b=4 ∨ b=6) (hc : c≤1) :
    oddTail [A,b,5] c 5=
      [(A+c)%10+A%10,2*b+(A+c)/10,10,10] := by
  have hq : (A+c)/10≤1 := quotient_bit A c hA hc
  have hm : (b+(A+c)/10)%10=b+(A+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (b+(A+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : b%10=b := Nat.mod_eq_of_lt (by omega)
  have hd' : b/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : b+(A+c)/10+b=2*b+(A+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm',hd',hs]

private theorem even_twelve (B u c : Nat) (hB : B≤18)
    (hu : u≤18) (hc : c≤1) :
    evenTail [B,u,10] c 1 0=
      [(u+(B+c)/10)%10+(B+(u+1)/10)%10,
       (u+(B+c)/10)/10+(u+1)%10,2] := by
  have hq : (B+c)/10≤1 := quotient_bit B c hB hc
  have he : (u+(B+c)/10)/10≤1 := by omega
  have hm : (10+(u+(B+c)/10)/10)%10=(u+(B+c)/10)/10 := by omega
  have hd : (10+(u+(B+c)/10)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem odd_thirteen (K v c : Nat) (hK : K≤18)
    (hv : v=0 ∨ v=5) (hc : c≤1) :
    oddTail [K,v] c 2=
      [(K+c)%10+K%10,2*v+(K+c)/10,4] := by
  have hq : (K+c)/10≤1 := quotient_bit K c hK hc
  have hm : (v+(K+c)/10)%10=v+(K+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (v+(K+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm' : v%10=v := Nat.mod_eq_of_lt (by omega)
  have hd' : v/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : v+(K+c)/10+v=2*v+(K+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm',hd',hs]

private theorem even_fourteen_ten (L c : Nat) (hL : L≤18) (hc : c≤1) :
    evenTail [L,10] c 0 4=[(L+c)/10+(L+1)%10,5] := by
  have hq : (L+c)/10≤1 := quotient_bit L c hL hc
  have hm : (10+(L+c)/10)%10=(L+c)/10 := by omega
  have hd : (10+(L+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem even_fourteen_one (L c : Nat) (hL : L≤18) (hc : c≤1) :
    evenTail [L,1] c 0 4=[1+(L+c)/10+L%10,5] := by
  have hq : (L+c)/10≤1 := quotient_bit L c hL hc
  have hm : (1+(L+c)/10)%10=1+(L+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (1+(L+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem a_bounds (q b : Nat) (hq : q≤1) (hb : b≤1) :
    14≤14+2*q+b ∧ 14+2*q+b≤17 := by omega

private theorem phase8_choices (q b a x e : Nat)
    (hq : q≤1) (hb : b≤1) (ha : a=14+2*q+b)
    (h : ((a=5 ∨ a=14) ∧ x=10 ∧ e=0) ∨
      ((a=6 ∨ a=15) ∧ x=11 ∧ e=0) ∨
      ((a=7 ∨ a=16) ∧ x=12 ∧ e=0) ∨
      (a=18 ∧ x=14 ∧ e=1)) :
    ((q=0 ∧ b=0) ∨ (q=0 ∧ b=1) ∨ (q=1 ∧ b=0)) ∧ e=0 := by
  rcases h with h|h|h|h <;> omega

private theorem x_z_bounds (q b a x z : Nat)
    (hc : (q=0 ∧ b=0) ∨ (q=0 ∧ b=1) ∨ (q=1 ∧ b=0))
    (ha : a=14+2*q+b) (hx : x=a-4) (hz : z=2*x-19) :
    (10≤x ∧ x≤12) ∧ (z=1 ∨ z=3 ∨ z=5) ∧ z=1+4*q+2*b := by
  rcases hc with h|h|h <;> omega

private theorem subtract_a (a q b : Nat) (ha : a=14+2*q+b) :
    a-10=4+2*q+b := by omega

private theorem middle_choices (q b z b11 j u : Nat)
    (hc : (q=0 ∧ b=0) ∨ (q=0 ∧ b=1) ∨ (q=1 ∧ b=0))
    (hz : z=1+4*q+2*b) (hb11 : b11=z+1) (hu : u=2*b11+j)
    (hpair : (b11=2 ∧ j=0) ∨ (b11=4 ∧ j=1) ∨ (b11=6 ∧ j=1)) :
    (q=0 ∧ b=0 ∧ j=0 ∧ u=4) ∨
    (q=0 ∧ b=1 ∧ j=1 ∧ u=9) ∨
    (q=1 ∧ b=0 ∧ j=1 ∧ u=13) := by
  rcases hc with h|h|h <;> rcases hpair with hp|hp|hp <;> omega

private theorem b11_options (z b11 : Nat) (hz : z=1 ∨ z=3 ∨ z=5)
    (hb : b11=z+1) : b11=2 ∨ b11=4 ∨ b11=6 := by omega

private theorem u_options (q b j u : Nat)
    (h : (q=0 ∧ b=0 ∧ j=0 ∧ u=4) ∨
      (q=0 ∧ b=1 ∧ j=1 ∧ u=9) ∨
      (q=1 ∧ b=0 ∧ j=1 ∧ u=13)) :
    (u=4 ∨ u=9 ∨ u=13) ∧ u≤18 := by
  rcases h with h|h|h <;> omega

private theorem nine_requires_four (b j u : Nat) (_hb : b=2 ∨ b=4 ∨ b=6)
    (hj : j≤1) (hu : u=2*b+j) (h9 : u=9) : b=4 := by omega

private theorem twelve_formulas (B c u K v : Nat) (hB : B≤18) (hc : c≤1)
    (hK : K=(u+(B+c)/10)%10+(B+(u+1)/10)%10)
    (hv : v=(u+(B+c)/10)/10+(u+1)%10)
    (hreset : u=9 → (B+c)/10=0) :
    (u=4 → K=4+(B+c)/10+B%10 ∧ v=5) ∧
    (u=9 → K=9+(B+1)%10 ∧ v=0) ∧
    (u=13 → K=3+(B+c)/10+(B+1)%10 ∧ v=5) := by
  have hq : (B+c)/10≤1 := quotient_bit B c hB hc
  constructor
  · intro hu
    have hm : (4+(B+c)/10)%10=4+(B+c)/10 := Nat.mod_eq_of_lt (by omega)
    have hd : (4+(B+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp only [hu,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,hm,hd] at hK hv
    exact ⟨hK,hv⟩
  · constructor
    · intro hu
      have hz := hreset hu
      simp only [hu,hz,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at hK hv
      exact ⟨hK,hv⟩
    · intro hu
      have hm : (13+(B+c)/10)%10=3+(B+c)/10 := by omega
      have hd : (13+(B+c)/10)/10=1 := by omega
      simp only [hu,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,hm,hd] at hK hv
      exact ⟨hK,hv⟩

private theorem fourteen_choice (v q e : Nat) (hv : v=0 ∨ v=5)
    (hq : q≤1) (he : e≤1)
    (h : 4+(2*v+q+e)/10+(2*v+q)%10=5) :
    (v=0 ∧ q=1) ∨ (v=5 ∧ q=0) := by
  rcases hv with hz|hf
  · have hd : (2*v+q+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (2*v+q)%10=q := by omega
    left
    exact ⟨hz,by omega⟩
  · have hd : (2*v+q+e)/10=1 := by omega
    have hm : (2*v+q)%10=q := by omega
    right
    exact ⟨hf,by omega⟩

private theorem choice_at_zero (v q : Nat) (hv : v=0)
    (h : (v=0 ∧ q=1) ∨ (v=5 ∧ q=0)) : q=1 := by
  rcases h with h|h <;> omega

private theorem choice_at_five (v q : Nat) (hv : v=5)
    (h : (v=0 ∧ q=1) ∨ (v=5 ∧ q=0)) : q=0 := by
  rcases h with h|h <;> omega

/-- The exact right-cap predecessor alphabet, retaining actual edges5...18. -/
theorem phase_five_eleven_predecessor_options (r : Nat) (R : Nat → List Nat)
    (P : List Nat) (D : Nat) (hD : 5≤D)
    (hsource : wordAt r 5++R 5=P++[D,11,11,11,6])
    (hsteps : ∀ t, 5≤t → t≤18 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    EightBulkElevenPredecessorArithmetic.Options D
      (exitCarry P (lowInAt r 5)) := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  have h15 := hsteps 15 (by decide) (by decide)
  have prefix_bound : ∀ t, 5≤t → t≤18 → ∀ Q S,
      X t=Q++S → exitCarry Q (lowInAt r t)≤1 := by
    intro t ht0 ht1 Q S hs
    exact exit_bound Q (lowInAt r t) (lowInAt_le r t) (by
      intro z hz
      apply (hsteps t ht0 ht1).1 z
      change z∈X t
      rw [hs]
      exact List.mem_append_left S hz)
  change X 5=P++[D,11,11,11,6] at hsource
  have hD18 : D≤18 := h5.1 D (by change D∈X 5; rw [hsource]; simp)
  let c5 := exitCarry P (lowInAt r 5)
  have hc5 : c5≤1 := prefix_bound 5 (by decide) (by decide) P _ hsource
  let q := (D+c5)/10
  have hq : q≤1 := quotient_bit D c5 hD18 hc5
  let t0 := (D+c5)%10+(D+1)%10
  have hw5 := existingCorridorRefinementWindow5 r (X 5) (X 6) h5
  rw [hsource] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P [D,11,11,11,6] (lowInAt r 5) 5
  have hs6 : X 6=P6++[t0,3+q,4,3,13] := by
    have he := hP6.symm.trans hw5
    change P6++oddTail [D,11,11,11,6] c5 5=X 6++[10] at he
    rw [odd_five D c5 hD18 hc5] at he
    have hh : (P6++[t0,3+q,4,3,13])++[10]=X 6++[10] := by
      simpa only [t0,q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have ht018 : t0≤18 := h6.1 t0 (by change t0∈X 6; rw [hs6]; simp)
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := prefix_bound 6 (by decide) (by decide) P6 _ hs6
  let U := 3+q+(t0+c6)/10+t0%10
  have hw6 := existingCorridorRefinementWindow6 r (X 6) (X 7) h6
  rw [hs6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [3+q,4,3,13] t0
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : X 7=P7++[U,7+q,7,7] := by
    have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [t0,3+q,4,3,13] c6 1 0=X 7++[5] at he
    rw [even_six t0 q c6 ht018 hq hc6] at he
    have hh : (P7++[U,7+q,7,7])++[5]=X 7++[5] := by
      simpa only [U,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hU18 : U≤18 := h7.1 U (by change U∈X 7; rw [hs7]; simp)
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := prefix_bound 7 (by decide) (by decide) P7 _ hs7
  let b := (U+c7)/10
  have hb : b≤1 := quotient_bit U c7 hU18 hc7
  let Y := (U+c7)%10+U%10
  let a := 14+2*q+b
  have ha : 14≤a ∧ a≤17 := a_bounds q b hq hb
  have ho := EightBulkOuterTail.first_crop_outer_tail r (R 7) (R 8) (R 9) h7 h8
  have hcrop := ho.2.2.2
  change NeutralRunInverse.aligned (X 7) (lowInAt r 7) 0++[10]=
    [vPrevAt r 7]++X 8 at hcrop
  rw [hs7,aligned_append,seven_reverse_reset U q hq,aligned_seven U q c7 hU18 hq hc7] at hcrop
  have hP8 : ∃ P8, X 8=P8++[Y,a,14,14,10] := by
    cases hw : NeutralRunInverse.aligned P7 (lowInAt r 7) (U/10) with
    | nil =>
        rw [hw] at hcrop
        have hl := congrArg List.length hcrop
        simp only [X,List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
        omega
    | cons v P8 =>
        rw [hw] at hcrop
        refine ⟨P8,?_⟩
        have hh := congrArg List.tail hcrop
        simpa only [Y,a,b,List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
          using hh.symm
  obtain ⟨P8,hs8⟩ := hP8
  have hY18 : Y≤18 := h8.1 Y (by change Y∈X 8; rw [hs8]; simp)
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := prefix_bound 8 (by decide) (by decide) P8 _ hs8
  let k9 := a-10+(Y+c8)/10+(Y+1)%10
  let x := a-4
  have hw8 := existingCorridorAdvanceWindow8 r (X 8) (X 9) h8
  rw [hs8] at hw8
  obtain ⟨P9,hP9⟩ := even_window_split P8 [a,14,14,10] Y
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hs9 : X 9=P9++[k9,x,10,6] := by
    have he := hP9.symm.trans hw8
    change P9++evenTail [Y,a,14,14,10] c8 0 4=X 9++[5] at he
    rw [even_eight Y a c8 hY18 ha hc8] at he
    have hh : (P9++[k9,x,10,6])++[5]=X 9++[5] := by
      simpa only [k9,x,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c9 := exitCarry P9 (lowInAt r 9)
  have hc9 : c9≤1 := prefix_bound 9 (by decide) (by decide) P9 _ hs9
  have hs8short : X 8=(P8++[Y,a])++[14,14,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs8
  obtain ⟨Q8,a0,Q9,x0,hQ8,hQ9,hopts⟩ :=
    phase8_double_fourteen_predecessor r (R 8) (R 9) (R 10) (R 11)
      (R 12) (R 13) (R 14) (R 15) (P8++[Y,a]) hs8short
      h8 h9 h10 h11 h12 h13 h14
  have haa : a=a0 := by
    have he : ((P8++[Y])++[a])++[14,14,10]=(Q8++[a0])++[14,14,10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs8.symm.trans hQ8
    have hh := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have hchoices := phase8_choices q b a0 x0 (exitCarry Q9 (lowInAt r 9))
    hq hb (haa.symm.trans rfl) hopts
  have hxx : x=x0 := by
    have he : ((P9++[k9])++[x])++[10,6]=(Q9++[x0])++[10,6] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs9.symm.trans hQ9
    have hh := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have hpref9 : Q9=P9++[k9] := by
    have he : Q9++[x0,10,6]=(P9++[k9])++[x0,10,6] := by
      simpa only [hxx,List.append_assoc,List.singleton_append] using hQ9.symm.trans hs9
    exact List.append_cancel_right he
  have hkzero : (k9+c9)/10=0 := by
    have hc := hchoices.2
    rw [hpref9,exit_append] at hc
    simpa only [exitCarry,c9] using hc
  let z := 2*x-19
  have hxz := x_z_bounds q b a x z hchoices.1 rfl rfl rfl
  let T := (k9+c9)%10+(k9+1)%10
  have hw9 := existingCorridorAdvanceWindow9 r (X 9) (X 10) h9
  rw [hs9] at hw9
  obtain ⟨P10,hP10⟩ := odd_window_split P9 [k9,x,10,6] (lowInAt r 9) 5
  have hs10 : X 10=P10++[T,z,1,13] := by
    have he := hP10.symm.trans hw9
    change P10++oddTail [k9,x,10,6] c9 5=X 10++[10] at he
    rw [odd_nine k9 x c9 hxz.1 hkzero] at he
    have hh : (P10++[T,z,1,13])++[10]=X 10++[10] := by
      simpa only [T,z,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hT18 : T≤18 := h10.1 T (by change T∈X 10; rw [hs10]; simp)
  let c10 := exitCarry P10 (lowInAt r 10)
  have hc10 : c10≤1 := prefix_bound 10 (by decide) (by decide) P10 _ hs10
  let A := z+(T+c10)/10+T%10
  let b11 := z+1
  have hb11 : b11=2 ∨ b11=4 ∨ b11=6 := b11_options z b11 hxz.2.1 rfl
  have hw10 := existingCorridorMiddleWindow10 r (X 10) (X 11) h10
  rw [hs10] at hw10
  obtain ⟨P11,hP11⟩ := even_window_split P10 [z,1,13] T
    (lowInAt r 10) 1 0 (highAAt r 10)
  have hs11 : X 11=P11++[A,b11,5] := by
    have he := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
    change P11++evenTail [T,z,1,13] c10 1 0=X 11++[5] at he
    rw [even_ten T z c10 hT18 hxz.2.1 hc10] at he
    have hh : (P11++[A,b11,5])++[5]=X 11++[5] := by
      simpa only [A,b11,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hA18 : A≤18 := h11.1 A (by change A∈X 11; rw [hs11]; simp)
  let c11 := exitCarry P11 (lowInAt r 11)
  have hc11 : c11≤1 := prefix_bound 11 (by decide) (by decide) P11 _ hs11
  let j := (A+c11)/10
  have hj : j≤1 := quotient_bit A c11 hA18 hc11
  let B := (A+c11)%10+A%10
  let u := 2*b11+j
  have h10short : Accept (rightFrameAtCut r 10)
      ((P10++[T])++[z,1,13]) (X 11) := by
    change Accept (rightFrameAtCut r 10) (X 10) (X 11) at h10
    rw [hs10] at h10
    simpa only [List.append_assoc,List.singleton_append] using h10
  obtain ⟨_,Q11,bMid,Q12,hQ11,hMidPairs,hQ12,hMidReset⟩ :=
    EightBulkCorridorMiddle.phase10_one_thirteen r (P10++[T]) z
      (X 11) (X 12) (X 13) (X 14) (X 15) h10short h11 h12 h13 h14
  have hpre11 : (P11++[A])++[b11]=Q11++[bMid] := by
    have he : ((P11++[A])++[b11])++[5]=(Q11++[bMid])++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs11.symm.trans hQ11
    exact List.append_cancel_right he
  have hbMid : bMid=b11 := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hpre11
    simpa only [List.getLastD_concat] using hh.symm
  have hpref11 : Q11=P11++[A] := by
    rw [hbMid] at hpre11
    exact (List.append_cancel_right hpre11).symm
  have hscan11 : exitCarry Q11 (lowInAt r 11)=j := by
    rw [hpref11,exit_append]
    rfl
  have hpairs : (b11=2 ∧ j=0) ∨ (b11=4 ∧ j=1) ∨ (b11=6 ∧ j=1) := by
    simpa only [hbMid,hscan11] using hMidPairs
  have hmiddle := middle_choices q b z b11 j u hchoices.1 hxz.2.2 rfl rfl hpairs
  have hu := u_options q b j u hmiddle
  have hw11 := existingCorridorMiddleWindow11 r (X 11) (X 12) h11
  rw [hs11] at hw11
  obtain ⟨P12,hP12⟩ := odd_window_split P11 [A,b11,5] (lowInAt r 11) 5
  have hs12 : X 12=P12++[B,u,10] := by
    have he := hP12.symm.trans hw11
    change P12++oddTail [A,b11,5] c11 5=X 12++[10] at he
    rw [odd_eleven A b11 c11 hA18 hb11 hc11] at he
    have hh : (P12++[B,u,10])++[10]=X 12++[10] := by
      simpa only [B,u,j,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hB18 : B≤18 := h12.1 B (by change B∈X 12; rw [hs12]; simp)
  let c12 := exitCarry P12 (lowInAt r 12)
  have hc12 : c12≤1 := prefix_bound 12 (by decide) (by decide) P12 _ hs12
  have hQ12' : X 12=Q12++[u,10] := by
    simpa only [hbMid,hscan11,u] using hQ12
  have hpref12 : Q12=P12++[B] := by
    have he : Q12++[u,10]=(P12++[B])++[u,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ12'.symm.trans hs12
    exact List.append_cancel_right he
  have hBreset : u=9 → (B+c12)/10=0 := by
    intro hu9
    have hb4 := nine_requires_four b11 j u hb11 hj rfl hu9
    have he := hMidReset (hbMid.trans hb4)
    rw [hpref12,exit_append] at he
    simpa only [exitCarry,c12] using he
  let K := (u+(B+c12)/10)%10+(B+(u+1)/10)%10
  let v := (u+(B+c12)/10)/10+(u+1)%10
  have hw12 := existingCorridorMiddleWindow12 r (X 12) (X 13) h12
  rw [hs12] at hw12
  obtain ⟨P13,hP13⟩ := even_window_split P12 [u,10] B
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hs13 : X 13=P13++[K,v] := by
    have he := hP13.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [B,u,10] c12 1 0=X 13++[2] at he
    rw [even_twelve B u c12 hB18 hu.2 hc12] at he
    have hh : (P13++[K,v])++[2]=X 13++[2] := by
      simpa only [K,v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hK18 : K≤18 := h13.1 K (by change K∈X 13; rw [hs13]; simp)
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := prefix_bound 13 (by decide) (by decide) P13 _ hs13
  have htwelve := twelve_formulas B c12 u K v hB18 hc12 rfl rfl hBreset
  have hv : v=0 ∨ v=5 := by
    rcases hu.1 with h4|h9|h13
    · exact Or.inr (htwelve.1 h4).2
    · exact Or.inl (htwelve.2.1 h9).2
    · exact Or.inr (htwelve.2.2 h13).2
  let qK := (K+c13)/10
  have hqK : qK≤1 := quotient_bit K c13 hK18 hc13
  let L := (K+c13)%10+K%10
  let w := 2*v+qK
  have hw13 := existingElevenWindow13 r (X 13) (X 14) h13
  rw [hs13] at hw13
  obtain ⟨P14,hP14⟩ := odd_window_split P13 [K,v] (lowInAt r 13) 2
  have hs14 : X 14=P14++[L,w] := by
    have he := hP14.symm.trans hw13
    change P14++oddTail [K,v] c13 2=X 14++[4] at he
    rw [odd_thirteen K v c13 hK18 hv hc13] at he
    have hh : (P14++[L,w])++[4]=X 14++[4] := by
      simpa only [L,w,qK,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hL18 : L≤18 := h14.1 L (by change L∈X 14; rw [hs14]; simp)
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := prefix_bound 14 (by decide) (by decide) P14 _ hs14
  have hs14cat : X 14=(P14++[L])++[w] := by
    simpa only [List.append_assoc,List.singleton_append] using hs14
  have hw14last := existingElevenWindow14 r (X 14) (X 15) h14
  rw [hs14cat] at hw14last
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw14last
  have hterminal : 4+(w+(L+c14)/10)/10+w%10=5 := by
    simpa only [existingEightOuterRawLast,Nat.add_zero,List.getLastD_concat,
      exit_append,exitCarry,c14] using hlast
  have hchoice := fourteen_choice v qK ((L+c14)/10) hv hqK
    (quotient_bit L c14 hL18 hc14) hterminal
  let a15 := if v=0 then 1+(L+c14)/10+L%10
    else (L+c14)/10+(L+1)%10
  have htail14 : evenTail [L,w] c14 0 4=[a15,5] := by
    rcases hchoice with ⟨hv0,hq1⟩|⟨hv5,hq0⟩
    · have hw : w=1 := by simp only [w,hv0,hq1,Nat.mul_zero,Nat.zero_add]
      rw [hw]
      simpa only [a15,hv0,ite_true] using even_fourteen_one L c14 hL18 hc14
    · have hw : w=10 := by simp only [w,hv5,hq0,Nat.reduceMul,Nat.add_zero]
      rw [hw]
      simpa only [a15,hv5,ite_false,show ¬(5:Nat)=0 by decide]
        using even_fourteen_ten L c14 hL18 hc14
  have hw14 := existingElevenWindow14 r (X 14) (X 15) h14
  rw [hs14] at hw14
  obtain ⟨P15,hP15⟩ := even_window_split P14 [w] L
    (lowInAt r 14) 0 4 (highAAt r 14)
  have hs15 : X 15=P15++[a15] := by
    have he := hP15.symm.trans hw14
    change P15++evenTail [L,w] c14 0 4=X 15++[5] at he
    rw [htail14] at he
    have hh : (P15++[a15])++[5]=X 15++[5] := by
      simpa only [List.append_assoc,List.singleton_append] using he
    exact (List.append_cancel_right hh).symm
  have h16 := hsteps 16 (by decide) (by decide)
  have h17 := hsteps 17 (by decide) (by decide)
  have h18 := hsteps 18 (by decide) (by decide)
  have ht15 := EightBulkSecondCropPredecessor.second_crop_source_terminal r
    (R 15) (R 16) (R 17) (R 18) (R 19) P15 a15 hs15 h15 h16 h17 h18
  have ha15 : a15=2 ∨ a15=4 ∨ a15=6 := by
    rcases ht15 with h2|h4|h6
    · exact Or.inl h2.1
    · exact Or.inr (Or.inl h4.1)
    · exact Or.inr (Or.inr h6.1)
  let route : EightBulkElevenPredecessorArithmetic.Route :=
    { D := D, c5 := c5, c6 := c6, c7 := c7, c8 := c8, c9 := c9,
      c10 := c10, c11 := c11, c12 := c12, c13 := c13, c14 := c14,
      q := q, t := t0, U := U, b := b, Y := Y, k := k9, T := T,
      A := A, B := B, K := K, L := L,
      D_ge := hD, D_le := hD18,
      c5_le := hc5, c6_le := hc6, c7_le := hc7, c8_le := hc8, c9_le := hc9,
      c10_le := hc10, c11_le := hc11, c12_le := hc12, c13_le := hc13,
      c14_le := hc14,
      t_le := ht018, Y_le := hY18, T_le := hT18, A_le := hA18,
      B_le := hB18, L_le := hL18,
      q_eq := rfl, t_eq := rfl, U_eq := rfl, b_eq := rfl, Y_eq := rfl,
      k_eq := by
        change a-10+(Y+c8)/10+(Y+1)%10=4+2*q+b+(Y+c8)/10+(Y+1)%10
        rw [subtract_a a q b rfl]
      k_zero := hkzero, T_eq := rfl,
      A_eq := by
        change z+(T+c10)/10+T%10=1+4*q+2*b+(T+c10)/10+T%10
        rw [hxz.2.2]
      B_eq := rfl, L_eq := rfl,
      late := by
        rcases hmiddle with ⟨hq0,hb0,hj0,hu4⟩|⟨hq0,hb1,hj1,hu9⟩|⟨hq1,hb0,hj1,hu13⟩
        · obtain ⟨hKform,hv5⟩ := htwelve.1 hu4
          have hqK0 := choice_at_five v qK hv5 hchoice
          have ha' : (L+c14)/10+(L+1)%10=2 ∨
              (L+c14)/10+(L+1)%10=4 ∨ (L+c14)/10+(L+1)%10=6 := by
            simpa [a15,hv5] using ha15
          exact Or.inl ⟨hq0,hb0,hj0,hKform,hqK0,ha'⟩
        · obtain ⟨hKform,hv0⟩ := htwelve.2.1 hu9
          have hqK1 := choice_at_zero v qK hv0 hchoice
          have ha' : 1+(L+c14)/10+L%10=2 ∨
              1+(L+c14)/10+L%10=4 ∨ 1+(L+c14)/10+L%10=6 := by
            simpa [a15,hv0] using ha15
          exact Or.inr (Or.inl ⟨hq0,hb1,hj1,hBreset hu9,hKform,hqK1,ha'⟩)
        · obtain ⟨hKform,hv5⟩ := htwelve.2.2 hu13
          have hqK0 := choice_at_five v qK hv5 hchoice
          have ha' : (L+c14)/10+(L+1)%10=2 ∨
              (L+c14)/10+(L+1)%10=4 ∨ (L+c14)/10+(L+1)%10=6 := by
            simpa [a15,hv5] using ha15
          exact Or.inr (Or.inr ⟨hq1,hb0,hj1,hKform,hqK0,ha'⟩) }
  exact EightBulkElevenPredecessorArithmetic.route_options route

#print axioms phase_five_eleven_predecessor_options
end NeutralNineCap.EightBulkElevenPredecessors
