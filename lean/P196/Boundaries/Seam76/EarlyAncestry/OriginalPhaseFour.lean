import P196.Boundaries.Seam76.EarlyAncestry.PhaseFourTailScalar

namespace N76FlexibleCaps.PhaseFourAncestry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false

def highCarry (a b c : Nat) : Nat := (a+(b+c/10)/10)/10

def highPrefix (P : List Nat) (a b c : Nat) : List Nat :=
  let H := norm 10 P.reverse (highCarry a b c)
  (1+H.2) :: H.1.reverse

def prefixWindow (P : List Nat) (a b c : Nat) : List Nat :=
  List.zipWith (· + ·) ((norm 10 P 0).1 ++ [(a+(norm 10 P 0).2)%10])
    (highPrefix P a b c)

def tailRows (P : List Nat) (a b c : Nat) : List Nat :=
  let l := (norm 10 P 0).2
  [(b+(a+l)/10)%10+(a+(b+c/10)/10)%10,
   (c+(b+(a+l)/10)/10)%10+(b+c/10)%10,
   (4+(c+(b+(a+l)/10)/10)/10)+c%10]

/-- This is the complete actual phase4 middle window, including discarded5.
Both normalization ports and source bounds are consequences of acceptance. -/
theorem phase4_actual_window (Q Z : List Nat)
    (he : mwedgeOK 10 (localEdge 4 Q Z)=true) :
    (∀ x ∈ Q, x≤18) ∧
    List.zipWith (· + ·) ((norm 10 Q 0).1++[4+(norm 10 Q 0).2])
      ((1+(norm 10 Q.reverse 0).2)::(norm 10 Q.reverse 0).1.reverse)=Z++[5] := by
  have hQ := ((accepted_iff_nextSeam 4 (by decide) _ _).mp he).1.1
  have hf := frames_checked ⟨4,by decide⟩
  have hl : lowInlet 4=0 := congrArg Frame.lowIn hf
  have hh : highInlet 4 0=0 := congrArg Frame.highIn hf
  have hlh0 : lowHead 4 0=[4] := congrArg Frame.lowHead0 hf
  have hlh1 : lowHead 4 1=[5] := congrArg Frame.lowHead1 hf
  have hhl0 : highLeft 4 0=[1] := congrArg Frame.highLeft0 hf
  have hhl1 : highLeft 4 1=[2] := congrArg Frame.highLeft1 hf
  have hhr0 : highRight 4 0=[] := congrArg Frame.highRight0 hf
  have hhr1 : highRight 4 1=[] := congrArg Frame.highRight1 hf
  have htl : targetLeft 4=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 4=[5] := congrArg Frame.targetRight hf
  have hlo : (norm 10 Q 0).2≤1 := norm_carry_le_one 10 (by decide) Q 0 hQ (by decide)
  have hhi : (norm 10 Q.reverse 0).2≤1 := norm_carry_le_one 10 (by decide) Q.reverse 0
    (fun x hx => hQ x (List.mem_reverse.mp hx)) (by decide)
  have hlhead : lowHead 4 (norm 10 Q 0).2=[4+(norm 10 Q 0).2] := by
    rcases (show (norm 10 Q 0).2=0 ∨ (norm 10 Q 0).2=1 by omega) with h0 | h1
    · simpa only [h0] using hlh0
    · simpa only [h1] using hlh1
  have hhleft : highLeft 4 (norm 10 Q.reverse 0).2=[1+(norm 10 Q.reverse 0).2] := by
    rcases (show (norm 10 Q.reverse 0).2=0 ∨ (norm 10 Q.reverse 0).2=1 by omega) with h0 | h1
    · simpa only [h0] using hhl0
    · simpa only [h1] using hhl1
  have hhright : highRight 4 (norm 10 Q 0).2=[] := by
    rcases (show (norm 10 Q 0).2=0 ∨ (norm 10 Q 0).2=1 by omega) with h0 | h1
    · simpa only [h0] using hhr0
    · simpa only [h1] using hhr1
  have hw := ((localEdge_iff_window_variable 4 (by decide) _ _ hQ).mp he).2.1
  unfold middleOut targetMiddle seamLow seamHigh at hw
  simp only [hl,hh,hlhead,hhleft,hhright,htl,htr,List.nil_append,List.append_nil,
    List.cons_append] at hw
  exact ⟨hQ,hw⟩

private theorem no_short_target (Q : List Nat)
    (he : mwedgeOK 10 (localEdge 4 Q [15,6])=true) : False := by
  obtain ⟨hQ,hw⟩ := phase4_actual_window Q [15,6] he
  have hlo : (norm 10 Q 0).2≤1 := norm_carry_le_one 10 (by decide) Q 0 hQ (by decide)
  have hhi : (norm 10 Q.reverse 0).2≤1 := norm_carry_le_one 10 (by decide) Q.reverse 0
    (fun x hx => hQ x (List.mem_reverse.mp hx)) (by decide)
  have hcoord : (List.zipWith (· + ·) ((norm 10 Q 0).1++[4+(norm 10 Q 0).2])
      ((1+(norm 10 Q.reverse 0).2)::(norm 10 Q.reverse 0).1.reverse))[0]?=some 15 := by
    rw [hw]
    rfl
  obtain ⟨x,y,hx,hy,hxy⟩ := List.getElem?_zipWith_eq_some.mp hcoord
  have hxmem := List.mem_of_getElem? hx
  have hx9 : x≤9 := by
    rcases List.mem_append.mp hxmem with hxmem | hxmem
    · have hd := norm_digit_lt 10 (by decide) Q 0 x hxmem
      omega
    · have hxx : x=4+(norm 10 Q 0).2 := by simpa only [List.mem_singleton] using hxmem
      omega
  change some (1+(norm 10 Q.reverse 0).2)=some y at hy
  have hyy := Option.some.inj hy
  change x+y=15 at hxy
  omega

/- The list decomposition is the existing structural last-three pattern;
the phase4 actual-window theorem above supplies the new physical rows. -/
private theorem source_last_three (Q : List Nat) (hlen : 3≤Q.length) :
    ∃ P a b c, Q=P++[a,b,c] := by
  have h0 : 3≤Q.reverse.length := by simpa only [List.length_reverse] using hlen
  obtain ⟨c,R1,hR1⟩ := List.exists_cons_of_length_pos (l := Q.reverse) (by omega)
  have h1 : 2≤R1.length := by
    have hh := congrArg List.length hR1
    simp only [List.length_cons] at hh
    omega
  obtain ⟨b,R2,hR2⟩ := List.exists_cons_of_length_pos (l := R1) (by omega)
  have h2 : 1≤R2.length := by
    have hh := congrArg List.length hR2
    simp only [List.length_cons] at hh
    omega
  obtain ⟨a,R3,hR3⟩ := List.exists_cons_of_length_pos (l := R2) (by omega)
  refine ⟨R3.reverse,a,b,c,?_⟩
  have hr : Q.reverse=c::b::a::R3 := by rw [hR1,hR2,hR3]
  have hh := congrArg List.reverse hr
  simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,
    List.cons_append,List.nil_append] using hh

private theorem project_three (P A : List Nat) (a b c : Nat)
    (he : mwedgeOK 10 (localEdge 4 (P++[a,b,c]) (A++[15,6]))=true) :
    A.length=P.length+1 ∧ (∀ x ∈ P++[a,b,c], x≤18) ∧
    prefixWindow P a b c=A ∧ tailRows P a b c=[15,6,5] := by
  obtain ⟨hQ,hw⟩ := phase4_actual_window (P++[a,b,c]) (A++[15,6]) he
  have hwlen := accepted_width_eq 4 (by decide) _ _ he
  have hlen : A.length=P.length+1 := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hwlen
    omega
  let l := (norm 10 P 0).2
  let L := (norm 10 P 0).1
  let cA := (a+l)/10
  let cB := (b+cA)/10
  let lA := (a+l)%10
  let lB := (b+cA)%10
  let lC := (c+cB)%10
  let lo := (c+cB)/10
  let kC := c/10
  let kB := (b+kC)/10
  let kA := (a+kB)/10
  let hC := c%10
  let hB := (b+kC)%10
  let hA := (a+kB)%10
  let hi := (norm 10 P.reverse kA).2
  let H := (1+hi) :: (norm 10 P.reverse kA).1.reverse
  have hlow : norm 10 (P++[a,b,c]) 0=(L++[lA,lB,lC],lo) := by
    rw [norm_append]
    rfl
  have hhigh : norm 10 (P++[a,b,c]).reverse 0=
      ([hC,hB,hA]++(norm 10 P.reverse kA).1,hi) := by
    rw [List.reverse_append,norm_append]
    rfl
  rw [hlow,hhigh] at hw
  have hw' : List.zipWith (· + ·)
      ((L++[lA])++[lB,lC,4+lo]) (H++[hA,hB,hC])=A++[15,6,5] := by
    simpa only [H,Prod.fst,Prod.snd,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hw
  have hpref : (L++[lA]).length=H.length := by simp [L,H,norm_length]
  rw [List.zipWith_append hpref] at hw'
  have hsplit := List.append_inj' hw' (by simp)
  exact ⟨hlen,hQ,hsplit.1,hsplit.2⟩

/-- Original acceptance gives all three actual suffix rows, at every width.
The possible two-coefficient target is excluded by its physical head bound. -/
theorem phase4_tail_projection (Q A : List Nat)
    (he : mwedgeOK 10 (localEdge 4 Q (A++[15,6]))=true) :
    ∃ P a b c, Q=P++[a,b,c] ∧ A.length=P.length+1 ∧
      (∀ x ∈ P++[a,b,c], x≤18) ∧
      prefixWindow P a b c=A ∧ tailRows P a b c=[15,6,5] := by
  have hA : 0<A.length := by
    cases A with
    | nil => exact False.elim (no_short_target Q he)
    | cons x xs => simp
  have hw := accepted_width_eq 4 (by decide) _ _ he
  have hlen : 3≤Q.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨P,a,b,c,hQ⟩ := source_last_three Q hlen
  subst Q
  exact ⟨P,a,b,c,rfl,project_three P A a b c he⟩

theorem phase4_source_tail (Q A : List Nat)
    (he : mwedgeOK 10 (localEdge 4 Q (A++[15,6]))=true) :
    ∃ P, Q=P++[9,5,1] ∨ Q=P++[9,5,10] := by
  obtain ⟨P,a,b,c,hQ,hAlen,hbound,hprefix,hrows⟩ := phase4_tail_projection Q A he
  have hP : ∀ x ∈ P, x≤18 := by
    intro x hx
    exact hbound x (List.mem_append_left _ hx)
  have ha : a≤18 := hbound a (by simp)
  have hb : b≤18 := hbound b (by simp)
  have hc : c≤18 := hbound c (by simp)
  let l := (norm 10 P 0).2
  have hl : l≤1 := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  dsimp only [tailRows] at hrows
  obtain ⟨h1,hrest1⟩ := List.cons.inj hrows
  obtain ⟨h2,hrest2⟩ := List.cons.inj hrest1
  have h3 := (List.cons.inj hrest2).1
  obtain ⟨rfl,rfl,hcChoice,hl1⟩ := phase4_tail_scalar a b c l ha hb hc hl h1 h2 h3
  refine ⟨P,?_⟩
  rcases hcChoice with rfl | rfl
  · exact Or.inl hQ
  · exact Or.inr hQ

/-- No three consecutive original edges2,3,4 reach any target ending15,6.
This reuses both earlier phase2/3 exclusions without any carry assumptions. -/
theorem no_three_edges_to_fifteen_six (Q2 Q3 Q4 A : List Nat)
    (h2 : mwedgeOK 10 (localEdge 2 Q2 Q3)=true)
    (h3 : mwedgeOK 10 (localEdge 3 Q3 Q4)=true)
    (h4 : mwedgeOK 10 (localEdge 4 Q4 (A++[15,6]))=true) : False := by
  obtain ⟨P,hQ4 | hQ4⟩ := phase4_source_tail Q4 A h4
  · apply PhaseThreeOldTailAncestry.no_two_edges_to_nine_five_one Q2 Q3 P h2
    simpa only [hQ4] using h3
  · have hform : P++[9,5,10]=(P++[9])++[5,10] := by simp [List.append_assoc]
    rw [hQ4,hform] at h3
    exact PhaseThreeAncestry.no_two_edges_to_last_five_ten Q2 Q3 (P++[9]) h2 h3

#print axioms phase4_actual_window
#print axioms phase4_tail_projection
#print axioms phase4_source_tail
#print axioms no_three_edges_to_fifteen_six
end N76FlexibleCaps.PhaseFourAncestry
