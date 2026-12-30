import P196.Boundaries.Seam76.EarlyResetEntryLimit.PhaseFourResetScalar

namespace N76FlexibleCaps.EarlyRepairLimits
open Agent120.Neutral MovingWall N76CycleLift N76Construction
set_option Elab.async false

def highCarry (a b c d : Nat) : Nat := (a+(b+(c+d/10)/10)/10)/10

def highPrefix (P : List Nat) (a b c d : Nat) : List Nat :=
  let H := norm 10 P.reverse (highCarry a b c d)
  (1+H.2) :: H.1.reverse

def prefixWindow (P : List Nat) (a b c d : Nat) : List Nat :=
  List.zipWith (·+·) ((norm 10 P 0).1++[(a+(norm 10 P 0).2)%10])
    (highPrefix P a b c d)

def tailRows (P : List Nat) (a b c d : Nat) : List Nat :=
  let l := (norm 10 P 0).2
  [(b+(a+l)/10)%10+(a+(b+(c+d/10)/10)/10)%10,
   (c+(b+(a+l)/10)/10)%10+(b+(c+d/10)/10)%10,
   (d+(c+(b+(a+l)/10)/10)/10)%10+(c+d/10)%10,
   (4+(d+(c+(b+(a+l)/10)/10)/10)/10)+d%10]

private theorem source_last_four (Q : List Nat) (hlen : 4≤Q.length) :
    ∃ P a b c d, Q=P++[a,b,c,d] := by
  have h0 : 4≤Q.reverse.length := by simpa only [List.length_reverse] using hlen
  obtain ⟨d,R1,hR1⟩ := List.exists_cons_of_length_pos (l := Q.reverse) (by omega)
  have h1 : 3≤R1.length := by
    have hh := congrArg List.length hR1
    simp only [List.length_cons] at hh
    omega
  obtain ⟨c,R2,hR2⟩ := List.exists_cons_of_length_pos (l := R1) (by omega)
  have h2 : 2≤R2.length := by
    have hh := congrArg List.length hR2
    simp only [List.length_cons] at hh
    omega
  obtain ⟨b,R3,hR3⟩ := List.exists_cons_of_length_pos (l := R2) (by omega)
  have h3 : 1≤R3.length := by
    have hh := congrArg List.length hR3
    simp only [List.length_cons] at hh
    omega
  obtain ⟨a,R4,hR4⟩ := List.exists_cons_of_length_pos (l := R3) (by omega)
  refine ⟨R4.reverse,a,b,c,d,?_⟩
  have hr : Q.reverse=d::c::b::a::R4 := by rw [hR1,hR2,hR3,hR4]
  have hh := congrArg List.reverse hr
  simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,
    List.cons_append,List.nil_append] using hh

private theorem project_four (P A : List Nat) (a b c d s : Nat)
    (he : mwedgeOK 10 (localEdge 4 (P++[a,b,c,d]) (A++[s,11,0,2]))=true) :
    A.length=P.length ∧ (∀ x ∈ P++[a,b,c,d],x≤18) ∧
    prefixWindow P a b c d=A++[s] ∧ tailRows P a b c d=[11,0,2,5] := by
  obtain ⟨hQ,hw⟩ := PhaseFourAncestry.phase4_actual_window (P++[a,b,c,d]) (A++[s,11,0,2]) he
  have hwlen := accepted_width_eq 4 (by decide) _ _ he
  have hlen : A.length=P.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hwlen
    omega
  let l := (norm 10 P 0).2
  let L := (norm 10 P 0).1
  let cA := (a+l)/10
  let cB := (b+cA)/10
  let cC := (c+cB)/10
  let lA := (a+l)%10
  let lB := (b+cA)%10
  let lC := (c+cB)%10
  let lD := (d+cC)%10
  let lo := (d+cC)/10
  let kD := d/10
  let kC := (c+kD)/10
  let kB := (b+kC)/10
  let kA := (a+kB)/10
  let hD := d%10
  let hC := (c+kD)%10
  let hB := (b+kC)%10
  let hA := (a+kB)%10
  let hi := (norm 10 P.reverse kA).2
  let H := (1+hi)::(norm 10 P.reverse kA).1.reverse
  have hlow : norm 10 (P++[a,b,c,d]) 0=(L++[lA,lB,lC,lD],lo) := by
    rw [norm_append]
    rfl
  have hhigh : norm 10 (P++[a,b,c,d]).reverse 0=
      ([hD,hC,hB,hA]++(norm 10 P.reverse kA).1,hi) := by
    rw [List.reverse_append,norm_append]
    rfl
  rw [hlow,hhigh] at hw
  have hw' : List.zipWith (·+·)
      ((L++[lA])++[lB,lC,lD,4+lo]) (H++[hA,hB,hC,hD])=(A++[s])++[11,0,2,5] := by
    simpa only [H,Prod.fst,Prod.snd,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hw
  have hpref : (L++[lA]).length=H.length := by simp [L,H,norm_length]
  rw [List.zipWith_append hpref] at hw'
  have hsplit := List.append_inj' hw' (by simp)
  exact ⟨hlen,hQ,hsplit.1,hsplit.2⟩

/-- Four-tail extraction reuses the frozen general actual phase4 window;
the physical checker and its frame are not rederived here. -/
theorem phase4_reset_projection (Q A : List Nat) (s : Nat)
    (he : mwedgeOK 10 (localEdge 4 Q (A++[s,11,0,2]))=true) :
    ∃ P a b c d, Q=P++[a,b,c,d] ∧ A.length=P.length ∧
      (∀ x ∈ P++[a,b,c,d],x≤18) ∧
      prefixWindow P a b c d=A++[s] ∧ tailRows P a b c d=[11,0,2,5] := by
  have hw := accepted_width_eq 4 (by decide) _ _ he
  have hlen : 4≤Q.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨P,a,b,c,d,hQ⟩ := source_last_four Q hlen
  subst Q
  exact ⟨P,a,b,c,d,rfl,project_four P A a b c d s he⟩

theorem phase4_target_s1102_le_eleven (Q A : List Nat) (s : Nat)
    (he : mwedgeOK 10 (localEdge 4 Q (A++[s,11,0,2]))=true) : s≤11 := by
  obtain ⟨P,a,b,c,d,hQ,hAlen,hbound,hprefix,hrows⟩ := phase4_reset_projection Q A s he
  have hP : ∀ x ∈ P,x≤18 := by
    intro x hx
    exact hbound x (List.mem_append_left _ hx)
  have ha : a≤18 := hbound a (by simp)
  have hb : b≤18 := hbound b (by simp)
  have hc : c≤18 := hbound c (by simp)
  have hd : d≤18 := hbound d (by simp)
  let l := (norm 10 P 0).2
  have hl : l≤1 := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  dsimp only [tailRows] at hrows
  obtain ⟨h1,hrest1⟩ := List.cons.inj hrows
  obtain ⟨h2,hrest2⟩ := List.cons.inj hrest1
  obtain ⟨h3,hrest3⟩ := List.cons.inj hrest2
  have h4 := (List.cons.inj hrest3).1
  obtain ⟨rfl,rfl,rfl,hdChoice⟩ := phase4_reset_tail_scalar a b c d l ha hb hc hd hl h1 h2 h3 h4
  have hk0 : highCarry 1 9 10 d=0 := by unfold highCarry; omega
  have hY : ∀ y ∈ highPrefix P 1 9 10 d,y≤9 := by
    intro y hy
    change y ∈ (1+(norm 10 P.reverse (highCarry 1 9 10 d)).2)::
      (norm 10 P.reverse (highCarry 1 9 10 d)).1.reverse at hy
    rw [hk0] at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have hh := norm_carry_le_one 10 (by decide) P.reverse 0
        (fun x hx => hP x (List.mem_reverse.mp hx)) (by decide)
      omega
    · have hh := norm_digit_lt 10 (by decide) P.reverse 0 y (List.mem_reverse.mp hy)
      omega
  have hcoord : (prefixWindow P 1 9 10 d)[P.length]?=some s := by
    rw [hprefix,List.getElem?_append_right (by omega)]
    simp [hAlen]
  unfold prefixWindow at hcoord
  obtain ⟨x,y,hx,hy,hxy⟩ := List.getElem?_zipWith_eq_some.mp hcoord
  have hlow : ((norm 10 P 0).1++[(1+l)%10])[P.length]?=some ((1+l)%10) := by
    rw [List.getElem?_append_right (by simp [norm_length])]
    simp [norm_length]
  have hxx : (1+l)%10=x := by
    rw [hlow] at hx
    exact Option.some.inj hx
  have hy9 := hY y (List.mem_of_getElem? hy)
  change x+y=s at hxy
  omega

theorem phase4_large_s1102_impossible (Q A : List Nat) (s : Nat) (hs : 12≤s) :
    mwedgeOK 10 (localEdge 4 Q (A++[s,11,0,2]))≠true := by
  intro he
  have h := phase4_target_s1102_le_eleven Q A s he
  omega

theorem planned_phase5_source_no_original4 (Q W : List Nat) :
    mwedgeOK 10 (localEdge 4 Q
      ([3,4,11,9,3,10]++(W++[10,10,0,13,11,0,2])))≠true := by
  have hform : [3,4,11,9,3,10]++(W++[10,10,0,13,11,0,2])=
      ([3,4,11,9,3,10]++(W++[10,10,0]))++[13,11,0,2] := by
    simp [List.append_assoc]
  rw [hform]
  exact phase4_large_s1102_impossible Q _ 13 (by decide)

#print axioms phase4_reset_projection
#print axioms phase4_target_s1102_le_eleven
#print axioms phase4_large_s1102_impossible
#print axioms planned_phase5_source_no_original4
end N76FlexibleCaps.EarlyRepairLimits
