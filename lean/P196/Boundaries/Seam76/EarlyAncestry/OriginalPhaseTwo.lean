import P196.Boundaries.Seam76.EarlyAncestry.PhaseTwoScalar

namespace N76FlexibleCaps.PhaseTwoEntryLimit
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false
set_option maxHeartbeats 2000000

def highCarry (a b c : Nat) : Nat := (a+(b+(c+1)/10)/10)/10

def highPrefix (P : List Nat) (a b c : Nat) : List Nat :=
  let H := norm 10 P.reverse (highCarry a b c)
  (4+H.2) :: H.1.reverse

def prefixWindow (P : List Nat) (a b c : Nat) : List Nat :=
  List.zipWith (· + ·) ((norm 10 P 0).1 ++ [(a+(norm 10 P 0).2)%10])
    (highPrefix P a b c)

def tailRows (P : List Nat) (a b c : Nat) : List Nat :=
  let l := (norm 10 P 0).2
  [(b+(a+l)/10)%10+(a+(b+(c+1)/10)/10)%10,
   (c+(b+(a+l)/10)/10)%10+(b+(c+1)/10)%10,
   (c+(b+(a+l)/10)/10)/10+(c+1)%10]

/- The structural decomposition and equal-length zip splitting follow the
earlier OriginalProjection adapter. The frame2 border and three scalar
rows here are different; no earlier scalar exclusion is re-proved. -/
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

private theorem project_three (P A : List Nat) (a b c s : Nat)
    (he : mwedgeOK 10 (localEdge 2 (P++[a,b,c]) (A++[s,12,0]))=true) :
    A.length=P.length ∧ (∀ x ∈ P++[a,b,c], x≤18) ∧
    prefixWindow P a b c=A++[s] ∧ tailRows P a b c=[12,0,2] := by
  have hQ := ((accepted_iff_nextSeam 2 (by decide) _ _).mp he).1.1
  have hwlen := accepted_width_eq 2 (by decide) _ _ he
  have hlen : A.length=P.length := by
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
  let kC := (c+1)/10
  let kB := (b+kC)/10
  let kA := (a+kB)/10
  let hC := (c+1)%10
  let hB := (b+kC)%10
  let hA := (a+kB)%10
  let hi := (norm 10 P.reverse kA).2
  let H := (4+hi) :: (norm 10 P.reverse kA).1.reverse
  have hf := frames_checked ⟨2,by decide⟩
  have hl : lowInlet 2=0 := congrArg Frame.lowIn hf
  have hh : highInlet 2 0=1 := congrArg Frame.highIn hf
  have hlh0 : lowHead 2 0=[0] := congrArg Frame.lowHead0 hf
  have hlh1 : lowHead 2 1=[1] := congrArg Frame.lowHead1 hf
  have hhl0 : highLeft 2 0=[4] := congrArg Frame.highLeft0 hf
  have hhl1 : highLeft 2 1=[5] := congrArg Frame.highLeft1 hf
  have hhr0 : highRight 2 0=[] := congrArg Frame.highRight0 hf
  have hhr1 : highRight 2 1=[] := congrArg Frame.highRight1 hf
  have htl : targetLeft 2=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 2=[2] := congrArg Frame.targetRight hf
  have hlow : seamLow 2 (P++[a,b,c])=(L++[lA,lB,lC],lo) := by
    unfold seamLow
    rw [hl,norm_append]
    rfl
  have hhigh : seamHigh 2 (P++[a,b,c])=
      ([hC,hB,hA]++(norm 10 P.reverse kA).1,hi) := by
    unfold seamHigh
    rw [hh,List.reverse_append,norm_append]
    rfl
  have hlo : lo≤1 := by
    have hb := seamLow_exit_le 2 (P++[a,b,c]) hQ
    simpa only [hlow,Prod.snd] using hb
  have hhi : hi≤1 := by
    have hb := seamHigh_exit_le 2 (P++[a,b,c]) hQ
    simpa only [hhigh,Prod.snd] using hb
  have hlhead : lowHead 2 lo=[lo] := by
    rcases (show lo=0 ∨ lo=1 by omega) with h0 | h1
    · simpa only [h0] using hlh0
    · simpa only [h1] using hlh1
  have hhleft : highLeft 2 hi=[4+hi] := by
    rcases (show hi=0 ∨ hi=1 by omega) with h0 | h1
    · simpa only [h0] using hhl0
    · simpa only [h1] using hhl1
  have hhright : highRight 2 lo=[] := by
    rcases (show lo=0 ∨ lo=1 by omega) with h0 | h1
    · simpa only [h0] using hhr0
    · simpa only [h1] using hhr1
  have hw := ((localEdge_iff_window_variable 2 (by decide) _ _ hQ).mp he).2.1
  unfold middleOut targetMiddle at hw
  simp only [hlow,hhigh,Prod.fst,Prod.snd,hlhead,hhleft,hhright,htl,htr,
    List.nil_append,List.append_nil] at hw
  have hw' : List.zipWith (· + ·)
      ((L++[lA])++[lB,lC,lo]) (H++[hA,hB,hC])=(A++[s])++[12,0,2] := by
    simpa only [H,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hw
  have hpref : (L++[lA]).length=H.length := by simp [L,H,norm_length]
  rw [List.zipWith_append hpref] at hw'
  have hsplit := List.append_inj' hw' (by simp)
  exact ⟨hlen,hQ,hsplit.1,hsplit.2⟩

/-- Original acceptance supplies the full prefix and all three actual rows;
source bounds and matching widths are consequences, not premises. -/
theorem phase2_projection (Q A : List Nat) (s : Nat)
    (he : mwedgeOK 10 (localEdge 2 Q (A++[s,12,0]))=true) :
    ∃ P a b c, Q=P++[a,b,c] ∧ A.length=P.length ∧
      (∀ x ∈ P++[a,b,c], x≤18) ∧
      prefixWindow P a b c=A++[s] ∧ tailRows P a b c=[12,0,2] := by
  have hw := accepted_width_eq 2 (by decide) _ _ he
  have hlen : 3≤Q.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨P,a,b,c,hQ⟩ := source_last_three Q hlen
  subst Q
  exact ⟨P,a,b,c,rfl,project_three P A a b c s he⟩

/-- An original phase2 target ending s,12,0 must have s at most12. -/
theorem phase2_target_s120_le_twelve (Q A : List Nat) (s : Nat)
    (he : mwedgeOK 10 (localEdge 2 Q (A++[s,12,0]))=true) : s≤12 := by
  obtain ⟨P,a,b,c,hQ,hAlen,hbound,hprefix,hrows⟩ := phase2_projection Q A s he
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
  obtain ⟨rfl,rfl,rfl⟩ := phase2_tail_scalar a b c l ha hb hc hl h1 h2 h3
  have hY : ∀ y ∈ highPrefix P 2 9 10, y≤9 := by
    intro y hy
    change y ∈ (4+(norm 10 P.reverse 0).2) :: (norm 10 P.reverse 0).1.reverse at hy
    rcases List.mem_cons.mp hy with rfl | hy
    · have hc := norm_carry_le_one 10 (by decide) P.reverse 0
        (fun x hx => hP x (List.mem_reverse.mp hx)) (by decide)
      omega
    · have hd := norm_digit_lt 10 (by decide) P.reverse 0 y (List.mem_reverse.mp hy)
      omega
  have hcoord : (prefixWindow P 2 9 10)[P.length]?=some s := by
    rw [hprefix,List.getElem?_append_right (by omega)]
    simp [hAlen]
  unfold prefixWindow at hcoord
  obtain ⟨x,y,hx,hy,hxy⟩ := List.getElem?_zipWith_eq_some.mp hcoord
  have hlow : ((norm 10 P 0).1++[(2+l)%10])[P.length]?=some ((2+l)%10) := by
    rw [List.getElem?_append_right (by simp [norm_length])]
    simp [norm_length]
  have hxx : (2+l)%10=x := by
    rw [hlow] at hx
    exact Option.some.inj hx
  have hy9 := hY y (List.mem_of_getElem? hy)
  change x+y=s at hxy
  omega

theorem phase2_large_s120_impossible (Q A : List Nat) (s : Nat) (hs : 13≤s) :
    mwedgeOK 10 (localEdge 2 Q (A++[s,12,0]))≠true := by
  intro he
  have hb := phase2_target_s120_le_twelve Q A s he
  omega

/-- The constructed phase3 source remains an original phase3 witness, but
its exact terminal14,12,0 prevents original phase2 entry into that source. -/
theorem phase3_source_no_phase2_predecessor (Q R : List Nat) :
    mwedgeOK 10 (localEdge 2 Q (PhaseThreeEntry.source R))≠true := by
  have hform : PhaseThreeEntry.source R=
      ([10,10,14,0]++(R++[4,13,11,3,7]))++[14,12,0] := by
    simp [PhaseThreeEntry.source,List.append_assoc]
  rw [hform]
  exact phase2_large_s120_impossible Q ([10,10,14,0]++(R++[4,13,11,3,7])) 14 (by decide)

#print axioms phase2_projection
#print axioms phase2_target_s120_le_twelve
#print axioms phase2_large_s120_impossible
#print axioms phase3_source_no_phase2_predecessor
end N76FlexibleCaps.PhaseTwoEntryLimit
