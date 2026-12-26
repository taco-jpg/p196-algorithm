import P196.Boundaries.Seam76.EarlyAncestry.PhaseThreeLastTen

namespace N76FlexibleCaps.PhaseTwoPairLimit
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false
set_option maxHeartbeats 2000000

def highPrefix (P : List Nat) (a b : Nat) : List Nat :=
  let H := norm 10 P.reverse ((a+(b+1)/10)/10)
  (4+H.2) :: H.1.reverse

def prefixWindow (P : List Nat) (a b : Nat) : List Nat :=
  List.zipWith (· + ·) ((norm 10 P 0).1 ++ [(a+(norm 10 P 0).2)%10])
    (highPrefix P a b)

def tailRows (P : List Nat) (a b : Nat) : List Nat :=
  let l := (norm 10 P 0).2
  [(b+(a+l)/10)%10+(a+(b+1)/10)%10,
   (b+(a+l)/10)/10+(b+1)%10]

private theorem border_two (b k : Nat) (hb : b≤18) (hk : k≤1)
    (hborder : (b+k)/10+(b+1)%10=2) : b=1 ∨ b=10 := by
  by_cases hsmall : b≤8
  · have hd : (b+k)/10=0 := by omega
    have hm : (b+1)%10=b+1 := by omega
    rw [hd,hm] at hborder
    omega
  · by_cases hnine : b=9
    · subst b
      change (9+k)/10=2 at hborder
      omega
    · have hd : (b+k)/10=1 := by omega
      have hm : (b+1)%10=b-9 := by omega
      rw [hd,hm] at hborder
      omega

/-- Actual last-window rows5,2 force a preceding low digit at least3. -/
theorem tail_five_low_ge_three (a b l : Nat)
    (ha : a≤18) (hb : b≤18) (hl : l≤1)
    (hrow : (b+(a+l)/10)%10+(a+(b+1)/10)%10=5)
    (hborder : (b+(a+l)/10)/10+(b+1)%10=2) :
    3≤(a+l)%10 := by
  let k := (a+l)/10
  have hk : k≤1 := by dsimp [k]; omega
  have ek : (a+l)/10=k := rfl
  change (b+k)%10+(a+(b+1)/10)%10=5 at hrow
  change (b+k)/10+(b+1)%10=2 at hborder
  have hbcase : b=1 ∨ b=10 := border_two b k hb hk hborder
  have hacase : a=4 ∨ a=13 := by
    rcases hbcase with rfl | rfl
    all_goals
      rcases (show k=0 ∨ k=1 by omega) with he | he <;>
        rw [he] at hrow ek <;> simp at hrow ek <;> omega
  rcases hacase with rfl | rfl <;> omega

/- The same structural append/zip pattern as OriginalPhaseTwo is used at
a two-coefficient cut, with a free final target coefficient. -/
private theorem source_last_two (Q : List Nat) (hlen : 2≤Q.length) :
    ∃ P a b, Q=P++[a,b] := by
  have h0 : 2≤Q.reverse.length := by simpa only [List.length_reverse] using hlen
  obtain ⟨b,R1,hR1⟩ := List.exists_cons_of_length_pos (l := Q.reverse) (by omega)
  have h1 : 1≤R1.length := by
    have hh := congrArg List.length hR1
    simp only [List.length_cons] at hh
    omega
  obtain ⟨a,R2,hR2⟩ := List.exists_cons_of_length_pos (l := R1) (by omega)
  refine ⟨R2.reverse,a,b,?_⟩
  have hr : Q.reverse=b::a::R2 := by rw [hR1,hR2]
  have hh := congrArg List.reverse hr
  simpa only [List.reverse_reverse,List.reverse_cons,List.append_assoc,
    List.cons_append,List.nil_append] using hh

private theorem project_two (P A : List Nat) (a b s t : Nat)
    (he : mwedgeOK 10 (localEdge 2 (P++[a,b]) (A++[s,t]))=true) :
    A.length=P.length ∧ (∀ x ∈ P++[a,b], x≤18) ∧
    prefixWindow P a b=A++[s] ∧ tailRows P a b=[t,2] := by
  have hQ := ((accepted_iff_nextSeam 2 (by decide) _ _).mp he).1.1
  have hwlen := accepted_width_eq 2 (by decide) _ _ he
  have hlen : A.length=P.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hwlen
    omega
  let l := (norm 10 P 0).2
  let L := (norm 10 P 0).1
  let cA := (a+l)/10
  let lA := (a+l)%10
  let lB := (b+cA)%10
  let lo := (b+cA)/10
  let kB := (b+1)/10
  let kA := (a+kB)/10
  let hB := (b+1)%10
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
  have hlow : seamLow 2 (P++[a,b])=(L++[lA,lB],lo) := by
    unfold seamLow
    rw [hl,norm_append]
    rfl
  have hhigh : seamHigh 2 (P++[a,b])=([hB,hA]++(norm 10 P.reverse kA).1,hi) := by
    unfold seamHigh
    rw [hh,List.reverse_append,norm_append]
    rfl
  have hlo : lo≤1 := by
    have hb := seamLow_exit_le 2 (P++[a,b]) hQ
    simpa only [hlow,Prod.snd] using hb
  have hhi : hi≤1 := by
    have hb := seamHigh_exit_le 2 (P++[a,b]) hQ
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
      ((L++[lA])++[lB,lo]) (H++[hA,hB])=(A++[s])++[t,2] := by
    simpa only [H,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hw
  have hpref : (L++[lA]).length=H.length := by simp [L,H,norm_length]
  rw [List.zipWith_append hpref] at hw'
  have hsplit := List.append_inj' hw' (by simp)
  exact ⟨hlen,hQ,hsplit.1,hsplit.2⟩

theorem phase2_pair_projection (Q A : List Nat) (s t : Nat)
    (he : mwedgeOK 10 (localEdge 2 Q (A++[s,t]))=true) :
    ∃ P a b, Q=P++[a,b] ∧ A.length=P.length ∧
      (∀ x ∈ P++[a,b], x≤18) ∧
      prefixWindow P a b=A++[s] ∧ tailRows P a b=[t,2] := by
  have hw := accepted_width_eq 2 (by decide) _ _ he
  have hlen : 2≤Q.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨P,a,b,hQ⟩ := source_last_two Q hlen
  subst Q
  exact ⟨P,a,b,rfl,project_two P A a b s t he⟩

/-- Original phase2 cannot put0,1,or2 immediately before a final5. -/
theorem phase2_previous_of_last_five_ge_three (Q A : List Nat) (s : Nat)
    (he : mwedgeOK 10 (localEdge 2 Q (A++[s,5]))=true) : 3≤s := by
  obtain ⟨P,a,b,hQ,hAlen,hbound,hprefix,hrows⟩ := phase2_pair_projection Q A s 5 he
  have hP : ∀ x ∈ P, x≤18 := by
    intro x hx
    exact hbound x (List.mem_append_left _ hx)
  have ha : a≤18 := hbound a (by simp)
  have hb : b≤18 := hbound b (by simp)
  let l := (norm 10 P 0).2
  have hl : l≤1 := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  dsimp only [tailRows] at hrows
  obtain ⟨h1,hrest⟩ := List.cons.inj hrows
  have h2 := (List.cons.inj hrest).1
  have hlow3 : 3≤(a+l)%10 := tail_five_low_ge_three a b l ha hb hl h1 h2
  have hcoord : (prefixWindow P a b)[P.length]?=some s := by
    rw [hprefix,List.getElem?_append_right (by omega)]
    simp [hAlen]
  unfold prefixWindow at hcoord
  obtain ⟨x,y,hx,hy,hxy⟩ := List.getElem?_zipWith_eq_some.mp hcoord
  have hlow : ((norm 10 P 0).1++[(a+l)%10])[P.length]?=some ((a+l)%10) := by
    rw [List.getElem?_append_right (by simp [norm_length])]
    simp [norm_length]
  have hxx : (a+l)%10=x := by
    rw [hlow] at hx
    exact Option.some.inj hx
  change x+y=s at hxy
  omega

theorem phase2_small_before_five_impossible (Q A : List Nat) (s : Nat) (hs : s≤2) :
    mwedgeOK 10 (localEdge 2 Q (A++[s,5]))≠true := by
  intro he
  have hb := phase2_previous_of_last_five_ge_three Q A s he
  omega

/-- The terminal10 phase3 construction has exact source tail2,5. Its
phase3 acceptance remains valid, but original phase2 entry is impossible. -/
theorem last10_source_no_phase2_predecessor (Q R : List Nat) :
    mwedgeOK 10 (localEdge 2 Q (PhaseThreeLastTen.source R))≠true := by
  have hform : PhaseThreeLastTen.source R=
      ([10,10,14,0]++(R++[14,13,1,3,17,14]))++[2,5] := by
    simp [PhaseThreeLastTen.source,List.append_assoc]
  rw [hform]
  exact phase2_small_before_five_impossible Q
    ([10,10,14,0]++(R++[14,13,1,3,17,14])) 2 (by decide)

#print axioms tail_five_low_ge_three
#print axioms phase2_pair_projection
#print axioms phase2_previous_of_last_five_ge_three
#print axioms phase2_small_before_five_impossible
#print axioms last10_source_no_phase2_predecessor
end N76FlexibleCaps.PhaseTwoPairLimit
