import P196.Boundaries.Seam76.EarlyAncestry.OriginalPhaseFour

namespace N76FlexibleCaps.PhaseFiveAncestry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false

theorem last_ten_thirteen_scalar (a b l : Nat)
    (ha : a≤18) (hb : b≤18) (hl : l≤1)
    (h1 : (a+l)%10+(a+b/10)%10=10)
    (h2 : (b+(a+l)/10)%10+b%10=13)
    (hzero : (b+(a+l)/10)/10=0) : a=15 ∧ b=6 ∧ l=0 := by
  let k := (a+l)/10
  have hk : k≤1 := by dsimp [k]; omega
  change (b+k)/10=0 at hzero
  change (b+k)%10+b%10=13 at h2
  have hb9 : b≤9 := by omega
  have hbm : b%10=b := by omega
  have hbk : (b+k)%10=b+k := by omega
  rw [hbm,hbk] at h2
  have hbval : b=6 ∧ k=1 := by omega
  obtain ⟨rfl,hk1⟩ := hbval
  have had : (a+l)/10=1 := hk1
  have ha9 : 9≤a := by omega
  have hrow : (a+l)%10+a%10=10 := by
    simpa only [show 6/10=0 from rfl,Nat.add_zero] using h1
  by_cases haeq : a=9
  · have hl1 : l=1 := by omega
    subst a
    subst l
    contradiction
  · have ha10 : 10≤a := by omega
    have had0 : a/10=1 := by omega
    omega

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

/- The normalized prefix and suffix-row definitions are imported unchanged
from phase3. Only this original phase5 physical-window adapter is new. -/
private theorem project_two (P A : List Nat) (a b s t : Nat)
    (he : mwedgeOK 10 (localEdge 5 (P++[a,b]) (A++[s,t]))=true) :
    A.length=P.length ∧ (∀ x ∈ P++[a,b], x≤18) ∧
    PhaseThreeAncestry.prefixPair P a b=A ∧
    PhaseThreeAncestry.lastRows P a b=[s,t,4] := by
  have hQ := ((accepted_iff_nextSeam 5 (by decide) _ _).mp he).1.1
  have hwlen := accepted_width_eq 5 (by decide) _ _ he
  have hlen : A.length=P.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hwlen
    omega
  let l := (norm 10 P 1).2
  let L := (norm 10 P 1).1
  let lA := (a+l)%10
  let lB := (b+(a+l)/10)%10
  let lo := (b+(a+l)/10)/10
  let kA := (a+b/10)/10
  let hA := (a+b/10)%10
  let hB := b%10
  let hi := (norm 10 P.reverse kA).2
  let H := (norm 10 P.reverse kA).1.reverse
  have hf := frames_checked ⟨5,by decide⟩
  have hl : lowInlet 5=1 := congrArg Frame.lowIn hf
  have hh : highInlet 5 0=0 := congrArg Frame.highIn hf
  have hlh0 : lowHead 5 0=[5] := congrArg Frame.lowHead0 hf
  have hlh1 : lowHead 5 1=[6] := congrArg Frame.lowHead1 hf
  have hhl0 : highLeft 5 0=[] := congrArg Frame.highLeft0 hf
  have hhl1 : highLeft 5 1=[] := congrArg Frame.highLeft1 hf
  have hhr0 : highRight 5 0=[5] := congrArg Frame.highRight0 hf
  have hhr1 : highRight 5 1=[5] := congrArg Frame.highRight1 hf
  have htl : targetLeft 5=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 5=[10] := congrArg Frame.targetRight hf
  have hlow : seamLow 5 (P++[a,b])=(L++[lA,lB],lo) := by
    unfold seamLow
    rw [hl,norm_append]
    rfl
  have hhigh : seamHigh 5 (P++[a,b])=([hB,hA]++(norm 10 P.reverse kA).1,hi) := by
    unfold seamHigh
    rw [hh,List.reverse_append,norm_append]
    rfl
  have hlo : lo≤1 := by
    have hb := seamLow_exit_le 5 (P++[a,b]) hQ
    simpa only [hlow,Prod.snd] using hb
  have hhi : hi≤1 := by
    have hb := seamHigh_exit_le 5 (P++[a,b]) hQ
    simpa only [hhigh,Prod.snd] using hb
  have hlhead : lowHead 5 lo=[5+lo] := by
    rcases (show lo=0 ∨ lo=1 by omega) with h0 | h1
    · simpa only [h0] using hlh0
    · simpa only [h1] using hlh1
  have hhleft : highLeft 5 hi=[] := by
    rcases (show hi=0 ∨ hi=1 by omega) with h0 | h1
    · simpa only [h0] using hhl0
    · simpa only [h1] using hhl1
  have hhright : highRight 5 lo=[5] := by
    rcases (show lo=0 ∨ lo=1 by omega) with h0 | h1
    · simpa only [h0] using hhr0
    · simpa only [h1] using hhr1
  have hw := ((localEdge_iff_window_variable 5 (by decide) _ _ hQ).mp he).2.1
  unfold middleOut targetMiddle at hw
  simp only [hlow,hhigh,Prod.fst,Prod.snd,hlhead,hhleft,hhright,htl,htr,
    List.nil_append,List.append_nil] at hw
  have hw' : List.zipWith (· + ·)
      (L++[lA,lB,5+lo]) (H++[hA,hB,5])=A++[s,t,10] := by
    simpa only [H,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hw
  have hpref : L.length=H.length := by simp [L,H,norm_length]
  rw [List.zipWith_append hpref] at hw'
  have hsplit := List.append_inj' hw' (by simp)
  have hrows : [lA+hA,lB+hB,(5+lo)+5]=[s,t,10] := hsplit.2
  obtain ⟨h1,hrest1⟩ := List.cons.inj hrows
  obtain ⟨h2,hrest2⟩ := List.cons.inj hrest1
  have h3 := (List.cons.inj hrest2).1
  have hlast : (2+lo)+2=4 := by omega
  refine ⟨hlen,hQ,hsplit.1,?_⟩
  change [lA+hA,lB+hB,(2+lo)+2]=[s,t,4]
  rw [h1,h2,hlast]

/-- Phase5 uses the same actual normalized pair as phase3, while its
discarded10 supplies the corresponding zero-exit row. -/
theorem phase5_pair_projection (Q A : List Nat) (s t : Nat)
    (he : mwedgeOK 10 (localEdge 5 Q (A++[s,t]))=true) :
    ∃ P a b, Q=P++[a,b] ∧ A.length=P.length ∧
      (∀ x ∈ P++[a,b], x≤18) ∧ PhaseThreeAncestry.prefixPair P a b=A ∧
      PhaseThreeAncestry.lastRows P a b=[s,t,4] := by
  have hw := accepted_width_eq 5 (by decide) _ _ he
  have hlen : 2≤Q.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨P,a,b,hQ⟩ := source_last_two Q hlen
  subst Q
  exact ⟨P,a,b,rfl,project_two P A a b s t he⟩

theorem phase5_source_tail (Q A : List Nat)
    (he : mwedgeOK 10 (localEdge 5 Q (A++[10,13]))=true) :
    ∃ P, Q=P++[15,6] := by
  obtain ⟨P,a,b,hQ,hAlen,hbound,hprefix,hrows⟩ := phase5_pair_projection Q A 10 13 he
  have hP : ∀ x ∈ P, x≤18 := by
    intro x hx
    exact hbound x (List.mem_append_left _ hx)
  have ha : a≤18 := hbound a (by simp)
  have hb : b≤18 := hbound b (by simp)
  let l := (norm 10 P 1).2
  have hl : l≤1 := norm_carry_le_one 10 (by decide) P 1 hP (by decide)
  dsimp only [PhaseThreeAncestry.lastRows] at hrows
  obtain ⟨h1,hrest1⟩ := List.cons.inj hrows
  obtain ⟨h2,hrest2⟩ := List.cons.inj hrest1
  have h3 := (List.cons.inj hrest2).1
  have hzero : (b+(a+l)/10)/10=0 := by omega
  obtain ⟨rfl,rfl,hl0⟩ := last_ten_thirteen_scalar a b l ha hb hl h1 h2 hzero
  exact ⟨P,hQ⟩

/-- No four consecutive original edges2,3,4,5 reach a word ending10,13. -/
theorem no_four_edges_to_ten_thirteen (Q2 Q3 Q4 Q5 A : List Nat)
    (h2 : mwedgeOK 10 (localEdge 2 Q2 Q3)=true)
    (h3 : mwedgeOK 10 (localEdge 3 Q3 Q4)=true)
    (h4 : mwedgeOK 10 (localEdge 4 Q4 Q5)=true)
    (h5 : mwedgeOK 10 (localEdge 5 Q5 (A++[10,13]))=true) : False := by
  obtain ⟨P,hQ5⟩ := phase5_source_tail Q5 A h5
  apply PhaseFourAncestry.no_three_edges_to_fifteen_six Q2 Q3 Q4 P h2 h3
  simpa only [hQ5] using h4

#print axioms last_ten_thirteen_scalar
#print axioms phase5_pair_projection
#print axioms phase5_source_tail
#print axioms no_four_edges_to_ten_thirteen
end N76FlexibleCaps.PhaseFiveAncestry
