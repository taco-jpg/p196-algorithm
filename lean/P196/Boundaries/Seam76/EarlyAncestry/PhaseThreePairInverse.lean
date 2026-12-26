import P196.Boundaries.Seam76.EarlyAncestry.PhaseTwoPairLimit

namespace N76FlexibleCaps.PhaseThreeAncestry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false

def prefixPair (P : List Nat) (a b : Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 P 1).1
    (norm 10 P.reverse ((a+b/10)/10)).1.reverse

def lastRows (P : List Nat) (a b : Nat) : List Nat :=
  let l := (norm 10 P 1).2
  [(a+l)%10+(a+b/10)%10,
   (b+(a+l)/10)%10+b%10,
   (2+(b+(a+l)/10)/10)+2]

theorem last_five_ten_scalar (a b l : Nat)
    (ha : a≤18) (hb : b≤18) (hl : l≤1)
    (h1 : (a+l)%10+(a+b/10)%10=5)
    (h2 : (b+(a+l)/10)%10+b%10=10)
    (hzero : (b+(a+l)/10)/10=0) : a=2 ∧ b=5 := by
  let k := (a+l)/10
  have hk : k≤1 := by dsimp [k]; omega
  change (b+k)/10=0 at hzero
  change (b+k)%10+b%10=10 at h2
  have hb9 : b≤9 := by omega
  have hbd : b/10=0 := by omega
  have hbm : b%10=b := by omega
  have hbk : (b+k)%10=b+k := by omega
  rw [hbm,hbk] at h2
  have hbkval : b=5 ∧ k=0 := by omega
  obtain ⟨rfl,hk0⟩ := hbkval
  have had : (a+l)/10=0 := hk0
  have ham : (a+l)%10=a+l := by omega
  have ha9 : a≤9 := by omega
  have ham0 : a%10=a := by omega
  have hsum : a+l+a=5 := by
    simpa only [show 5/10=0 from rfl,Nat.add_zero,ham,ham0] using h1
  have ha2 : a=2 := by omega
  exact ⟨ha2,rfl⟩

/- Standard last-two decomposition and zip splitting reuse the earlier
inverse adapters' structural pattern; all original phase3 ports remain. -/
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
    (he : mwedgeOK 10 (localEdge 3 (P++[a,b]) (A++[s,t]))=true) :
    A.length=P.length ∧ (∀ x ∈ P++[a,b], x≤18) ∧
    prefixPair P a b=A ∧ lastRows P a b=[s,t,4] := by
  have hQ := ((accepted_iff_nextSeam 3 (by decide) _ _).mp he).1.1
  have hwlen := accepted_width_eq 3 (by decide) _ _ he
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
  have hf := frames_checked ⟨3,by decide⟩
  have hl : lowInlet 3=1 := congrArg Frame.lowIn hf
  have hh : highInlet 3 0=0 := congrArg Frame.highIn hf
  have hlh0 : lowHead 3 0=[2] := congrArg Frame.lowHead0 hf
  have hlh1 : lowHead 3 1=[3] := congrArg Frame.lowHead1 hf
  have hhl0 : highLeft 3 0=[] := congrArg Frame.highLeft0 hf
  have hhl1 : highLeft 3 1=[] := congrArg Frame.highLeft1 hf
  have hhr0 : highRight 3 0=[2] := congrArg Frame.highRight0 hf
  have hhr1 : highRight 3 1=[2] := congrArg Frame.highRight1 hf
  have htl : targetLeft 3=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 3=[4] := congrArg Frame.targetRight hf
  have hlow : seamLow 3 (P++[a,b])=(L++[lA,lB],lo) := by
    unfold seamLow
    rw [hl,norm_append]
    rfl
  have hhigh : seamHigh 3 (P++[a,b])=([hB,hA]++(norm 10 P.reverse kA).1,hi) := by
    unfold seamHigh
    rw [hh,List.reverse_append,norm_append]
    rfl
  have hlo : lo≤1 := by
    have hb := seamLow_exit_le 3 (P++[a,b]) hQ
    simpa only [hlow,Prod.snd] using hb
  have hhi : hi≤1 := by
    have hb := seamHigh_exit_le 3 (P++[a,b]) hQ
    simpa only [hhigh,Prod.snd] using hb
  have hlhead : lowHead 3 lo=[2+lo] := by
    rcases (show lo=0 ∨ lo=1 by omega) with h0 | h1
    · simpa only [h0] using hlh0
    · simpa only [h1] using hlh1
  have hhleft : highLeft 3 hi=[] := by
    rcases (show hi=0 ∨ hi=1 by omega) with h0 | h1
    · simpa only [h0] using hhl0
    · simpa only [h1] using hhl1
  have hhright : highRight 3 lo=[2] := by
    rcases (show lo=0 ∨ lo=1 by omega) with h0 | h1
    · simpa only [h0] using hhr0
    · simpa only [h1] using hhr1
  have hw := ((localEdge_iff_window_variable 3 (by decide) _ _ hQ).mp he).2.1
  unfold middleOut targetMiddle at hw
  simp only [hlow,hhigh,Prod.fst,Prod.snd,hlhead,hhleft,hhright,htl,htr,
    List.nil_append,List.append_nil] at hw
  have hw' : List.zipWith (· + ·)
      (L++[lA,lB,2+lo]) (H++[hA,hB,2])=A++[s,t,4] := by
    simpa only [H,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hw
  have hpref : L.length=H.length := by simp [L,H,norm_length]
  rw [List.zipWith_append hpref] at hw'
  have hsplit := List.append_inj' hw' (by simp)
  exact ⟨hlen,hQ,hsplit.1,hsplit.2⟩

theorem phase3_pair_projection (Q A : List Nat) (s t : Nat)
    (he : mwedgeOK 10 (localEdge 3 Q (A++[s,t]))=true) :
    ∃ P a b, Q=P++[a,b] ∧ A.length=P.length ∧
      (∀ x ∈ P++[a,b], x≤18) ∧ prefixPair P a b=A ∧ lastRows P a b=[s,t,4] := by
  have hw := accepted_width_eq 3 (by decide) _ _ he
  have hlen : 2≤Q.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨P,a,b,hQ⟩ := source_last_two Q hlen
  subst Q
  exact ⟨P,a,b,rfl,project_two P A a b s t he⟩

/-- Every original phase3 predecessor of a target ending5,10 must itself
end2,5, independently of the earlier source or target coefficients. -/
theorem phase3_last_five_ten_source_tail (Q A : List Nat)
    (he : mwedgeOK 10 (localEdge 3 Q (A++[5,10]))=true) :
    ∃ P, Q=P++[2,5] := by
  obtain ⟨P,a,b,hQ,hAlen,hbound,hprefix,hrows⟩ := phase3_pair_projection Q A 5 10 he
  have hP : ∀ x ∈ P, x≤18 := by
    intro x hx
    exact hbound x (List.mem_append_left _ hx)
  have ha : a≤18 := hbound a (by simp)
  have hb : b≤18 := hbound b (by simp)
  let l := (norm 10 P 1).2
  have hl : l≤1 := norm_carry_le_one 10 (by decide) P 1 hP (by decide)
  dsimp only [lastRows] at hrows
  obtain ⟨h1,hrest1⟩ := List.cons.inj hrows
  obtain ⟨h2,hrest2⟩ := List.cons.inj hrest1
  have h3 := (List.cons.inj hrest2).1
  have hzero : (b+(a+l)/10)/10=0 := by omega
  obtain ⟨rfl,rfl⟩ := last_five_ten_scalar a b l ha hb hl h1 h2 hzero
  exact ⟨P,hQ⟩

/-- No pair of original edges2 and3 can reach any target ending5,10. -/
theorem no_two_edges_to_last_five_ten (Q2 Q3 A : List Nat)
    (h2 : mwedgeOK 10 (localEdge 2 Q2 Q3)=true)
    (h3 : mwedgeOK 10 (localEdge 3 Q3 (A++[5,10]))=true) : False := by
  obtain ⟨P,hQ3⟩ := phase3_last_five_ten_source_tail Q3 A h3
  apply PhaseTwoPairLimit.phase2_small_before_five_impossible Q2 P 2 (by decide)
  simpa only [hQ3] using h2

theorem last10_target_no_two_edge_entry (Q2 Q3 P : List Nat)
    (h2 : mwedgeOK 10 (localEdge 2 Q2 Q3)=true)
    (h3 : mwedgeOK 10 (localEdge 3 Q3 (PhaseThreeLastTen.target P))=true) : False := by
  have hform : PhaseThreeLastTen.target P=
      ([2,2,9,1]++(P++[10,7,3,7,15,9]))++[5,10] := by
    simp [PhaseThreeLastTen.target,List.append_assoc]
  rw [hform] at h3
  exact no_two_edges_to_last_five_ten Q2 Q3 _ h2 h3

#print axioms last_five_ten_scalar
#print axioms phase3_pair_projection
#print axioms phase3_last_five_ten_source_tail
#print axioms no_two_edges_to_last_five_ten
#print axioms last10_target_no_two_edge_entry
end N76FlexibleCaps.PhaseThreeAncestry
