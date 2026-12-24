import P196.Boundaries.Seam76.ResetEntryLimits.TailScalar

namespace N76FlexibleCaps.Reset037Backward

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The actual reverse carry after the four terminal source coefficients. -/
def projectionHighCarry (a b c d : Nat) : Nat :=
  (a+(b+(c+(d+1)/10)/10)/10)/10

/-- The complete high prefix, including its actual original frame6 border. -/
def projectionHighPrefix (P : List Nat) (a b c d : Nat) : List Nat :=
  let H := norm 10 P.reverse (projectionHighCarry a b c d)
  (1+H.2) :: H.1.reverse

/-- The complete first P.length+1 coefficients of the original phase6 window. -/
def projectionPrefix (P : List Nat) (a b c d : Nat) : List Nat :=
  List.zipWith (· + ·)
    ((norm 10 P 0).1 ++ [(a+(norm 10 P 0).2)%10])
    (projectionHighPrefix P a b c d)

/-- The four remaining original-window coefficients, with actual carries. -/
def projectionRows (P : List Nat) (a b c d : Nat) : List Nat :=
  let l := (norm 10 P 0).2
  [ (b+(a+l)/10)%10+(a+(b+(c+(d+1)/10)/10)/10)%10,
    (c+(b+(a+l)/10)/10)%10+(b+(c+(d+1)/10)/10)%10,
    (d+(c+(b+(a+l)/10)/10)/10)%10+(c+(d+1)/10)%10,
    (d+(c+(b+(a+l)/10)/10)/10)/10+(d+1)%10 ]

/-- Standard list decomposition through the public cons-existence API.
This is only structural bookkeeping, not a new inverse-arithmetic result. -/
private theorem source_last_four (Q : List Nat) (hlen : 4 ≤ Q.length) :
    ∃ P a b c d, Q=P++[a,b,c,d] := by
  have h0 : 4 ≤ Q.reverse.length := by simpa only [List.length_reverse] using hlen
  obtain ⟨d,R1,hR1⟩ := List.exists_cons_of_length_pos (l := Q.reverse) (by omega)
  have h1 : 3 ≤ R1.length := by
    have hh := congrArg List.length hR1
    simp only [List.length_cons] at hh
    omega
  obtain ⟨c,R2,hR2⟩ := List.exists_cons_of_length_pos (l := R1) (by omega)
  have h2 : 2 ≤ R2.length := by
    have hh := congrArg List.length hR2
    simp only [List.length_cons] at hh
    omega
  obtain ⟨b,R3,hR3⟩ := List.exists_cons_of_length_pos (l := R2) (by omega)
  have h3 : 1 ≤ R3.length := by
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
    (he : mwedgeOK 10 (localEdge 6 (P++[a,b,c,d]) (A++[s,3,7,7]))=true) :
    A.length=P.length ∧
    (∀ x ∈ P++[a,b,c,d], x≤18) ∧
    projectionPrefix P a b c d=A++[s] ∧
    projectionRows P a b c d=[3,7,7,5] := by
  have hQ := ((accepted_iff_nextSeam 6 (by decide) _ _).mp he).1.1
  have hwlen := accepted_width_eq 6 (by decide) _ _ he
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
  let kD := (d+1)/10
  let kC := (c+kD)/10
  let kB := (b+kC)/10
  let kA := (a+kB)/10
  let hD := (d+1)%10
  let hC := (c+kD)%10
  let hB := (b+kC)%10
  let hA := (a+kB)%10
  let hi := (norm 10 P.reverse kA).2
  let H := (1+hi) :: (norm 10 P.reverse kA).1.reverse
  have hf := frames_checked ⟨6,by decide⟩
  have hl : lowInlet 6=0 := congrArg Frame.lowIn hf
  have hh : highInlet 6 0=1 := congrArg Frame.highIn hf
  have hlh0 : lowHead 6 0=[0] := congrArg Frame.lowHead0 hf
  have hlh1 : lowHead 6 1=[1] := congrArg Frame.lowHead1 hf
  have hhl0 : highLeft 6 0=[1] := congrArg Frame.highLeft0 hf
  have hhl1 : highLeft 6 1=[2] := congrArg Frame.highLeft1 hf
  have hhr0 : highRight 6 0=[] := congrArg Frame.highRight0 hf
  have hhr1 : highRight 6 1=[] := congrArg Frame.highRight1 hf
  have htl : targetLeft 6=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 6=[5] := congrArg Frame.targetRight hf
  have hlow : seamLow 6 (P++[a,b,c,d])=(L++[lA,lB,lC,lD],lo) := by
    unfold seamLow
    rw [hl,norm_append]
    rfl
  have hhigh : seamHigh 6 (P++[a,b,c,d])=
      ([hD,hC,hB,hA]++(norm 10 P.reverse kA).1,hi) := by
    unfold seamHigh
    rw [hh,List.reverse_append,norm_append]
    rfl
  have hlo : lo≤1 := by
    have hb := seamLow_exit_le 6 (P++[a,b,c,d]) hQ
    simpa only [hlow,Prod.snd] using hb
  have hhi : hi≤1 := by
    have hb := seamHigh_exit_le 6 (P++[a,b,c,d]) hQ
    simpa only [hhigh,Prod.snd] using hb
  have hlhead : lowHead 6 lo=[lo] := by
    rcases (show lo=0 ∨ lo=1 by omega) with h0 | h1
    · simpa only [h0] using hlh0
    · simpa only [h1] using hlh1
  have hhleft : highLeft 6 hi=[1+hi] := by
    rcases (show hi=0 ∨ hi=1 by omega) with h0 | h1
    · simpa only [h0] using hhl0
    · simpa only [h1] using hhl1
  have hhright : highRight 6 lo=[] := by
    rcases (show lo=0 ∨ lo=1 by omega) with h0 | h1
    · simpa only [h0] using hhr0
    · simpa only [h1] using hhr1
  have hw := ((localEdge_iff_window_variable 6 (by decide) _ _ hQ).mp he).2.1
  unfold middleOut targetMiddle at hw
  simp only [hlow,hhigh,Prod.fst,Prod.snd,hlhead,hhleft,hhright,htl,htr,
    List.nil_append,List.append_nil] at hw
  have hw' : List.zipWith (· + ·)
      ((L++[lA])++[lB,lC,lD,lo]) (H++[hA,hB,hC,hD])=
      (A++[s])++[3,7,7,5] := by
    simpa only [H,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.append_assoc,List.cons_append,List.nil_append,List.append_nil] using hw
  have hpref : (L++[lA]).length=H.length := by simp [L,H,norm_length]
  rw [List.zipWith_append hpref] at hw'
  have hsplit := List.append_inj' hw' (by simp)
  refine ⟨hlen,hQ,?_,?_⟩
  · exact hsplit.1
  · exact hsplit.2

/-- Original acceptance supplies the entire prefix and all four scalar rows.
There is no width, independent source bound, or independently chosen carry. -/
theorem phase6_projection (Q A : List Nat) (s : Nat)
    (he : mwedgeOK 10 (localEdge 6 Q (A++[s,3,7,7]))=true) :
    ∃ P a b c d,
      Q=P++[a,b,c,d] ∧ A.length=P.length ∧
      (∀ x ∈ P++[a,b,c,d], x≤18) ∧
      projectionPrefix P a b c d=A++[s] ∧
      projectionRows P a b c d=[3,7,7,5] := by
  have hw := accepted_width_eq 6 (by decide) _ _ he
  have hlen : 4≤Q.length := by
    simp only [List.length_append,List.length_cons,List.length_nil] at hw
    omega
  obtain ⟨P,a,b,c,d,hQ⟩ := source_last_four Q hlen
  subst Q
  exact ⟨P,a,b,c,d,rfl,project_four P A a b c d s he⟩

/-- Every original phase6 target ending s,3,7,7 has s at least9. -/
theorem phase6_target_s377_ge_nine (Q A : List Nat) (s : Nat)
    (he : mwedgeOK 10 (localEdge 6 Q (A++[s,3,7,7]))=true) : 9≤s := by
  obtain ⟨P,a,b,c,d,hQ,hAlen,hbound,hprefix,hrows⟩ := phase6_projection Q A s he
  have hP : ∀ x ∈ P, x≤18 := by
    intro x hx
    exact hbound x (List.mem_append_left _ hx)
  have ha : a≤18 := hbound a (by simp)
  have hb : b≤18 := hbound b (by simp)
  have hc : c≤18 := hbound c (by simp)
  have hd : d≤18 := hbound d (by simp)
  let l := (norm 10 P 0).2
  have hl : l≤1 := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  dsimp only [projectionRows] at hrows
  obtain ⟨h1,hrest1⟩ := List.cons.inj hrows
  obtain ⟨h2,hrest2⟩ := List.cons.inj hrest1
  obtain ⟨h3,hrest3⟩ := List.cons.inj hrest2
  have h4 := (List.cons.inj hrest3).1
  have hn : (a+l)%10=9 := tail_scalar_nine a b c d l ha hb hc hd hl h1 h2 h3 h4
  have hcoord : (projectionPrefix P a b c d)[P.length]?=some s := by
    rw [hprefix,List.getElem?_append_right (by omega)]
    simp [hAlen]
  unfold projectionPrefix at hcoord
  obtain ⟨x,y,hx,hy,hxy⟩ := List.getElem?_zipWith_eq_some.mp hcoord
  have hlow : ((norm 10 P 0).1++[(a+l)%10])[P.length]?=some ((a+l)%10) := by
    rw [List.getElem?_append_right (by simp [norm_length])]
    simp [norm_length]
  have hxx : (a+l)%10=x := by
    rw [hlow] at hx
    exact Option.some.inj hx
  change x+y=s at hxy
  omega

/-- No original predecessor can produce the small-coefficient suffix. -/
theorem phase6_small_s377_impossible (Q A : List Nat) (s : Nat) (hs : s≤8) :
    mwedgeOK 10 (localEdge 6 Q (A++[s,3,7,7]))≠true := by
  intro he
  have hn := phase6_target_s377_ge_nine Q A s he
  omega

/-- In particular the exact reset037 phase7 source has no original phase6 predecessor. -/
theorem phase6_reset037_impossible (Q U : List Nat) :
    mwedgeOK 10 (localEdge 6 Q ([8,16]++((10::U)++[0,3,7])++[7]))≠true := by
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    phase6_small_s377_impossible Q ([8,16]++(10::U)) 0 (by decide)

#print axioms phase6_projection
#print axioms phase6_target_s377_ge_nine
#print axioms phase6_small_s377_impossible
#print axioms phase6_reset037_impossible

end N76FlexibleCaps.Reset037Backward
