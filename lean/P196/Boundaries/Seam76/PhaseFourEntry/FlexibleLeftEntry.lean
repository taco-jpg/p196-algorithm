import P196.Boundaries.Seam76.PhaseFourEntry.LeftPorts

namespace N76FlexibleCaps.PhaseFourEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false

def innerWith (r : Nat) (T : List Nat) : List Nat :=
  List.zipWith (·+·) ((norm 10 T 0).1 ++ [7+(norm 10 T 0).2])
    ((r+(norm 10 T.reverse 0).2) :: (norm 10 T.reverse 0).1.reverse)

theorem inner_with_summary (r : Nat) (T : List Nat) (hr : r≤8) (hT : ∀ x ∈ T, x≤18) :
    (innerWith r T).length=T.length+1 ∧ (∀ x ∈ innerWith r T, x≤18) := by
  have hc := norm_carry_le_one 10 (by decide) T 0 hT (by decide)
  have he := norm_carry_le_one 10 (by decide) T.reverse 0
    (fun x hx => hT x (List.mem_reverse.mp hx)) (by decide)
  refine ⟨by simp [innerWith,norm_length],?_⟩
  intro x hx
  change x ∈ List.zipWith (·+·) _ _ at hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' : a<10 := by
    rcases List.mem_append.mp ha with ha | ha
    · exact norm_digit_lt 10 (by decide) T 0 a ha
    · have := List.mem_singleton.mp ha
      omega
  have hb' : b<10 := by
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact norm_digit_lt 10 (by decide) T.reverse 0 b (List.mem_reverse.mp hb)
  change a+b=x at hx
  omega

def flexibleSource (r : Nat) (T : List Nat) : List Nat := [7,9,r] ++ (T ++ [7,12,10,13])

/-- The variable left coefficient changes the attained first inner coefficient
to r+9. The earlier normalization method retains all original borders. -/
theorem phase6_flexible_left_entry (r : Nat) (T : List Nat) (hr : r≤8) (hT : ∀ x ∈ T,x≤18) :
    mwedgeOK 10 (localEdge 6 (flexibleSource r T)
      (incomingTail 16 5 (((r+9) :: innerWith r T) ++ [10,4])))=true := by
  let c := (norm 10 T 0).2
  let e := (norm 10 T.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) T 0 hT (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) T.reverse 0
    (fun x hx => hT x (List.mem_reverse.mp hx)) (by decide)
  have h7d : (7+c)/10=0 := by omega
  have h7m : (7+c)%10=7+c := by omega
  have h1d : (r+e)/10=0 := by omega
  have h1m : (r+e)%10=r+e := by omega
  have rd : r/10=0 := by omega
  have rm : r%10=r := by omega
  have hlow : norm 10 (flexibleSource r T) 0=
      ([7,9,r] ++ ((norm 10 T 0).1 ++ [7+c,2,1,4]),1) := by
    simp [flexibleSource,norm_append,norm,c,h7d,h7m,rd,rm]
  have hhigh : norm 10 (flexibleSource r T).reverse 1=
      ([4,1,3,8] ++ ((norm 10 T.reverse 0).1 ++ [r+e,9,7]),0) := by
    simp [flexibleSource,List.reverse_append,norm_append,norm,e,h1d,h1m,List.append_assoc]
  have hf := frames_checked ⟨6,by decide⟩
  have hl : lowInlet 6=0 := congrArg Frame.lowIn hf
  have hh : highInlet 6 0=1 := congrArg Frame.highIn hf
  have hlh : lowHead 6 1=[1] := congrArg Frame.lowHead1 hf
  have hhl : highLeft 6 0=[1] := congrArg Frame.highLeft0 hf
  have hhr : highRight 6 1=[] := congrArg Frame.highRight1 hf
  have hp : prefixMatches 6 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hs : suffixMatches 6 1 := of_decide_eq_true (congrArg Frame.suffix1 hf)
  have htl : targetLeft 6=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 6=[5] := congrArg Frame.targetRight hf
  have hw : middleWindow 6 (flexibleSource r T)=
      [8,16,r+9] ++ (innerWith r T ++ [10,4,5,5]) := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [2,1,4,1]) (l₂' := [8,3,1,4])
      (show ((norm 10 T 0).1 ++ [7+c]).length=
        ((r+e) :: (norm 10 T.reverse 0).1.reverse).length by simp [norm_length])
    simpa [hlh,hhl,hhr,innerWith,c,e,List.reverse_append,List.append_assoc] using hz
  have hQ : ∀ x ∈ flexibleSource r T,x≤18 := by
    intro x hx
    simp only [flexibleSource,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx | rfl | rfl | rfl | rfl
    all_goals first | exact hT x hx | omega
  apply (localEdge_iff_window_variable 6 (by decide) _ _ hQ).mpr
  change prefixMatches 6 (seamHigh 6 (flexibleSource r T)).2 ∧
    middleWindow 6 (flexibleSource r T)=targetMiddle 6 (incomingTail 16 5 (((r+9)::innerWith r T)++[10,4])) ∧
    suffixMatches 6 (seamLow 6 (flexibleSource r T)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr,incomingTail,List.append_assoc] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

#print axioms inner_with_summary
#print axioms phase6_flexible_left_entry
end N76FlexibleCaps.PhaseFourEntry
