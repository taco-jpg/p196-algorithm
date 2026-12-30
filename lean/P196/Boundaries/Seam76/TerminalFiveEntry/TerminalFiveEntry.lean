import P196.Boundaries.Seam76.AdjustableEntry.PhaseSixAdjustable

namespace N76FlexibleCaps.TerminalFiveEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false

def source (T : List Nat) : List Nat := word 7 1 8 1 4 ((1 :: T) ++ [7,3])

def inner (T : List Nat) : List Nat :=
  List.zipWith (·+·) ((norm 10 T 0).1 ++ [7+(norm 10 T 0).2])
    ((1+(norm 10 T.reverse 0).2) :: (norm 10 T.reverse 0).1.reverse)

theorem inner_summary (T : List Nat) (hT : ∀ x ∈ T, x≤18) :
    (inner T).length=T.length+1 ∧ (∀ x ∈ inner T, x≤18) := by
  have hc := norm_carry_le_one 10 (by decide) T 0 hT (by decide)
  have he := norm_carry_le_one 10 (by decide) T.reverse 0
    (fun x hx => hT x (List.mem_reverse.mp hx)) (by decide)
  refine ⟨by simp [inner,norm_length],?_⟩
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

/-- Exact predecessor for the terminal5 middle ending10,4. -/
theorem phase6_entry (T : List Nat) (hT : ∀ x ∈ T, x≤18) :
    mwedgeOK 10 (localEdge 6 (source T)
      (incomingTail 16 5 ((10 :: inner T) ++ [10,4])))=true := by
  let c := (norm 10 T 0).2
  let e := (norm 10 T.reverse 0).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) T 0 hT (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) T.reverse 0
    (fun x hx => hT x (List.mem_reverse.mp hx)) (by decide)
  have hM : ∀ x ∈ (1 :: T) ++ [7,3], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | hx) | rfl | rfl
    · decide
    · exact hT x hx
    · decide
    · decide
  have hlowM : norm 10 ((1 :: T) ++ [7,3]) 1=
      (2 :: ((norm 10 T 0).1 ++ [7+c,3]),0) := by
    have hd : (7+c)/10=0 := by omega
    have hm : (7+c)%10=7+c := by omega
    simp [norm_append,norm,c,hd,hm]
  have hhighM : norm 10 ((1 :: T) ++ [7,3]).reverse 0=
      ([3,7] ++ ((norm 10 T.reverse 0).1 ++ [1+e]),0) := by
    have hd : (1+e)/10=0 := by omega
    have hm : (1+e)%10=1+e := by omega
    simp [List.reverse_append,List.reverse_cons,norm_append,norm,e,hd,hm]
  have hlow := low_norm 7 1 8 1 4 0 ((1 :: T) ++ [7,3])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hM
  have hhigh := high_norm 7 1 8 1 4 1 ((1 :: T) ++ [7,3])
    (by decide) (by decide) (by decide) (by decide) hM
  rw [hlowM] at hlow
  rw [hhighM] at hhigh
  have hf := frames_checked ⟨6,by decide⟩
  have hl : lowInlet 6=0 := congrArg Frame.lowIn hf
  have hh : highInlet 6 0=1 := congrArg Frame.highIn hf
  have hlh : lowHead 6 0=[0] := congrArg Frame.lowHead0 hf
  have hhl : highLeft 6 0=[1] := congrArg Frame.highLeft0 hf
  have hhr : highRight 6 0=[] := congrArg Frame.highRight0 hf
  have hp : prefixMatches 6 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hs : suffixMatches 6 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have htl : targetLeft 6=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 6=[5] := congrArg Frame.targetRight hf
  have hw : middleWindow 6 (source T)=
      [8,16,10] ++ (inner T ++ [10,4,5,5]) := by
    unfold middleWindow middleOut
    simp only [source,seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [3,1,4,0]) (l₂' := [7,3,1,5])
      (show ((norm 10 T 0).1 ++ [7+c]).length=
        ((1+e) :: (norm 10 T.reverse 0).1.reverse).length by simp [norm_length])
    simpa [hlh,hhl,hhr,inner,c,e,List.reverse_append,List.append_assoc] using hz
  have hQ : ∀ x ∈ source T,x≤18 :=
    word_bound 7 1 8 1 4 _ (by decide) (by decide) (by decide) (by decide) (by decide) hM
  apply (localEdge_iff_window_variable 6 (by decide) _ _ hQ).mpr
  change prefixMatches 6 (seamHigh 6 (source T)).2 ∧
    middleWindow 6 (source T)=targetMiddle 6 (incomingTail 16 5 ((10::inner T)++[10,4])) ∧
    suffixMatches 6 (seamLow 6 (source T)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [source,seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr,incomingTail,List.append_assoc] using hw
  · simpa only [source,seamLow,hl,hlow,Prod.snd] using hs

#print axioms inner_summary
#print axioms phase6_entry
end N76FlexibleCaps.TerminalFiveEntry
