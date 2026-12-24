import P196.Boundaries.Seam76.FlexibleCapChain.FlexibleNorm

/-! Original phase5 predecessors for adjustable phase6 reset caps.
The interior traces remain the actual decimal normalizations. -/
namespace N76FlexibleCaps.PhaseFiveEntry

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
set_option Elab.async false

def predecessor (w : Nat) (R : List Nat) : List Nat := [3,9] ++ (R ++ [w,2])

def pairMiddle (R : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 R 0).1 (norm 10 R.reverse 0).1.reverse

private theorem pairMiddle_bound (R : List Nat) : ∀ x ∈ pairMiddle R, x ≤ 18 := by
  intro x hx
  change x ∈ List.zipWith (· + ·) _ _ at hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := norm_digit_lt 10 (by decide) R 0 a ha
  have hb' := norm_digit_lt 10 (by decide) R.reverse 0 b (List.mem_reverse.mp hb)
  change a+b=x at hx
  omega

/-- These hypotheses are exact exits of the full middle, not free carries. -/
theorem phase5_entry (w : Nat) (R : List Nat) (hw : w ≤ 3)
    (hR : ∀ x ∈ R, x ≤ 18)
    (hlo : (norm 10 R 0).2 = 1) (hhi : (norm 10 R.reverse 0).2 = 0) :
    mwedgeOK 10 (localEdge 5 (predecessor w R)
      (word 7 1 8 (2*w+1) 4 (pairMiddle R))) = true := by
  have hw0 : w/10=0 := by omega
  have hwm : w%10=w := by omega
  have hw1 : (w+1)/10=0 := by omega
  have hwm1 : (w+1)%10=w+1 := by omega
  have hlow : norm 10 (predecessor w R) 1 =
      ([4,9] ++ ((norm 10 R 0).1 ++ [w+1,2]),0) := by
    simp [predecessor,norm_append,norm,hlo,hw1,hwm1,List.append_assoc]
  have hhigh : norm 10 (predecessor w R).reverse 0 =
      ([2,w] ++ ((norm 10 R.reverse 0).1 ++ [9,3]),0) := by
    simp [predecessor,List.reverse_append,norm_append,norm,hhi,hw0,hwm,List.append_assoc]
  have hf := frames_checked ⟨5,by decide⟩
  have hl : lowInlet 5=1 := congrArg Frame.lowIn hf
  have hh : highInlet 5 0=0 := congrArg Frame.highIn hf
  have hlh : lowHead 5 0=[5] := congrArg Frame.lowHead0 hf
  have hhl : highLeft 5 0=[] := congrArg Frame.highLeft0 hf
  have hhr : highRight 5 0=[5] := congrArg Frame.highRight0 hf
  have hp : prefixMatches 5 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hs : suffixMatches 5 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have htl : targetLeft 5=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 5=[10] := congrArg Frame.targetRight hf
  have hlen : (norm 10 R 0).1.length = (norm 10 R.reverse 0).1.reverse.length := by
    simp [norm_length]
  have hwindow : middleWindow 5 (predecessor w R) =
      [7,18] ++ (pairMiddle R ++ [2*w+1,4,10]) := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [w+1,2,5]) (l₂' := [w,2,5]) hlen
    have ha : w+1+w=2*w+1 := by omega
    simpa [hlh,hhl,hhr,pairMiddle,List.reverse_append,List.append_assoc,ha] using hz
  have hQ : ∀ x ∈ predecessor w R, x ≤ 18 := by
    intro x hx
    simp only [predecessor,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl) | hx | rfl | rfl
    · decide
    · decide
    · exact hR x hx
    · omega
    · decide
  apply (localEdge_iff_window_variable 5 (by decide) _ _ hQ).mpr
  change prefixMatches 5 (seamHigh 5 (predecessor w R)).2 ∧
    middleWindow 5 (predecessor w R) = targetMiddle 5 (word 7 1 8 (2*w+1) 4 (pairMiddle R)) ∧
    suffixMatches 5 (seamLow 5 (predecessor w R)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr,word,List.append_assoc] using hwindow
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

def resetMiddle (T : List Nat) : List Nat := [0] ++ (T ++ [0,10])

def resetTarget (T : List Nat) : List Nat :=
  (norm 10 T.reverse 0).2 :: (pairMiddle T ++ [1+(norm 10 T 0).2])

/-- Two reset coefficients force both actual middle exits and retain the
last zero of the resulting pair word. -/
theorem reset_middle_summary (T : List Nat) (hT : ∀ x ∈ T, x ≤ 18) :
    (∀ x ∈ resetMiddle T, x ≤ 18) ∧
    (norm 10 (resetMiddle T) 0).2=1 ∧
    (norm 10 (resetMiddle T).reverse 0).2=0 ∧
    pairMiddle (resetMiddle T)=resetTarget T ++ [0] ∧
    (∀ x ∈ resetTarget T, x ≤ 18) ∧ (resetTarget T).length=T.length+2 := by
  let c := (norm 10 T 0).2
  let e := (norm 10 T.reverse 0).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) T 0 hT (by decide)
  have he : e ≤ 1 := norm_carry_le_one 10 (by decide) T.reverse 0
    (fun x hx => hT x (List.mem_reverse.mp hx)) (by decide)
  have hc0 : c/10=0 := by omega
  have hcm : c%10=c := by omega
  have he0 : e/10=0 := by omega
  have hem : e%10=e := by omega
  have hlow : norm 10 (resetMiddle T) 0 =
      (0 :: ((norm 10 T 0).1 ++ [c,0]),1) := by
    simp [resetMiddle,norm_append,norm,show (norm 10 T 0).2=c from rfl,
      hc0,hcm,List.append_assoc]
  have hhigh : norm 10 (resetMiddle T).reverse 0 =
      ([0,1] ++ ((norm 10 T.reverse 0).1 ++ [e]),0) := by
    simp [resetMiddle,List.reverse_append,norm_append,norm,
      show (norm 10 T.reverse 0).2=e from rfl,he0,hem,List.append_assoc]
  have hform : pairMiddle (resetMiddle T)=resetTarget T ++ [0] := by
    unfold pairMiddle
    rw [hlow,hhigh]
    have hlen : (norm 10 T 0).1.length=(norm 10 T.reverse 0).1.reverse.length := by
      simp [norm_length]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [c,0]) (l₂' := [1,0]) hlen
    simpa [resetTarget,pairMiddle,c,e,List.reverse_append,List.append_assoc,Nat.add_comm] using hz
  refine ⟨?_,by rw [hlow],by rw [hhigh],hform,?_,?_⟩
  · intro x hx
    simp only [resetMiddle,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | hx | rfl | rfl
    · decide
    · exact hT x hx
    · decide
    · decide
  · intro x hx
    apply pairMiddle_bound (resetMiddle T) x
    rw [hform]
    exact List.mem_append_left _ hx
  · simp [resetTarget,pairMiddle,norm_length]

/-- A whole bounded free middle supplies actual phase5 predecessors for
the phase6 inner reset choices1,3,5,7, without a search or a free carry. -/
theorem phase5_reset_entry (w : Nat) (T : List Nat) (hw : w ≤ 3)
    (hT : ∀ x ∈ T, x ≤ 18) :
    mwedgeOK 10 (localEdge 5 (predecessor w (resetMiddle T))
      (word 7 1 8 (2*w+1) 4 (resetTarget T ++ [0]))) = true := by
  obtain ⟨hR,hlo,hhi,hform,hP,hlen⟩ := reset_middle_summary T hT
  simpa only [hform] using phase5_entry w (resetMiddle T) hw hR hlo hhi

theorem phase5_reset_width18 (w : Nat) (T : List Nat) (hw : w ≤ 3)
    (hT : ∀ x ∈ T, x ≤ 18) (hlen : T.length=11) :
    (predecessor w (resetMiddle T)).length=18 ∧
    (word 7 1 8 (2*w+1) 4 (resetTarget T ++ [0])).length=18 ∧
    mwedgeOK 10 (localEdge 5 (predecessor w (resetMiddle T))
      (word 7 1 8 (2*w+1) 4 (resetTarget T ++ [0]))) = true := by
  have he := phase5_reset_entry w T hw hT
  have hs : (predecessor w (resetMiddle T)).length=18 := by
    simp [predecessor,resetMiddle,hlen]
  exact ⟨hs,(accepted_width_eq 5 (by decide) _ _ he).trans hs,he⟩

#print axioms phase5_entry
#print axioms reset_middle_summary
#print axioms phase5_reset_entry
#print axioms phase5_reset_width18
end N76FlexibleCaps.PhaseFiveEntry
