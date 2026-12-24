import P196.Boundaries.Seam76.PhaseFourEntry.FlexiblePorts
namespace N76FlexibleCaps.PhaseFourEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false

def fourthSource (q r s : Nat) (P : List Nat) : List Nat :=
  [2,2,8+q,2-q] ++ (P ++ [10*r,7,3,7,15,9,5,1+9*s])
def fourthMiddle (q r : Nat) (P : List Nat) : List Nat :=
  List.zipWith (·+·) ((norm 10 P 0).1 ++ [(norm 10 P 0).2])
    ((2-q+(norm 10 P.reverse r).2) :: (norm 10 P.reverse r).1.reverse)

theorem fourth_middle_summary (q r : Nat) (P : List Nat) (hq : q≤1)
    (hr : r≤1) (hP : ∀ x ∈ P,x≤18) :
    (fourthMiddle q r P).length=P.length+1 ∧ (∀ x ∈ fourthMiddle q r P,x≤18) := by
  have hc := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  have he := norm_carry_le_one 10 (by decide) P.reverse r
    (fun x hx => hP x (List.mem_reverse.mp hx)) hr
  refine ⟨by simp [fourthMiddle,norm_length],?_⟩
  intro x hx
  change x ∈ List.zipWith (·+·) _ _ at hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' : a<10 := by
    rcases List.mem_append.mp ha with ha | ha
    · exact norm_digit_lt 10 (by decide) P 0 a ha
    · have := List.mem_singleton.mp ha
      omega
  have hb' : b<10 := by
    rcases List.mem_cons.mp hb with rfl | hb
    · omega
    · exact norm_digit_lt 10 (by decide) P.reverse r b (List.mem_reverse.mp hb)
  change a+b=x at hx
  omega

/-- Terminal representatives1 and10 enter the same complete phase5 word.
The whole low exit is s and the whole high exit is0. -/
theorem phase4_flexible_supply (q r s : Nat) (P : List Nat) (hq : q≤1)
    (hr : r≤1) (hs : s≤1) (hP : ∀ x ∈ P,x≤18) :
    mwedgeOK 10 (localEdge 4 (fourthSource q r s P)
      (flexiblePredecessor q (resetCoreWith (7+r) (fourthMiddle q r P))))=true := by
  let c := (norm 10 P 0).2
  let e := (norm 10 P.reverse r).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) P.reverse r
    (fun x hx => hP x (List.mem_reverse.mp hx)) hr
  have qd : (8+q)/10=0 := by omega
  have qm : (8+q)%10=8+q := by omega
  have bd : (2-q)/10=0 := by omega
  have bm : (2-q)%10=2-q := by omega
  have ed : (2-q+e)/10=0 := by omega
  have em : (2-q+e)%10=2-q+e := by omega
  have rd : (10*r+c)/10=r := by omega
  have rm : (10*r+c)%10=c := by omega
  have r0d : (10*r)/10=r := by omega
  have r0m : (10*r)%10=0 := by omega
  have r7d : (7+r)/10=0 := by omega
  have r7m : (7+r)%10=7+r := by omega
  have sd : (1+9*s)/10=s := by omega
  have sm : (1+9*s)%10=1-s := by omega
  have s5d : (5+s)/10=0 := by omega
  have s5m : (5+s)%10=5+s := by omega
  have hlow : norm 10 (fourthSource q r s P) 0=
      ([2,2,8+q,2-q] ++ ((norm 10 P 0).1 ++ [c,7+r,3,7,5,0,6,1-s]),s) := by
    simp [fourthSource,norm_append,norm,c,qd,qm,bd,bm,rd,rm,r7d,r7m,sd,sm]
  have hhigh : norm 10 (fourthSource q r s P).reverse 0=
      ([1-s,5+s,9,5,8,3,7,0] ++ ((norm 10 P.reverse r).1 ++ [2-q+e,8+q,2,2]),0) := by
    simp [fourthSource,List.reverse_append,norm_append,norm,e,ed,em,qd,qm,
      r0d,r0m,sd,sm,s5d,s5m,List.append_assoc]
  have hf := frames_checked ⟨4,by decide⟩
  have hl : lowInlet 4=0 := congrArg Frame.lowIn hf
  have hh : highInlet 4 0=0 := congrArg Frame.highIn hf
  have hlh0 : lowHead 4 0=[4] := congrArg Frame.lowHead0 hf
  have hlh1 : lowHead 4 1=[5] := congrArg Frame.lowHead1 hf
  have hhl : highLeft 4 0=[1] := congrArg Frame.highLeft0 hf
  have hhr0 : highRight 4 0=[] := congrArg Frame.highRight0 hf
  have hhr1 : highRight 4 1=[] := congrArg Frame.highRight1 hf
  have hp : prefixMatches 4 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hs0 : suffixMatches 4 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have hs1 : suffixMatches 4 1 := of_decide_eq_true (congrArg Frame.suffix1 hf)
  have htl : targetLeft 4=[] := congrArg Frame.targetLeft hf
  have htr : targetRight 4=[5] := congrArg Frame.targetRight hf
  have ss : s=0 ∨ s=1 := by omega
  have hlh : lowHead 4 s=[4+s] := by rcases ss with rfl | rfl <;> assumption
  have hhr : highRight 4 s=[] := by rcases ss with rfl | rfl <;> assumption
  have hsf : suffixMatches 4 s := by rcases ss with rfl | rfl <;> assumption
  have hw : middleWindow 4 (fourthSource q r s P)=
      flexiblePredecessor q (resetCoreWith (7+r) (fourthMiddle q r P)) ++ [5] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [7+r,3,7,5,0,6,1-s,4+s]) (l₂' := [0,7,3,8,5,9,5+s,1-s])
      (show ((norm 10 P 0).1 ++ [c]).length=
        ((2-q+e) :: (norm 10 P.reverse r).1.reverse).length by simp [norm_length])
    have hqsum : 2-q+(8+q)=10 := by omega
    have hqsum2 : 8+q+2=10+q := by omega
    have hssum : 1-s+(5+s)=6 := by omega
    have hssum2 : 4+s+(1-s)=5 := by omega
    simpa [hlh,hhl,hhr,flexiblePredecessor,resetCoreWith,fourthMiddle,c,e,
      List.reverse_append,List.append_assoc,hqsum,hqsum2,hssum,hssum2] using hz
  have hQ : ∀ x ∈ fourthSource q r s P,x≤18 := by
    intro x hx
    simp only [fourthSource,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | hx | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hP x hx | omega
  apply (localEdge_iff_window_variable 4 (by decide) _ _ hQ).mpr
  change prefixMatches 4 (seamHigh 4 (fourthSource q r s P)).2 ∧
    middleWindow 4 (fourthSource q r s P)=targetMiddle 4
      (flexiblePredecessor q (resetCoreWith (7+r) (fourthMiddle q r P))) ∧
    suffixMatches 4 (seamLow 4 (fourthSource q r s P)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hsf

#print axioms fourth_middle_summary
#print axioms phase4_flexible_supply
end N76FlexibleCaps.PhaseFourEntry
