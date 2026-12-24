import P196.Boundaries.Seam76.PhaseFourEntry.FlexibleLeftEntry
namespace N76FlexibleCaps.PhaseFourEntry
open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour
open N76FlexibleCaps.TerminalFiveEntry
set_option Elab.async false
/-! The earlier phase5 supply calculation with variable third coefficient
and its actual high middle exit retained, rather than fixed to1. -/
def flexiblePredecessor (q : Nat) (R : List Nat) : List Nat := [3,4,10+q] ++ (R ++ [13,5,15,6])

theorem phase5_flexible_supply (q : Nat) (R : List Nat) (hq : q≤3) (hR : ∀ x ∈ R,x≤18)
    (hlo : (norm 10 R 1).2=1) :
    mwedgeOK 10 (localEdge 5 (flexiblePredecessor q R) (flexibleSource (2*q+(norm 10 R.reverse 1).2) (mixedOne R)))=true := by
  let e := (norm 10 R.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) R.reverse 1 (fun x hx => hR x (List.mem_reverse.mp hx)) (by decide)
  have qd : (10+q)/10=1 := by omega
  have qm : (10+q)%10=q := by omega
  have qed : (10+q+e)/10=1 := by omega
  have qem : (10+q+e)%10=q+e := by omega
  have qsum : q+(q+e)=2*q+e := by omega
  have hlow : norm 10 (flexiblePredecessor q R) 1=
      ([4,4,q] ++ ((norm 10 R 1).1 ++ [4,6,5,7]),0) := by
    simp [flexiblePredecessor,norm_append,norm,hlo,qd,qm]
  have hhigh : norm 10 (flexiblePredecessor q R).reverse 0=
      ([6,5,6,3] ++ ((norm 10 R.reverse 1).1 ++ [q+e,5,3]),0) := by
    simp [flexiblePredecessor,List.reverse_append,norm_append,norm,e,qed,qem,List.append_assoc]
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
  have hw : middleWindow 5 (flexiblePredecessor q R)=flexibleSource (2*q+(norm 10 R.reverse 1).2) (mixedOne R) ++ [10] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [4,6,5,7,5]) (l₂' := [3,6,5,6,5])
      (show (norm 10 R 1).1.length=(norm 10 R.reverse 1).1.reverse.length by simp [norm_length])
    simpa [hlh,hhl,hhr,flexibleSource,mixedOne,List.reverse_append,List.append_assoc,e,qsum,Nat.two_mul,← Nat.add_assoc] using hz
  have hQ : ∀ x ∈ flexiblePredecessor q R,x≤18 := by
    intro x hx
    simp only [flexiblePredecessor,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl | rfl | rfl) | hx | rfl | rfl | rfl | rfl
    all_goals first | exact hR x hx | omega
  apply (localEdge_iff_window_variable 5 (by decide) _ _ hQ).mpr
  change prefixMatches 5 (seamHigh 5 (flexiblePredecessor q R)).2 ∧
    middleWindow 5 (flexiblePredecessor q R)=targetMiddle 5 (flexibleSource (2*q+(norm 10 R.reverse 1).2) (mixedOne R)) ∧
    suffixMatches 5 (seamLow 5 (flexiblePredecessor q R)).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa [targetMiddle,htl,htr] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

#print axioms phase5_flexible_supply
end N76FlexibleCaps.PhaseFourEntry
