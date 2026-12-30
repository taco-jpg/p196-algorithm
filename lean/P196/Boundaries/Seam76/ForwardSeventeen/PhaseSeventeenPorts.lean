import P196.Boundaries.Seam76.ForwardSeventeen.PhaseSixteenFromTwelve
import P196.Boundaries.Seam76.ForwardSeventeen.PhaseFifteenInward

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- The actual phase16 window consists of sums of decimal digits, including
its actual port coefficients. Cropping therefore preserves the18 bound. -/
theorem phase16_next_bounded (Q : List Nat) (hQ : ∀ x ∈ Q, x≤18) :
    ∀ x ∈ nextSeam 16 Q, x≤18 := by
  let c := (norm 10 Q 0).2
  let e := (norm 10 Q.reverse 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) Q 0 hQ (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) Q.reverse 1
    (fun x hx => hQ x (List.mem_reverse.mp hx)) (by decide)
  have hf := frames_checked ⟨16,by decide⟩
  have hl : lowInlet 16=0 := congrArg Frame.lowIn hf
  have hi : highInlet 16 0=1 := congrArg Frame.highIn hf
  have c01 : c=0 ∨ c=1 := by omega
  have e01 : e=0 ∨ e=1 := by omega
  have lh : lowHead 16 c=[c] := by
    rcases c01 with h0 | h1
    · simpa only [h0] using congrArg Frame.lowHead0 hf
    · simpa only [h1] using congrArg Frame.lowHead1 hf
  have hp : highLeft 16 e=[3+e] := by
    rcases e01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highLeft0 hf
    · simpa only [h1] using congrArg Frame.highLeft1 hf
  have rh : highRight 16 c=[] := by
    rcases c01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highRight0 hf
    · simpa only [h1] using congrArg Frame.highRight1 hf
  let L := (norm 10 Q 0).1 ++ [c]
  let H := (3+e) :: (norm 10 Q.reverse 1).1.reverse
  have hL : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) Q 0 x hx
    · have := List.mem_singleton.mp hx
      omega
  have hH : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) Q.reverse 1 x (List.mem_reverse.mp hx)
  have hw : middleWindow 16 Q=List.zipWith (· + ·) L H := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hi]
    change List.zipWith (· + ·) ((norm 10 Q 0).1 ++ lowHead 16 c)
      (highLeft 16 e ++ ((norm 10 Q.reverse 1).1.reverse ++ highRight 16 c))=_
    simp [lh,hp,rh,L,H]
  intro x hx
  have hxw : x∈middleWindow 16 Q :=
    List.mem_of_mem_drop (List.mem_of_mem_take hx)
  rw [hw,← List.map_uncurry_zip_eq_zipWith] at hxw
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hxw
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := hL a ha
  have hb' := hH b hb
  change a+b=x at hx
  omega

/-- A zero source head forces the actual high exit0 at phase16 and the
retained successor head3. No width restriction is used. -/
theorem phase16_zero_head (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    ∃ R, nextSeam 16 (0 :: A)=3 :: R := by
  let c := (norm 10 A 0).2
  let e := (norm 10 A.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have ed : e/10=0 := by omega
  have em : e%10=e := by omega
  have hf := frames_checked ⟨16,by decide⟩
  have hl : lowInlet 16=0 := congrArg Frame.lowIn hf
  have hi : highInlet 16 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 16=0 := congrArg Frame.move hf
  have hp : highLeft 16 0=[3] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 16 (0 :: A)=(0 :: (norm 10 A 0).1,c) := by
    simp [seamLow,hl,norm,c]
  have hhi : seamHigh 16 (0 :: A)=((norm 10 A.reverse 1).1 ++ [e],0) := by
    simp only [seamHigh,hi,List.reverse_cons,norm_append,norm,Prod.fst,Prod.snd,
      Nat.zero_add,List.append_nil]
    change ((norm 10 A.reverse 1).1 ++ [e%10],e/10)=_
    rw [em,ed]
  let R := List.zipWith (· + ·) ((norm 10 A 0).1 ++ lowHead 16 c)
    (((norm 10 A.reverse 1).1 ++ [e]).reverse ++ highRight 16 c)
  have hw : middleWindow 16 (0 :: A)=3 :: R := by
    unfold middleWindow middleOut
    rw [hlo,hhi]
    simp [hp,R]
  refine ⟨R.take A.length,?_⟩
  simp only [nextSeam,hm,hw,List.drop_zero,List.length_cons,List.take_succ_cons]

/-- Both premises are actual source normalizations. Their zero exits make
the complete discarded right coefficient exactly4 at original phase17. -/
theorem phase17_actual_zeros_accepted (Q : List Nat) (hQ : ∀ x ∈ Q, x≤18)
    (hlo : (norm 10 Q 1).2=0) (hhi : (norm 10 Q.reverse 0).2=0) :
    mwedgeOK 10 (localEdge 17 Q (oddNineOut Q))=true := by
  have hf := frames_checked ⟨17,by decide⟩
  have hl : lowInlet 17=1 := congrArg Frame.lowIn hf
  have hi : highInlet 17 0=0 := congrArg Frame.highIn hf
  have lh : lowHead 17 0=[2] := congrArg Frame.lowHead0 hf
  have hp : highLeft 17 0=[] := congrArg Frame.highLeft0 hf
  have rh : highRight 17 0=[2] := congrArg Frame.highRight0 hf
  have htL : targetLeft 17=[] := congrArg Frame.targetLeft hf
  have htR : targetRight 17=[4] := congrArg Frame.targetRight hf
  have hpre : prefixMatches 17 0 := of_decide_eq_true (congrArg Frame.prefix0 hf)
  have hsuf : suffixMatches 17 0 := of_decide_eq_true (congrArg Frame.suffix0 hf)
  have hlen : (norm 10 Q 1).1.length=(norm 10 Q.reverse 0).1.reverse.length := by
    simp [norm_length]
  have hw : middleWindow 17 Q=oddNineOut Q ++ [4] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hi,hlo,hhi,lh,hp,rh,List.nil_append]
    rw [List.zipWith_append hlen]
    rfl
  apply (localEdge_iff_window_variable 17 (by decide) _ _ hQ).mpr
  change prefixMatches 17 (seamHigh 17 Q).2 ∧
    middleWindow 17 Q=targetMiddle 17 (oddNineOut Q) ∧
    suffixMatches 17 (seamLow 17 Q).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hi,hhi] using hpre
  · simpa only [targetMiddle,htL,htR,List.nil_append] using hw
  · simpa only [seamLow,hl,hlo] using hsuf

#print axioms phase16_next_bounded
#print axioms phase16_zero_head
#print axioms phase17_actual_zeros_accepted

end N76FlexibleCaps
