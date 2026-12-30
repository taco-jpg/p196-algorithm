import P196.SeamPeriod76.TerminalFiveFourEdgeChain.PhaseSixTail

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

private theorem pair_bound (L H : List Nat)
    (hl : ∀ x ∈ L, x < 10) (hh : ∀ x ∈ H, x < 10) :
    ∀ x ∈ List.zipWith (· + ·) L H, x ≤ 18 := by
  intro x hx
  rw [← List.map_uncurry_zip_eq_zipWith] at hx
  obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
  obtain ⟨ha,hb⟩ := List.of_mem_zip hab
  have ha' := hl a ha
  have hb' := hh b hb
  change a+b=x at hx
  omega

private theorem core_mid1 (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    ∃ B r, (∀ x ∈ B, x ≤ 18) ∧ r ≤ 3 ∧
      tailOutCore 16 5 (A ++ [1]) = B ++ [r,10] := by
  let c := (norm 10 A 1).2
  let e := (norm 10 A.reverse 0).2
  let R := List.zipWith (· + ·) (norm 10 A 1).1 (norm 10 A.reverse 0).1.reverse
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) A 1 hA (by decide)
  have he : e ≤ 1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (A ++ [1]) 1 = ((norm 10 A 1).1 ++ [1+c],0) := by
    have hd : (1+c)/10=0 := by omega
    have hm : (1+c)%10=1+c := by omega
    rw [norm_append]
    change ((norm 10 A 1).1 ++ [(1+c)%10],(1+c)/10)=_
    rw [hd,hm]
  have hhigh : norm 10 (A ++ [1]).reverse 0 =
      (1 :: (norm 10 A.reverse 0).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  have hform : tailOutCore 16 5 (A ++ [1]) = (12+e) :: (R ++ [2+c,10]) := by
    unfold tailOutCore
    rw [hlow,hhigh]
    have hl : (norm 10 A 1).1.length = (norm 10 A.reverse 0).1.reverse.length := by
      simp [norm_length]
    have hm : (16+e)%10=6+e := by omega
    simp only [Prod.fst,Prod.snd,hm,List.reverse_cons,List.cons_append,List.append_assoc]
    rw [List.zipWith_cons_cons,List.zipWith_append hl]
    change (6+(6+e)) :: (R ++ [(1+c)+1,10]) = _
    rw [show 6+(6+e)=12+e by omega,show (1+c)+1=2+c by omega]
  have hKA : ∀ x ∈ A ++ [1], x ≤ 18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · have := List.mem_singleton.mp hx
      omega
  have hb := tailOutCore_bounded 16 5 (A ++ [1]) (by decide) hKA
  refine ⟨(12+e)::R,2+c,?_,by omega,?_⟩
  · intro x hx
    apply hb x
    rw [hform]
    exact List.mem_append_left _ hx
  · simpa only [List.cons_append] using hform

private theorem tail10_pair (B : List Nat) (r : Nat)
    (hB : ∀ x ∈ B, x ≤ 18) (hr : r ≤ 8) :
    ∃ D, (∀ x ∈ D, x ≤ 18) ∧ tailTenOut (B ++ [r,10]) = D ++ [r+1,2] := by
  let d := (norm 10 B 1).2
  let e := (norm 10 B.reverse 0).2
  have hd : d ≤ 1 := norm_carry_le_one 10 (by decide) B 1 hB (by decide)
  have he : e ≤ 1 := norm_carry_le_one 10 (by decide) B.reverse 0
    (fun x hx => hB x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (B ++ [r,10]) 1 =
      ((norm 10 B 1).1 ++ [r+d,0],1) := by
    have hdiv : (r+d)/10=0 := by omega
    have hmod : (r+d)%10=r+d := by omega
    rw [norm_append]
    change ((norm 10 B 1).1 ++ (norm 10 [r,10] d).1,(norm 10 [r,10] d).2)=_
    simp [norm,hdiv,hmod]
  have hhigh : norm 10 (B ++ [r,10]).reverse 1 =
      ([1,r+1] ++ (norm 10 B.reverse 0).1,e) := by
    have hdiv : (r+1)/10=0 := by omega
    have hmod : (r+1)%10=r+1 := by omega
    simp [List.reverse_append,norm_append,norm,hdiv,hmod,e]
  let L := (norm 10 B 1).1 ++ [r+d]
  let H := (7+e) :: (norm 10 B.reverse 0).1.reverse
  let D := List.zipWith (· + ·) L H
  have hlen : L.length=H.length := by simp [L,H,norm_length]
  have hld : ∀ x ∈ L, x<10 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact norm_digit_lt 10 (by decide) B 1 x hx
    · have hx' : x=r+d := List.mem_singleton.mp hx
      omega
  have hhd : ∀ x ∈ H, x<10 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact norm_digit_lt 10 (by decide) B.reverse 0 x (List.mem_reverse.mp hx)
  refine ⟨D,pair_bound L H hld hhd,?_⟩
  unfold tailTenOut
  rw [hlow,hhigh]
  have hz := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [0,1]) (l₂' := [r+1,1]) hlen
  simpa [L,H,D,List.reverse_append,List.append_assoc,Nat.add_comm] using hz

private theorem odd9_small_pair (D : List Nat) (r : Nat)
    (hD : ∀ x ∈ D, x ≤ 18) (hr : r ≤ 8) :
    ∃ C, (∀ x ∈ C, x ≤ 18) ∧ oddNineOut (D ++ [r,2]) = C ++ [4] := by
  let c := (norm 10 D 1).2
  have hc : c ≤ 1 := norm_carry_le_one 10 (by decide) D 1 hD (by decide)
  have hlow : norm 10 (D ++ [r,2]) 1 = ((norm 10 D 1).1 ++ [r+c,2],0) := by
    have hd : (r+c)/10=0 := by omega
    have hm : (r+c)%10=r+c := by omega
    rw [norm_append]
    change ((norm 10 D 1).1 ++ (norm 10 [r,2] c).1,(norm 10 [r,2] c).2)=_
    simp [norm,hd,hm]
  have hhigh : (norm 10 (D ++ [r,2]).reverse 0).1.reverse =
      (norm 10 D.reverse 0).1.reverse ++ [r,2] := by
    have hd : r/10=0 := by omega
    have hm : r%10=r := by omega
    simp [List.reverse_append,norm_append,norm,hd,hm]
  let R := List.zipWith (· + ·) (norm 10 D 1).1 (norm 10 D.reverse 0).1.reverse
  have hRb : ∀ x ∈ R, x ≤ 18 := pair_bound _ _
    (norm_digit_lt 10 (by decide) D 1)
    (fun x hx => norm_digit_lt 10 (by decide) D.reverse 0 x (List.mem_reverse.mp hx))
  refine ⟨R ++ [2*r+c],?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hRb x hx
    · have hx' : x=2*r+c := List.mem_singleton.mp hx
      omega
  · unfold oddNineOut
    rw [hlow,hhigh]
    simp only [Prod.fst]
    rw [List.zipWith_append (by simp [norm_length])]
    change R ++ [r+c+r,4] = (R ++ [2*r+c]) ++ [4]
    rw [show r+c+r=2*r+c by omega]
    simp

def tailFourOut (C : List Nat) : List Nat :=
  List.zipWith (· + ·)
    ((norm 10 C 0).1 ++ [4+(norm 10 C 0).2])
    ((6+(norm 10 C.reverse 0).2) :: (norm 10 C.reverse 0).1.reverse)

/-- Complete original phase10 sufficiency for a bounded word ending in4. -/
theorem phase10_tail4_accepted (C : List Nat) (hC : ∀ x ∈ C, x ≤ 18) :
    mwedgeOK 10 (localEdge 10 (C ++ [4]) (tailFourOut C)) = true := by
  have h := frames_checked ⟨10,by decide⟩
  have hl : lowInlet 10=0 := congrArg Frame.lowIn h
  have hh : highInlet 10 0=1 := congrArg Frame.highIn h
  have hlh : lowHead 10 0=[0] := congrArg Frame.lowHead0 h
  have hhl0 : highLeft 10 0=[6] := congrArg Frame.highLeft0 h
  have hhl1 : highLeft 10 1=[7] := congrArg Frame.highLeft1 h
  have hhr : highRight 10 0=[] := congrArg Frame.highRight0 h
  have hp0 : prefixMatches 10 0 := of_decide_eq_true (congrArg Frame.prefix0 h)
  have hp1 : prefixMatches 10 1 := of_decide_eq_true (congrArg Frame.prefix1 h)
  have hs : suffixMatches 10 0 := of_decide_eq_true (congrArg Frame.suffix0 h)
  have htl : targetLeft 10=[] := congrArg Frame.targetLeft h
  have htr : targetRight 10=[5] := congrArg Frame.targetRight h
  have cl := norm_carry_le_one 10 (by decide) C 0 hC (by decide)
  have cr := norm_carry_le_one 10 (by decide) C.reverse 0
    (fun x hx => hC x (List.mem_reverse.mp hx)) (by decide)
  have hlow : norm 10 (C ++ [4]) 0 = ((norm 10 C 0).1 ++ [4+(norm 10 C 0).2],0) := by
    have hd : (4+(norm 10 C 0).2)/10=0 := by omega
    have hm : (4+(norm 10 C 0).2)%10=4+(norm 10 C 0).2 := by omega
    rw [norm_append]
    simp only [norm,hd,hm]
  have hhigh : norm 10 (C ++ [4]).reverse 1 =
      (5 :: (norm 10 C.reverse 0).1,(norm 10 C.reverse 0).2) := by
    simp [List.reverse_append,norm_append,norm]
  have cr01 : (norm 10 C.reverse 0).2=0 ∨ (norm 10 C.reverse 0).2=1 := by omega
  have hp : prefixMatches 10 (norm 10 C.reverse 0).2 := by
    rcases cr01 with hc | hc
    · simpa only [hc] using hp0
    · simpa only [hc] using hp1
  have hleft : highLeft 10 (norm 10 C.reverse 0).2=[6+(norm 10 C.reverse 0).2] := by
    rcases cr01 with hc | hc
    · simp only [hc,hhl0]
    · simp only [hc,hhl1]
  have hlen : ((norm 10 C 0).1 ++ [4+(norm 10 C 0).2]).length =
      ((6+(norm 10 C.reverse 0).2) :: (norm 10 C.reverse 0).1.reverse).length := by
    simp [norm_length]
  have hw : middleWindow 10 (C ++ [4])=tailFourOut C ++ [5] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hh,hlow,hhigh,Prod.fst,Prod.snd,hlh,hhr,hleft,
      List.reverse_cons,List.append_nil]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [0]) (l₂' := [5]) hlen
    simpa [tailFourOut,List.append_assoc] using hz
  have hb : ∀ x ∈ C ++ [4], x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hC x hx
    · have := List.mem_singleton.mp hx
      omega
  apply (localEdge_iff_window_variable 10 (by decide) _ _ hb).mpr
  change prefixMatches 10 (seamHigh 10 (C ++ [4])).2 ∧
    middleWindow 10 (C ++ [4])=targetMiddle 10 (tailFourOut C) ∧
    suffixMatches 10 (seamLow 10 (C ++ [4])).2
  refine ⟨?_,?_,?_⟩
  · simpa only [seamHigh,hh,hhigh,Prod.snd] using hp
  · simpa only [targetMiddle,htl,htr,List.nil_append] using hw
  · simpa only [seamLow,hl,hlow,Prod.snd] using hs

theorem mid1_phase10_suffix (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    ∃ C, (∀ x ∈ C, x ≤ 18) ∧
      oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1]))) = C ++ [4] := by
  obtain ⟨B,r,hB,hr,hcore⟩ := core_mid1 A hA
  obtain ⟨D,hD,hpair⟩ := tail10_pair B r hB (by omega)
  obtain ⟨C,hC,hfinal⟩ := odd9_small_pair D (r+1) hD (by omega)
  refine ⟨C,hC,?_⟩
  rw [hcore,hpair]
  exact hfinal

/-- The actual phase10 source produced from a phase7 middle ending in1
continues through the next original checker edge. -/
theorem phase10_after_mid1 (A : List Nat) (hA : ∀ x ∈ A, x ≤ 18) :
    let Q := oddNineOut (tailTenOut (tailOutCore 16 5 (A ++ [1])))
    mwedgeOK 10 (localEdge 10 Q (nextSeam 10 Q)) = true := by
  obtain ⟨C,hC,hform⟩ := mid1_phase10_suffix A hA
  dsimp only
  rw [hform]
  exact guarded_next_accepted 10 (by decide) _
    ((accepted_iff_nextSeam 10 (by decide) _ _).mp (phase10_tail4_accepted C hC)).1

#print axioms phase10_tail4_accepted
#print axioms mid1_phase10_suffix
#print axioms phase10_after_mid1

end N76FlexibleCaps
