import P196.Boundaries.Seam76.ForwardSeventeen.Tail1239104Propagation
import P196.Boundaries.Seam76.ForwardSeventeen.PhaseSeventeenPorts

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-- The large penultimate pair forces the actual low carry through9 or10.
The moving left cut removes one coefficient before the retained full suffix. -/
theorem phase15_large_small4_suffix (P : List Nat) (p r : Nat)
    (hP : ∀ x ∈ P, x≤18) (hp0 : 13≤p) (hp1 : p≤17)
    (hr0 : 9≤r) (hr1 : r≤10) :
    ∃ D q, (∀ x ∈ D, x≤18) ∧ (q=1 ∨ q=9) ∧
      nextSeam 15 (P ++ [p,r,4])=D ++ [q,9,10] := by
  let c := (norm 10 P 0).2
  let e := (norm 10 P.reverse 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) P.reverse 1
    (fun x hx => hP x (List.mem_reverse.mp hx)) (by decide)
  have pd : (p+c)/10=1 := by omega
  have rd : (r+1)/10=1 := by omega
  have rm : (r+1)%10=r-9 := by omega
  have ph : (p+r/10)/10=1 := by omega
  have hlo : norm 10 (P ++ [p,r,4]) 0=
      ((norm 10 P 0).1 ++ [(p+c)%10,r-9,5],0) := by
    rw [norm_append]
    change ((norm 10 P 0).1 ++ (norm 10 [p,r,4] c).1,
      (norm 10 [p,r,4] c).2)=_
    simp [norm,pd,rd,rm]
  have hhi : norm 10 (P ++ [p,r,4]).reverse 0=
      ([4,r%10,(p+r/10)%10] ++ (norm 10 P.reverse 1).1,e) := by
    simp [List.reverse_append,norm_append,norm,ph,e]
  have hf := frames_checked ⟨15,by decide⟩
  have hl : lowInlet 15=0 := congrArg Frame.lowIn hf
  have hi : highInlet 15 0=0 := congrArg Frame.highIn hf
  have hm : seamMove 15=1 := congrArg Frame.move hf
  have lh : lowHead 15 0=[5] := congrArg Frame.lowHead0 hf
  have rh : highRight 15 0=[5] := congrArg Frame.highRight0 hf
  have e01 : e=0 ∨ e=1 := by omega
  have hp : highLeft 15 e=[] := by
    rcases e01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highLeft0 hf
    · simpa only [h1] using congrArg Frame.highLeft1 hf
  let Z := List.zipWith (· + ·) (norm 10 P 0).1 (norm 10 P.reverse 1).1.reverse
  let v := (p+c)%10+(p+r/10)%10
  let q := r-9+r%10
  let R := Z ++ [v]
  have hq : q=1 ∨ q=9 := by dsimp only [q]; omega
  have hZ : ∀ x ∈ Z, x≤18 := by
    intro x hx
    change x∈List.zipWith (· + ·) _ _ at hx
    rw [← List.map_uncurry_zip_eq_zipWith] at hx
    obtain ⟨⟨a,b⟩,hab,hx⟩ := List.mem_map.mp hx
    obtain ⟨ha,hb⟩ := List.of_mem_zip hab
    have ha' := norm_digit_lt 10 (by decide) P 0 a ha
    have hb' := norm_digit_lt 10 (by decide) P.reverse 1 b (List.mem_reverse.mp hb)
    change a+b=x at hx
    omega
  have hR : ∀ x ∈ R, x≤18 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hZ x hx
    · have hv := List.mem_singleton.mp hx
      dsimp only [v] at hv
      omega
  have hRlen : R.length=P.length+1 := by simp [R,Z,norm_length]
  have hw : middleWindow 15 (P ++ [p,r,4])=R ++ [q,9,10] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hi]
    rw [hlo,hhi]
    simp only [Prod.fst,Prod.snd,hp,lh,rh,List.nil_append,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.cons_append,List.append_assoc]
    rw [List.zipWith_append (by simp [norm_length])]
    simp [R,Z,v,q,List.append_assoc]
  have hdrop : (R ++ [q,9,10]).drop 1=R.drop 1 ++ [q,9,10] :=
    List.drop_append_of_le_length (by omega)
  have hlen : (R.drop 1 ++ [q,9,10]).length=(P ++ [p,r,4]).length := by
    simp [hRlen]
  refine ⟨R.drop 1,q,(fun x hx => hR x (List.mem_of_mem_drop hx)),hq,?_⟩
  unfold nextSeam
  rw [hm,hw,hdrop,← hlen,List.take_length]

/-- Source suffix9,10 makes the last retained coefficient at original16
the actual binary low exit before it. The discarded coefficient remains2. -/
theorem phase16_910_suffix (R : List Nat) (hR : ∀ x ∈ R, x≤18) :
    ∃ E z, (∀ x ∈ E, x≤18) ∧ z≤1 ∧
      nextSeam 16 (R ++ [9,10])=E ++ [z] := by
  let c := (norm 10 R 0).2
  let e := (norm 10 R.reverse 1).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) R 0 hR (by decide)
  have he : e≤1 := norm_carry_le_one 10 (by decide) R.reverse 1
    (fun x hx => hR x (List.mem_reverse.mp hx)) (by decide)
  have cd : (9+c)/10=c := by omega
  have td : (10+c)/10=1 := by omega
  have tm : (10+c)%10=c := by omega
  have hlo : norm 10 (R ++ [9,10]) 0=
      ((norm 10 R 0).1 ++ [(9+c)%10,c],1) := by
    rw [norm_append]
    change ((norm 10 R 0).1 ++ (norm 10 [9,10] c).1,
      (norm 10 [9,10] c).2)=_
    simp [norm,cd,td,tm]
  have hhi : norm 10 (R ++ [9,10]).reverse 1=
      ([1,0] ++ (norm 10 R.reverse 1).1,e) := by
    simp [List.reverse_append,norm_append,norm,e]
  have hf := frames_checked ⟨16,by decide⟩
  have hl : lowInlet 16=0 := congrArg Frame.lowIn hf
  have hi : highInlet 16 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 16=0 := congrArg Frame.move hf
  have lh : lowHead 16 1=[1] := congrArg Frame.lowHead1 hf
  have rh : highRight 16 1=[] := congrArg Frame.highRight1 hf
  have e01 : e=0 ∨ e=1 := by omega
  have hp : highLeft 16 e=[3+e] := by
    rcases e01 with h0 | h1
    · simpa only [h0] using congrArg Frame.highLeft0 hf
    · simpa only [h1] using congrArg Frame.highLeft1 hf
  let L := (norm 10 R 0).1 ++ [(9+c)%10]
  let H := (3+e) :: (norm 10 R.reverse 1).1.reverse
  let E := List.zipWith (· + ·) L H
  have hlength : L.length=H.length := by simp [L,H,norm_length]
  have hElen : E.length=R.length+1 := by simp [E,L,H,norm_length]
  have hw : middleWindow 16 (R ++ [9,10])=E ++ [c,2] := by
    unfold middleWindow middleOut
    simp only [seamLow,seamHigh,hl,hi]
    rw [hlo,hhi]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := [c,1]) (l₂' := [0,1]) hlength
    simpa [lh,rh,hp,L,H,E,List.reverse_append,List.append_assoc] using hz
  have hlen : (E ++ [c]).length=(R ++ [9,10]).length := by simp [hElen]
  have hnext : nextSeam 16 (R ++ [9,10])=E ++ [c] := by
    unfold nextSeam
    rw [hm,hw,List.drop_zero]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      (List.take_left' (l₁ := E ++ [c]) (l₂ := [2]) hlen)
  have hQ : ∀ x ∈ R ++ [9,10], x≤18 := by
    intro x hx
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact hR x hx
    · decide
    · decide
  have hbound := phase16_next_bounded (R ++ [9,10]) hQ
  have hE : ∀ x ∈ E, x≤18 := by
    intro x hx
    apply hbound x
    rw [hnext]
    exact List.mem_append_left _ hx
  exact ⟨E,c,hE,hc,hnext⟩

#print axioms phase15_large_small4_suffix
#print axioms phase16_910_suffix

end N76FlexibleCaps
