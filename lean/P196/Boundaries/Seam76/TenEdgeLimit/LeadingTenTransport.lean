import P196.Boundaries.Seam76.TenEdgeLimit.LeadingTenPrefix

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

private theorem next_prefix_one (t a l c lo hi : Nat) (A L H : List Nat)
    (hm : seamMove t=0) (hl : seamLow t (a :: A)=(l :: L,lo))
    (hh : seamHigh t (a :: A)=(H,hi)) (hp : highLeft t hi=[c]) :
    ∃ D, nextSeam t (a :: A)=(l+c) :: D := by
  refine ⟨(List.zipWith (· + ·) (L ++ lowHead t lo)
    (H.reverse ++ highRight t lo)).take A.length,?_⟩
  simp only [nextSeam,middleWindow,middleOut,hm,hl,hh,Prod.fst,Prod.snd,hp,
    List.drop_zero,List.length_cons,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.take_succ_cons]

private theorem next_prefix_two (t a b l₀ l₁ h c lo hi : Nat) (A L H : List Nat)
    (hm : seamMove t=0) (hl : seamLow t (a :: b :: A)=(l₀ :: l₁ :: L,lo))
    (hh : seamHigh t (a :: b :: A)=(H ++ [h],hi)) (hp : highLeft t hi=[c]) :
    ∃ D, nextSeam t (a :: b :: A)=(l₀+c) :: (l₁+h) :: D := by
  refine ⟨(List.zipWith (· + ·) (L ++ lowHead t lo)
    (H.reverse ++ highRight t lo)).take A.length,?_⟩
  simp only [nextSeam,middleWindow,middleOut,hm,hl,hh,Prod.fst,Prod.snd,hp,
    List.drop_zero,List.length_cons,List.cons_append,List.nil_append,
    List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.zipWith_cons_cons,List.take_succ_cons]

/-- The actual phase10 frame transports [5,q] to [11,q-4]. No discarded
right coefficient or acceptance premise is used in this left projection. -/
theorem phase10_prefix5 (q : Nat) (F : List Nat)
    (hq0 : 11≤q) (hq1 : q≤14) (hF : ∀ x ∈ F, x≤18) :
    ∃ G, nextSeam 10 (5 :: q :: F)=11 :: (q-4) :: G := by
  let e := (norm 10 F.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) F.reverse 1
    (fun x hx => hF x (List.mem_reverse.mp hx)) (by decide)
  have qd : q/10=1 := by omega
  have qm : q%10=q-10 := by omega
  have ed : (q+e)/10=1 := by omega
  have hf := frames_checked ⟨10,by decide⟩
  have hl : lowInlet 10=0 := congrArg Frame.lowIn hf
  have hh : highInlet 10 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 10=0 := congrArg Frame.move hf
  have hp : highLeft 10 0=[6] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 10 (5 :: q :: F)=
      (5 :: (q-10) :: (norm 10 F 1).1,(norm 10 F 1).2) := by
    simp [seamLow,hl,norm,qd,qm]
  have hhi : seamHigh 10 (5 :: q :: F)=
      (((norm 10 F.reverse 1).1 ++ [(q+e)%10]) ++ [6],0) := by
    simp only [seamHigh,hh,List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 F.reverse 1).1 ++ (norm 10 [q,5] e).1,
      (norm 10 [q,5] e).2)=_
    simp [norm,ed,List.append_assoc]
  obtain ⟨G,hG⟩ := next_prefix_two 10 5 q 5 (q-10) 6 6 _ _ F _ _ hm hlo hhi hp
  refine ⟨G,?_⟩
  simpa only [show 5+6=11 from rfl,show q-10+6=q-4 by omega] using hG

/-- Small actual source heads leave high exit0 at phase12. -/
theorem phase12_small_prefix (a : Nat) (A : List Nat)
    (ha : a≤8) (hA : ∀ x ∈ A, x≤18) :
    ∃ D, nextSeam 12 (a :: A)=(a+2) :: D := by
  let e := (norm 10 A.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have ad : a/10=0 := by omega
  have am : a%10=a := by omega
  have ed : (a+e)/10=0 := by omega
  have em : (a+e)%10=a+e := by omega
  have hf := frames_checked ⟨12,by decide⟩
  have hl : lowInlet 12=0 := congrArg Frame.lowIn hf
  have hh : highInlet 12 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 12=0 := congrArg Frame.move hf
  have hp : highLeft 12 0=[2] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 12 (a :: A)=
      (a :: (norm 10 A 0).1,(norm 10 A 0).2) := by
    simp only [seamLow,hl,norm,Nat.add_zero,ad,am]
  have hhi : seamHigh 12 (a :: A)=
      ((norm 10 A.reverse 1).1 ++ [a+e],0) := by
    simp only [seamHigh,hh,List.reverse_cons]
    rw [norm_append]
    change ((norm 10 A.reverse 1).1 ++ [(a+e)%10],(a+e)/10)=_
    rw [ed,em]
  exact next_prefix_one 12 a a 2 _ _ A _ _ hm hlo hhi hp

/-- The small second coefficient clears the actual inward high carry before
the source4, so the full next word begins [6,m+4]. -/
theorem phase12_prefix4_small (m : Nat) (A : List Nat)
    (hm0 : m≤2) (hA : ∀ x ∈ A, x≤18) :
    ∃ D, nextSeam 12 (4 :: m :: A)=6 :: (m+4) :: D := by
  let e := (norm 10 A.reverse 1).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have md : m/10=0 := by omega
  have mm : m%10=m := by omega
  have ed : (m+e)/10=0 := by omega
  have em : (m+e)%10=m+e := by omega
  have hf := frames_checked ⟨12,by decide⟩
  have hl : lowInlet 12=0 := congrArg Frame.lowIn hf
  have hh : highInlet 12 0=1 := congrArg Frame.highIn hf
  have hm : seamMove 12=0 := congrArg Frame.move hf
  have hp : highLeft 12 0=[2] := congrArg Frame.highLeft0 hf
  have hlo : seamLow 12 (4 :: m :: A)=
      (4 :: m :: (norm 10 A 0).1,(norm 10 A 0).2) := by
    simp [seamLow,hl,norm,md,mm]
  have hhi : seamHigh 12 (4 :: m :: A)=
      (((norm 10 A.reverse 1).1 ++ [m+e]) ++ [4],0) := by
    simp only [seamHigh,hh,List.reverse_cons,List.append_assoc]
    rw [norm_append]
    change ((norm 10 A.reverse 1).1 ++ (norm 10 [m,4] e).1,
      (norm 10 [m,4] e).2)=_
    simp [norm,ed,em,List.append_assoc]
  exact next_prefix_two 12 4 m 4 m 4 2 _ _ A _ _ hm hlo hhi hp

/-- The actual phase14 left prefix is fixed by its large source head. -/
theorem phase14_prefix10to12 (a : Nat) (A : List Nat)
    (ha0 : 10≤a) (ha1 : a≤12) (hA : ∀ x ∈ A, x≤18) :
    ∃ D, nextSeam 14 (a :: A)=(a-2) :: D := by
  let e := (norm 10 A.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have ad : a/10=1 := by omega
  have am : a%10=a-10 := by omega
  have ed : (a+e)/10=1 := by omega
  have hf := frames_checked ⟨14,by decide⟩
  have hl : lowInlet 14=0 := congrArg Frame.lowIn hf
  have hh : highInlet 14 0=0 := congrArg Frame.highIn hf
  have hm : seamMove 14=0 := congrArg Frame.move hf
  have hp : highLeft 14 1=[8] := congrArg Frame.highLeft1 hf
  have hlo : seamLow 14 (a :: A)=
      ((a-10) :: (norm 10 A 1).1,(norm 10 A 1).2) := by
    simp only [seamLow,hl,norm,Nat.add_zero,ad,am]
  have hhi : seamHigh 14 (a :: A)=
      ((norm 10 A.reverse 0).1 ++ [(a+e)%10],1) := by
    simp only [seamHigh,hh,List.reverse_cons]
    rw [norm_append]
    change ((norm 10 A.reverse 0).1 ++ [(a+e)%10],(a+e)/10)=_
    rw [ed]
  obtain ⟨D,hD⟩ := next_prefix_one 14 a (a-10) 8 _ _ A _ _ hm hlo hhi hp
  exact ⟨D,by simpa only [show a-10+8=a-2 by omega] using hD⟩

#print axioms phase10_prefix5
#print axioms phase12_small_prefix
#print axioms phase12_prefix4_small
#print axioms phase14_prefix10to12

end N76FlexibleCaps
