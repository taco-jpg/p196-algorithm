import P196.Boundaries.Seam76.TenEdgeLimit.LeadingTenTransport
import P196.Boundaries.Seam76.MovingCutPorts.PhysicalLeft

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction N76Construction.WidthFour

set_option Elab.async false

/-! The list/window prefix extraction is the same elementary plumbing used
in LeadingTenTransport. The new restriction concerns all phase10 heads6,
independent of the later coefficient or right-tail choices. -/

private theorem even_singleton_left_head (t h c : Nat) (A : List Nat)
    (hl : lowInlet t=0) (hm : seamMove t=0)
    (hp : highLeft t (seamHigh t (h :: A)).2=[c]) :
    ∃ D, nextSeam t (h :: A)=(h%10+c) :: D := by
  let lo := (norm 10 A (h/10)).2
  let R := List.zipWith (· + ·) ((norm 10 A (h/10)).1 ++ lowHead t lo)
    ((seamHigh t (h :: A)).1.reverse ++ highRight t lo)
  have hlo : seamLow t (h :: A)=(h%10 :: (norm 10 A (h/10)).1,lo) := by
    simp [seamLow,hl,norm,lo]
  have hw : middleWindow t (h :: A)=(h%10+c) :: R := by
    unfold middleWindow middleOut
    rw [hlo,hp]
    rfl
  refine ⟨R.take A.length,?_⟩
  simp only [nextSeam,hm,hw,List.drop_zero,List.length_cons,List.take_succ_cons]

private theorem odd_head12_range (A : List Nat) (hA : ∀ x ∈ A, x≤18) :
    ∃ D h, 5≤h ∧ h≤6 ∧ oddNineOut (12 :: A)=h :: D := by
  let e := (norm 10 A.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have em : (12+e)%10=2+e := by omega
  let D := List.zipWith (· + ·) (norm 10 A 1).1 (norm 10 A.reverse 0).1.reverse
  refine ⟨D,5+e,by omega,by omega,?_⟩
  unfold oddNineOut
  simp only [List.reverse_cons,norm_append,norm,Prod.fst,Prod.snd,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.zipWith_cons_cons]
  change (3+(12+e)%10) :: D=(5+e) :: D
  rw [em,show 3+(2+e)=5+e by omega]

private theorem odd_zero_head78_range (h : Nat) (A : List Nat)
    (hh0 : 7≤h) (hh1 : h≤8) (hA : ∀ x ∈ A, x≤18) :
    ∃ D a, 14≤a ∧ a≤17 ∧ oddThirteenOut (h :: A)=a :: D := by
  let e := (norm 10 A.reverse 0).2
  have he : e≤1 := norm_carry_le_one 10 (by decide) A.reverse 0
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have hd : h/10=0 := by omega
  have hm : h%10=h := by omega
  have em : (h+e)%10=h+e := by omega
  let D := List.zipWith (· + ·) (norm 10 A 0).1 (norm 10 A.reverse 0).1.reverse
  refine ⟨D,2*h+e,by omega,by omega,?_⟩
  unfold oddThirteenOut
  simp only [List.reverse_cons,norm_append,norm,Nat.add_zero,hd,hm,Prod.fst,Prod.snd,
    List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.cons_append,List.zipWith_cons_cons]
  change (h+(h+e)%10) :: D=(2*h+e) :: D
  rw [em,show h+(h+e)=2*h+e by omega]

/-- Any actual phase10 source beginning with6 is incompatible with all six
original checks10..15 along the complete shared successor words. -/
theorem head6_no_six_original_edges (A Y : List Nat) :
    let Q10 := 6 :: A
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    ¬ (mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
       mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
       mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
       mwedgeOK 10 (localEdge 13 Q13 Q14)=true ∧
       mwedgeOK 10 (localEdge 14 Q14 (nextSeam 14 Q14))=true ∧
       mwedgeOK 10 (localEdge 15 (nextSeam 14 Q14) Y)=true) := by
  let Q10 := 6 :: A
  let Q11 := nextSeam 10 Q10
  let Q12 := oddNineOut Q11
  let Q13 := nextSeam 12 Q12
  let Q14 := oddThirteenOut Q13
  dsimp only
  rintro ⟨h10,h11,h12,h13,h14,h15⟩
  have b10 := ((accepted_iff_nextSeam 10 (by decide) _ _).mp h10).1.1
  have b11 := ((accepted_iff_nextSeam 11 (by decide) _ _).mp h11).1.1
  have b12 := ((accepted_iff_nextSeam 12 (by decide) _ _).mp h12).1.1
  have b13 := ((accepted_iff_nextSeam 13 (by decide) _ _).mp h13).1.1
  have b14 := ((accepted_iff_nextSeam 14 (by decide) _ _).mp h14).1.1
  change ∀ x ∈ Q11, x≤18 at b11
  change ∀ x ∈ Q12, x≤18 at b12
  change ∀ x ∈ Q13, x≤18 at b13
  change ∀ x ∈ Q14, x≤18 at b14
  have hA : ∀ x ∈ A, x≤18 := by
    intro x hx
    exact b10 x (List.mem_cons_of_mem _ hx)
  have ec := norm_carry_le_one 10 (by decide) A.reverse 1
    (fun x hx => hA x (List.mem_reverse.mp hx)) (by decide)
  have f10 := frames_checked ⟨10,by decide⟩
  have li10 : lowInlet 10=0 := congrArg Frame.lowIn f10
  have hi10 : highInlet 10 0=1 := congrArg Frame.highIn f10
  have mv10 : seamMove 10=0 := congrArg Frame.move f10
  have hl10 : highLeft 10 0=[6] := congrArg Frame.highLeft0 f10
  have eh10 : (seamHigh 10 (6 :: A)).2=0 := by
    simp only [seamHigh,hi10,List.reverse_cons,norm_append,norm,Prod.snd]
    omega
  obtain ⟨D,hd⟩ := even_singleton_left_head 10 6 6 A li10 mv10 (by rw [eh10,hl10])
  have hQ11 : Q11=12 :: D := hd
  have hD : ∀ x ∈ D, x≤18 := by
    intro x hx
    apply b11 x
    rw [hQ11]
    exact List.mem_cons_of_mem _ hx
  obtain ⟨E,h,hh0,hh1,he⟩ := odd_head12_range D hD
  have hQ12 : Q12=h :: E := by change oddNineOut Q11=_; rw [hQ11,he]
  have hE : ∀ x ∈ E, x≤18 := by
    intro x hx
    apply b12 x
    rw [hQ12]
    exact List.mem_cons_of_mem _ hx
  obtain ⟨F,hf⟩ := phase12_small_prefix h E (by omega) hE
  have hQ13 : Q13=(h+2) :: F := by change nextSeam 12 Q12=_; rw [hQ12,hf]
  have hF : ∀ x ∈ F, x≤18 := by
    intro x hx
    apply b13 x
    rw [hQ13]
    exact List.mem_cons_of_mem _ hx
  obtain ⟨G,a,ha0,ha1,hg⟩ := odd_zero_head78_range (h+2) F (by omega) (by omega) hF
  have hQ14 : Q14=a :: G := by change oddThirteenOut Q13=_; rw [hQ13,hg]
  have hG : ∀ x ∈ G, x≤18 := by
    intro x hx
    apply b14 x
    rw [hQ14]
    exact List.mem_cons_of_mem _ hx
  have gc := norm_carry_le_one 10 (by decide) G.reverse 0
    (fun x hx => hG x (List.mem_reverse.mp hx)) (by decide)
  have f14 := frames_checked ⟨14,by decide⟩
  have li14 : lowInlet 14=0 := congrArg Frame.lowIn f14
  have hi14 : highInlet 14 0=0 := congrArg Frame.highIn f14
  have mv14 : seamMove 14=0 := congrArg Frame.move f14
  have hl14 : highLeft 14 1=[8] := congrArg Frame.highLeft1 f14
  have eh14 : (seamHigh 14 (a :: G)).2=1 := by
    simp only [seamHigh,hi14,List.reverse_cons,norm_append,norm,Prod.snd]
    omega
  obtain ⟨R,hr⟩ := even_singleton_left_head 14 a 8 G li14 mv14 (by rw [eh14,hl14])
  change mwedgeOK 10 (localEdge 15 (nextSeam 14 Q14) Y)=true at h15
  rw [hQ14,hr] at h15
  have hmem := N76MovingCutPhysical.accepted_left_cut ⟨1,by decide⟩ (a%10+8) R Y h15
  have heq : a%10+8=11 := congrArg Prod.fst (List.mem_singleton.mp hmem)
  omega

#print axioms head6_no_six_original_edges

end N76FlexibleCaps
