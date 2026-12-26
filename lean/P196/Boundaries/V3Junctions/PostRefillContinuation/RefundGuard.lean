import P196.Boundaries.V3Junctions.PostRefillContinuation.Carry

/-! Source-derived extra-tile accounting at the later phase-zero core.
All normalization exits remain those of the complete source. -/
namespace V3PostRefillContinuation.RefundGuard
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre V3RefillSources
open V3RefillCompatibility.PostRefill
open V3RefillSupply.LateCore V3PostRefillContinuation.Core
open V3PostRefillContinuation.Port V3PostRefillContinuation.Carry
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def midPrefix (a : Nat) : List Nat := (middle4 a).take 3
private def midLast (a : Nat) : Nat := (middle4 a).getD 3 0
private def midExit (a : Nat) : Nat := (norm 10 (midPrefix a) (inlet5 a)).2

private theorem middle_split (a : Nat) :
    middle4 a=midPrefix a++[midLast a] := by
  simp [midPrefix,midLast,middle4]

private theorem middle_bounds (a : Nat) (ha : a≤7) :
    midLast a≤18 ∧ midExit a≤1 ∧ (low5 a).2≤1 := by
  have hb := (core_data 4 a (by decide) ha).2.1
  rw [phase4_core_formula 4 a (by decide) ha] at hb
  have hm : ∀ v ∈ middle4 a,v≤18 := by
    intro v hv
    exact hb v (List.mem_append_left _ hv)
  have he : inlet5 a≤1 := by unfold inlet5; omega
  refine ⟨?_,?_,norm_carry_le_one 10 (by decide) _ _ hm he⟩
  · apply hm
    rw [middle_split]
    simp
  · apply norm_carry_le_one 10 (by decide) _ _ ?_ he
    intro v hv
    exact hm v (List.mem_of_mem_take hv)

private theorem front_split (a : Nat) :
    ∃ A : List Nat, front a=A++
      [(midLast a+midExit a)%10+(midLast a+u a)%10] := by
  unfold front low5 high5
  rw [middle_split,norm_append]
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,norm_cons,norm_nil,List.reverse_cons]
  rw [List.zipWith_append (by simp [norm_length])]
  refine ⟨List.zipWith (·+·) (norm 10 (midPrefix a) (inlet5 a)).1
    (norm 10 (midPrefix a).reverse ((midLast a+u a)/10)).1.reverse,?_⟩
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left,midExit]

private theorem forward_last_pair (a : Nat) (A : List Nat) (f : Nat)
    (hf : front a=A++[f]) :
    ∃ D : List Nat, forward0 a=D++
      [(penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)%10+
          (f+(penultimate a+1)/10)%10,
       2+tailCarry a+(penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)/10+
          (penultimate a+1)%10] := by
  have hp : prefix0 a=A++[f,penultimate a] := by
    simp [prefix0,hf,List.append_assoc]
  unfold forward0 low0 high0
  rw [hp,norm_append]
  simp only [norm_cons,norm_nil,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append]
  simp only [List.cons_append,List.nil_append,norm_cons]
  simp only [List.reverse_cons,List.reverse_append,List.reverse_reverse]
  have hn : (((norm 10 A (inlet0 a)).1++
      [(f+(norm 10 A (inlet0 a)).2)%10])).length=
      (9*inlet0 a::(norm 10 A.reverse ((f+(penultimate a+1)/10)/10)).1.reverse).length := by
    simp [norm_length]
  have hr : ((norm 10 A (inlet0 a)).1++
      [(f+(norm 10 A (inlet0 a)).2)%10,
       (penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)%10])++
      [2+tailCarry a+(penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)/10]=
      ((norm 10 A (inlet0 a)).1++[(f+(norm 10 A (inlet0 a)).2)%10])++
      [(penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)%10,
       2+tailCarry a+(penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)/10] := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hr]
  have hs : 9*inlet0 a::
      (((norm 10 A.reverse ((f+(penultimate a+1)/10)/10)).1.reverse++
        [(f+(penultimate a+1)/10)%10])++[(penultimate a+1)%10])=
      (9*inlet0 a::(norm 10 A.reverse ((f+(penultimate a+1)/10)/10)).1.reverse)++
        [(f+(penultimate a+1)/10)%10,(penultimate a+1)%10] := by
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [hs]
  change ∃ D,List.zipWith (·+·) (_++[_,_])
    ((9*inlet0 a::(norm 10 A.reverse ((f+(penultimate a+1)/10)/10)).1.reverse)++
      [(f+(penultimate a+1)/10)%10,(penultimate a+1)%10])=D++_
  rw [List.zipWith_append hn]
  exact ⟨_,rfl⟩

private theorem refundable_middle (a : Nat) (ha : a≤7) (hw : tailCarry a=1)
    (htail : ∃ D : List Nat,forward0 a=D++[5,2,5]) :
    u a=1 ∧ (midLast a=10 ∨ midLast a=14) := by
  obtain ⟨hx,hq,hL⟩ := middle_bounds a ha
  let f := (midLast a+midExit a)%10+(midLast a+u a)%10
  obtain ⟨A,hA⟩ := front_split a
  change front a=A++[f] at hA
  have hf : f≤18 := by dsimp [f]; omega
  have hAb : ∀ x ∈ A,x≤18 := by
    intro x hx
    apply (next_core_data a ha).1 x
    simp only [nextCore,hA,List.mem_append]
    exact Or.inl (Or.inl hx)
  have hFc : (norm 10 A (inlet0 a)).2≤1 :=
    norm_carry_le_one 10 (by decide) _ _ hAb (by unfold inlet0; omega)
  have hfc : (f+(norm 10 A (inlet0 a)).2)/10≤1 := by omega
  obtain ⟨D,hD⟩ := forward_last_pair a A f hA
  obtain ⟨T,hT⟩ := htail
  have heq : D++
      [(penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)%10+
          (f+(penultimate a+1)/10)%10,
       2+tailCarry a+(penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)/10+
          (penultimate a+1)%10]=T++[5,2,5] := hD.symm.trans hT
  have hlast := congrArg (fun W : List Nat => W.reverse.getD 0 0) heq
  have hbefore := congrArg (fun W : List Nat => W.reverse.getD 1 0) heq
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.cons_append,List.getD_cons_zero,List.getD_cons_succ] at hlast hbefore
  have hu : u a≤1 := by dsimp [u]; omega
  have hu1 : u a=1 := by
    by_cases hu0 : u a=0
    · have hc1 : (low5 a).2=1 := by
        unfold tailCarry at hw
        rw [hu0] at hw
        omega
      have hp9 : penultimate a=9 := by simp [penultimate,hu0,hc1]
      rw [hp9,hw] at hlast
      omega
    · omega
  have hp : penultimate a=(low5 a).2 := by unfold penultimate; rw [hu1]; omega
  have hpbound : penultimate a≤1 := by omega
  have hlastq : (penultimate a+(f+(norm 10 A (inlet0 a)).2)/10)/10=0 := by omega
  have hp1 : penultimate a=1 := by rw [hlastq,hw] at hlast; omega
  have hfcase : f=1 ∨ f=10 := by
    rw [hp1] at hbefore
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at hbefore
    have hrem : (1+(f+(norm 10 A (inlet0 a)).2)/10)%10=
        1+(f+(norm 10 A (inlet0 a)).2)/10 := by omega
    rw [hrem] at hbefore
    by_cases hsmall : f≤8
    · have hm : f%10=f := by omega
      have hq0 : (f+(norm 10 A (inlet0 a)).2)/10=0 := by omega
      exact Or.inl (by omega)
    · by_cases hnine : f=9
      · have hm : f%10=9 := by omega
        omega
      · have hm : f%10=f-10 := by omega
        have hq1 : (f+(norm 10 A (inlet0 a)).2)/10=1 := by omega
        exact Or.inr (by omega)
  have hsplit : (low5 a).2=(midLast a+midExit a)/10 := by
    simp only [low5,middle_split,norm_append,norm_cons,norm_nil,midExit]
  have hq1 : (midLast a+midExit a)/10=1 := by omega
  have hr1 : (midLast a+1)/10=1 := by omega
  refine ⟨hu1,?_⟩
  dsimp only [f] at hfcase
  rw [hu1] at hfcase
  omega

private theorem large_parameters (a : Nat) (ha : a≤7) (hu : u a=1) :
    3≤a ∧ h a≤1 ∧ v a≤1 ∧
    x a=2*a+10-20*h a ∧ y a=4*a-5-9*h a ∧ z a=2*a-6 ∧
    v a=(4*a-5-9*h a)/10 := by
  have ha3 : 3≤a := by dsimp [u] at hu; omega
  have hh : h a=(2*a+1)/10 := by simp only [h,hu]
  have hhb : h a≤1 := by omega
  have hx : x a=2*a+10-20*h a := by
    dsimp [x]
    by_cases hh0 : h a=0 <;> omega
  have hy : y a=4*a-5-9*h a := by
    dsimp [y]
    rw [hu]
    have q0 : (2*a+4+h a)/10=1 := by omega
    omega
  have hz : z a=2*a-6 := by dsimp [z]; rw [hu]; omega
  have hv : v a=(4*a-5-9*h a)/10 := by simp only [v,hu,Nat.sub_self,Nat.add_zero,hy]
  exact ⟨ha3,hhb,by omega,hx,hy,hz,hv⟩

private theorem large_prefix (a : Nat) (ha : a≤7) (hu : u a=1) :
    prefix3 a=[4*a+v a-19*h a,8*a-9-19*h a-20*v a,4*a+v a-11] := by
  obtain ⟨ha3,hhb,hvb,hx,hy,hz,hv⟩ := large_parameters a ha hu
  have hh : h a=(2*a+1)/10 := by simp only [h,hu]
  have qx : (x a+h a)/10=1-h a := by rw [hx]; by_cases h0 : h a=0 <;> omega
  have qxv : (x a+v a)/10=1-h a := by rw [hx]; by_cases h0 : h a=0 <;> omega
  have qy : (y a+(1-h a))/10=v a := by
    rw [hy]
    by_cases h0 : h a=0 <;> by_cases v0 : v a=0 <;> omega
  have qy0 : y a/10=v a := by simp only [v,hu,Nat.sub_self,Nat.add_zero]
  have qz : (z a+v a)/10=0 := by rw [hz]; omega
  have qz1 : (z a+1)/10=0 := by rw [hz]; omega
  simp only [prefix3,second,hu,Nat.sub_self,Nat.add_zero,List.take_succ_cons,
    List.take_zero,List.cons.injEq,and_true]
  omega

private theorem large_low4 (a : Nat) (ha : a≤7) (hu : u a=1) : (low4 a).2=h a := by
  obtain ⟨ha3,hhb,hvb,hx,hy,hz,hv⟩ := large_parameters a ha hu
  have hh : h a=(2*a+1)/10 := by simp only [h,hu]
  have hp := large_prefix a ha hu
  have he : inlet4 a≤1 := by unfold inlet4; omega
  have hA : 4*a+v a-19*h a≤18 := by
    by_cases h0 : h a=0 <;> omega
  have hc : (4*a+v a-19*h a+inlet4 a)/10≤1 := by omega
  have qB : (8*a-9-19*h a-20*v a+(4*a+v a-19*h a+inlet4 a)/10)/10=1-v a := by
    by_cases h0 : h a=0 <;> by_cases v0 : v a=0 <;> omega
  have qC : (4*a+v a-11+(1-v a))/10=h a := by
    by_cases h0 : h a=0 <;> omega
  simp only [low4,hp,norm_cons,norm_nil,qB,qC]

private theorem large_last (a : Nat) (ha : a≤7) (hu : u a=1) :
    midLast a=5+h a+(4*a+v a-11)%10 := by
  have hp := large_prefix a ha hu
  have hl := large_low4 a ha hu
  simp [midLast,middle4,hu,hl,high4,hp,norm_cons]

private theorem refundable_parameter (a : Nat) (ha : a≤7) (hw : tailCarry a=1)
    (htail : ∃ D : List Nat,forward0 a=D++[5,2,5]) : a=6 ∨ a=7 := by
  obtain ⟨hu,hcase⟩ := refundable_middle a ha hw htail
  rw [large_last a ha hu] at hcase
  obtain ⟨ha3,hhb,hvb,hx,hy,hz,hv⟩ := large_parameters a ha hu
  have hh : h a=(2*a+1)/10 := by simp only [h,hu]
  by_cases h0 : h a=0
  · by_cases v0 : v a=0 <;> omega
  · by_cases v0 : v a=0 <;> omega

/- Only this actual output coefficient is checked after the preceding
tail equations have forced the two surviving source branches. -/
private theorem forced_column (r : Nat) (hr : r≤1) :
    (forward0 (6+r)).reverse.getD 2 0=3+4*r := by
  rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
  all_goals decide +kernel

theorem no_extra_v1_suffix (a : Nat) (ha : a≤7) (hw : tailCarry a=1) :
    ¬ ∃ D : List Nat,forward0 a=D++[5,2,5] := by
  intro htail
  have hcase := refundable_parameter a ha hw htail
  have har : a=6+(a-6) := by omega
  have hr : a-6≤1 := by omega
  have hc := forced_column (a-6) hr
  rw [←har] at hc
  obtain ⟨D,hD⟩ := htail
  have ht : (forward0 a).reverse.getD 2 0=5 := by
    rw [hD]
    simp [List.reverse_append]
  rw [hc] at ht
  omega

/-- Every complete later phase-zero cut removes at most one V1 tile.
Leading neutral removal is unrestricted here and is not credited for free.
The separate source-derived carry guard decides whether that one trim is
available. No later return or outside-port acceptance is asserted. -/
theorem phase0_trim_le_one (t a j p : Nat) (R : List Nat)
    (ht : t%6=0) (ha : a≤7)
    (hcut : capNext t (nextCore a)++capPort t (nextCore a)=
      List.replicate j 9++(R++rp (V (t+1)) p)) : p≤1 := by
  by_cases hp : p≤1
  · exact hp
  · have hw := positive_trim_requires_one t a j p R ht ha (by omega) hcut
    have ht1 : (t+1)%6=1 := by omega
    have hv : V (t+1)=[5,2,5] := by simp [V,ht1,N76AssemblyMod11.innerBands]
    obtain ⟨k,hk⟩ : ∃ k,p=(k+1)+1 := ⟨p-2,by omega⟩
    rw [(phase0_forward t a ht ha).2.2.1,
      (phase0_forward t a ht ha).2.2.2,hw,hv,hk,rp_succ'] at hcut
    have hcancel : forward0 a=(List.replicate j 9++R)++rp [5,2,5] (k+1) := by
      simpa only [Nat.reduceAdd,←List.append_assoc,List.append_left_inj] using hcut
    rw [rp_succ'] at hcancel
    have hs : ∃ D : List Nat,forward0 a=D++[5,2,5] := by
      refine ⟨(List.replicate j 9++R)++rp [5,2,5] k,?_⟩
      simpa only [List.append_assoc] using hcancel
    exact False.elim (no_extra_v1_suffix a ha hw hs)

#print axioms no_extra_v1_suffix
#print axioms phase0_trim_le_one
end V3PostRefillContinuation.RefundGuard
