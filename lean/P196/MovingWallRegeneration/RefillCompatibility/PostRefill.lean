import P196.MovingWallRegeneration.CoefficientNineRefill.Entry
import P196.MovingWallRegeneration.RefillSources.FixedBarrier
import P196.MovingWallRegeneration.SourceConnection.Regroup

/-! Symbolic post-refill transport for every entry parameter a<=7.
The definitions retain actual decimal quotient carries. No list of
parameter trials, independently selected carry, or old fixed-cut gate
is used. This is preparation for a source-return relation. -/
namespace V3RefillCompatibility.PostRefill
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def returned (a : Nat) : List Nat := [2*a,2*a+4,9,2,9,10]
def u (a : Nat) : Nat := (2*a+4)/10
def h (a : Nat) : Nat := (2*a+u a)/10
def x (a : Nat) : Nat := (2*a+(1-h a))%10+9*(1-h a)
def y (a : Nat) : Nat := (2*a+4+h a)%10+(2*a+u a)%10
def z (a : Nat) : Nat := (9+u a)%10+(2*a+4)%10
def first (a : Nat) : List Nat := [x a,y a,z a,11+u a,12,0]
def v (a : Nat) : Nat := (y a+(1-u a))/10
def second (a : Nat) : List Nat :=
 [(x a+h a)%10+(x a+v a)%10,
  (y a+(1-h a))%10+(y a+(1-u a))%10,
  (z a+v a)%10+(z a+1)%10,4+u a,5,1]

private theorem carries (a : Nat) (ha : a≤7) :
    u a≤1 ∧ h a≤1 ∧
    (2*a+(1-h a))/10=h a ∧ (2*a+4+h a)/10=u a ∧
    (9+u a)/10=u a ∧ (2+u a)/10=0 ∧ (2+u a)%10=2+u a := by
  by_cases hlo : a≤2
  · have hu : u a=0 := by dsimp [u]; omega
    have hh : h a=0 := by dsimp [h]; rw [hu]; omega
    rw [hu,hh]
    omega
  · have hu : u a=1 := by dsimp [u]; omega
    by_cases hmid : a≤4
    · have hh : h a=0 := by dsimp [h]; rw [hu]; omega
      rw [hu,hh]
      omega
    · have hh : h a=1 := by dsimp [h]; rw [hu]; omega
      rw [hu,hh]
      omega

/-- Complete actual phase2 cap and original RIGHT port, symbolically in a.
The two carry classes are decimal quotients, not case-selected inlets. -/
theorem phase2_transport (t a : Nat) (ht : t%6=2) (ha : a≤7) :
    highCarry t (returned a)=h a ∧ capIn t (returned a)=1-h a ∧
    capNext t (returned a)=first a ∧ capPort t (returned a)=V (t+1) := by
  obtain ⟨hu,hh,h1,h2,h3,h4,h5⟩ := carries a ha
  have he : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have hd : rightCarry t=1 := by simp [rightCarry,ht]
  have hc : highCarry t (returned a)=h a := by
    simp [highCarry,returned,norm_cons,hd,h,u]
  have hi : capIn t (returned a)=1-h a := by simp [capIn,hc]
  change highCarry t [2*a,2*a+4,9,2,9,10]=h a at hc
  change capIn t [2*a,2*a+4,9,2,9,10]=1-h a at hi
  have huDef : (2*a+4)/10=u a := rfl
  refine ⟨hc,hi,?_,?_⟩
  · rw [V3RefillSources.even_cap_whole t (returned a) he]
    simp [returned,first,x,y,z,hi,hc,hd,norm_cons,h1,h2,h3,h4,h5,huDef]
    omega
  · have hp := (even_right_port t 10 0 he (by decide) (by decide)).mpr
      (by simp [tailAllowed,ht])
    simpa [capPort,ho,returned,hi,norm_cons,h1,h2,h3,h4] using hp

private theorem first_head_neutral (a : Nat) : x a≠9 := by
  dsimp [x,h,u]
  omega

/-- Every first moving cut has zero neutral emission and can remove at
most the one complete output V tile. Absorbing that tile is retained as
one actual tile in the next cap; no free stock is created. -/
theorem first_cut_iff (t a j p : Nat) (R : List Nat)
    (ht : t%6=2) (ha : a≤7) :
    capNext t (returned a)++capPort t (returned a)=
      List.replicate j 9++(R++rp (V (t+1)) p) ↔
    j=0 ∧ p≤1 ∧ R=first a++rp (V (t+1)) (1-p) := by
  obtain ⟨_,_,hn,hp⟩ := phase2_transport t a ht ha
  have hm : (t+1)%6=3 := by omega
  have hv : V (t+1)=[2,5,5] := by simp [V,hm,N76AssemblyMod11.innerBands]
  constructor
  · intro heq
    have hj : j=0 := by
      cases j with
      | zero => rfl
      | succ j =>
        have he := congrArg (fun W : List Nat => W.headD 0) heq
        simp [hn,hp,first,List.replicate_succ] at he
        exact False.elim (first_head_neutral a he)
    have heq' : first a++[2,5,5]=R++rp [2,5,5] p := by
      simpa only [hn,hp,hv,hj,List.replicate_zero,List.nil_append] using heq
    have hple : p≤1 := by
      by_cases hple : p≤1
      · exact hple
      obtain ⟨k,hk⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
      have hrep : rp [2,5,5] p=(rp [2,5,5] k++[2,5,5])++[2,5,5] := by
        rw [hk,show k+2=(k+1)+1 by omega,rp_succ',rp_succ']
      have he := congrArg (fun W : List Nat => (W.reverse.drop 3).headD 0) heq'
      rw [hrep] at he
      simp [List.reverse_append,first] at he
    refine ⟨hj,hple,?_⟩
    have hp01 : p=0 ∨ p=1 := by omega
    rcases hp01 with rfl | rfl
    · simpa [rp,hv] using heq'.symm
    · have hr : R=first a := by simpa [rp] using heq'.symm
      simp [hr]
  · rintro ⟨rfl,hple,rfl⟩
    have hp01 : p=0 ∨ p=1 := by omega
    rcases hp01 with rfl | rfl <;> simp [hn,hp,rp]

private theorem second_carries (a : Nat) (ha : a≤7) :
    x a≤18 ∧ y a≤18 ∧ z a≤18 ∧ v a≤1 ∧
    (z a+1)/10=1-u a ∧ (x a+v a)/10=1-h a ∧
    (x a+h a)/10=1-h a ∧ (y a+(1-h a))/10=v a ∧
    (z a+v a)/10=1-u a := by
  by_cases hlo : a≤2
  · have hu : u a=0 := by dsimp [u]; omega
    have hh : h a=0 := by dsimp [h]; rw [hu]; omega
    simp [v,x,y,z,hu,hh]
    omega
  · have hu : u a=1 := by dsimp [u]; omega
    by_cases hmid : a≤4
    · have hh : h a=0 := by dsimp [h]; rw [hu]; omega
      simp [v,x,y,z,hu,hh]
      omega
    · have hh : h a=1 := by dsimp [h]; rw [hu]; omega
      simp [v,x,y,z,hu,hh]
      omega

private theorem phase3_base (t a : Nat) (ht : t%6=3) (ha : a≤7) :
    highCarry t (first a)=1-h a ∧ capIn t (first a)=h a ∧
    capNext t (first a)=second a ∧ capPort t (first a)=V (t+1) ∧
    (norm 10 (first a) (h a)).2=0 := by
  obtain ⟨hu,hh,_,_,_,_,_⟩ := carries a ha
  obtain ⟨hx,hy,hz,hv,hzq,hxq,hxl,hyl,hzl⟩ := second_carries a ha
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have huq : (11+u a+1)/10=1 := by omega
  have hur : (11+u a+1)%10=2+u a := by omega
  have hlq : (11+u a+(1-u a))/10=1 := by omega
  have hlr : (11+u a+(1-u a))%10=2 := by omega
  have hvc : (y a+(1-u a))/10=v a := rfl
  have hc : highCarry t (first a)=1-h a := by
    simp [highCarry,first,hd,norm_cons,huq,hzq,hvc,hxq]
  have hi : capIn t (first a)=h a := by simp [capIn,hc]; omega
  have hl : (norm 10 (first a) (h a)).2=0 := by
    simp [first,norm_cons,hxl,hyl,hzl,hlq]
  change highCarry t [x a,y a,z a,11+u a,12,0]=1-h a at hc
  change capIn t [x a,y a,z a,11+u a,12,0]=h a at hi
  refine ⟨hc,hi,?_,?_,hl⟩
  · simp [capNext,ho,capOdd,first,second,hi,hd,norm_cons,huq,hur,hzq,hvc,hxq,
      hxl,hyl,hzl,hlq,hlr]
    omega
  · have hp := (odd_port_arithmetic t 0 0 ho (by decide) (by decide)).2.mpr rfl
    simpa [capPort,ho,first,hi,norm_cons,hxl,hyl,hzl,hlq] using hp

/-- Every retained inner tile from the first cut is transported as one
actual next-phase tile. The full cap and original RIGHT port are explicit
for an arbitrary number of retained tiles, not just a literal row. -/
theorem phase3_with_tiles (t a e : Nat) (ht : t%6=3) (ha : a≤7) :
    highCarry t (first a++rp (V t) e)=1-h a ∧
    capIn t (first a++rp (V t) e)=h a ∧
    capNext t (first a++rp (V t) e)=second a++rp (V (t+1)) e ∧
    capPort t (first a++rp (V t) e)=V (t+1) := by
  obtain ⟨hu,hh,_,_,_,_,_⟩ := carries a ha
  obtain ⟨hb,hi0,hn0,hp0,hl0⟩ := phase3_base t a ht ha
  have ho : t%2=1 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have hm : (t+1)%6=4 := by omega
  have hv : V t=[2,5,5] := by simp [V,ht,N76AssemblyMod11.innerBands]
  have hvn : V (t+1)=[4,10,10] := by simp [V,hm,N76AssemblyMod11.innerBands]
  have hl : norm 10 (rp (V t) e) 0=(rp (V t) e,0) := by
    simpa [hv,norm_cons] using norm_rp_fix (b:=10) (W:=[2,5,5]) (cs:=0) (by decide) e
  have hr : norm 10 (rp (V t) e).reverse 0=((rp (V t) e).reverse,0) := by
    rw [reverse_rp]
    simpa [hv,norm_cons] using norm_rp_fix (b:=10) (W:=[5,5,2]) (cs:=0) (by decide) e
  have hbc : (norm 10 (first a).reverse 0).2=1-h a := by
    simpa only [highCarry,hd] using hb
  have hc : highCarry t (first a++rp (V t) e)=1-h a := by
    simp [highCarry,List.reverse_append,hd,norm_append,hr,hbc]
  have hi : capIn t (first a++rp (V t) e)=h a := by simp [capIn,hc]; omega
  have hlo : (norm 10 (first a++rp (V t) e) (h a)).2=0 := by
    simp [norm_append,hl0,hl]
  refine ⟨hc,hi,?_,?_⟩
  · have hz : List.zipWith (·+·) (norm 10 (first a) (h a)).1
        (norm 10 (first a).reverse 0).1.reverse=second a := by
      simpa only [capNext,ho,if_pos rfl,capOdd,hi0,hd] using hn0
    simp only [capNext,ho,if_pos rfl,capOdd,hi,hd,List.reverse_append,norm_append,
      hl0,hl,hr,List.reverse_reverse,Prod.fst,Prod.snd]
    rw [List.zipWith_append (by simp [norm_length]),hz,
      MovingWall.zipWith_rp (·+·) (V t) (V t) rfl e]
    simp [hv,hvn]
  · have hp : rightPort t 0=V (t+1) := by
      simpa only [capPort,ho,if_pos rfl,hi0,hl0] using hp0
    simpa only [capPort,ho,if_pos rfl,hi,hlo] using hp

private theorem linear_coordinates (a : Nat) (ha : a≤7) :
    x a+20*h a=2*a+10 ∧ y a+9*h a+9*u a=4*a+4 ∧
    z a+19*u a=2*a+13 := by
  by_cases hlo : a≤2
  · have hu : u a=0 := by dsimp [u]; omega
    have hh : h a=0 := by dsimp [h]; rw [hu]; omega
    simp [x,y,z,hu,hh]
    omega
  · have hu : u a=1 := by dsimp [u]; omega
    by_cases hmid : a≤4
    · have hh : h a=0 := by dsimp [h]; rw [hu]; omega
      simp [x,y,z,hu,hh]
      omega
    · have hh : h a=1 := by dsimp [h]; rw [hu]; omega
      simp [x,y,z,hu,hh]
      omega

private theorem second_nine_impossible (a H U Q Y K : Nat)
    (hH : H≤1) (hU : U≤1) (hY : Y+9*H+9*U=4*a+4)
    (hK : K+20*Q+H+U=2*Y+2) : K≠9 := by
  have he : K+20*Q+19*(H+U)=8*a+10 := by omega
  have hs : H+U=0 ∨ H+U=1 ∨ H+U=2 := by omega
  intro hk
  rcases hs with hs | hs | hs <;> omega

private theorem second_head_data (a : Nat) (ha : a≤7) :
    ((second a).headD 0=9 ↔ a=2) ∧ (second a).getD 1 0≠9 := by
  obtain ⟨hu,hh,_,_,_,_,_⟩ := carries a ha
  obtain ⟨_,_,_,hv,_,hxq,hxl,hyl,_⟩ := second_carries a ha
  obtain ⟨hx,hy,_⟩ := linear_coordinates a ha
  have hvc : (y a+(1-u a))/10=v a := rfl
  have hhead : (second a).headD 0+19*h a=4*a+v a := by
    simp only [second,List.headD_cons]
    have hl := Nat.mod_add_div (x a+h a) 10
    have hr := Nat.mod_add_div (x a+v a) 10
    omega
  have hnext : (second a).getD 1 0+20*v a+h a+u a=2*y a+2 := by
    simp only [second,List.getD_cons_succ,List.getD_cons_zero]
    have hl := Nat.mod_add_div (y a+(1-h a)) 10
    have hr := Nat.mod_add_div (y a+(1-u a)) 10
    omega
  constructor
  · constructor
    · intro h9
      have hbits : h a=0 ∨ h a=1 := by omega
      rcases hbits with hh0 | hh1
      · omega
      · have ha7 : a=7 := by omega
        subst a
        simp [v,y,h,u] at hhead h9
        omega
    · intro ha2
      subst a
      simp [second,v,x,y,z,h,u]
  · exact second_nine_impossible a (h a) (u a) (v a) (y a)
      ((second a).getD 1 0) hh hu hy hnext

private theorem second_neutral_prefix (a j : Nat) (ha : a≤7)
    (hj : j≤1) (hja : j=1 → a=2) :
    second a=List.replicate j 9++(second a).drop j := by
  have hj01 : j=0 ∨ j=1 := by omega
  rcases hj01 with rfl | rfl
  · simp
  · have hh := (second_head_data a ha).1.mpr (hja rfl)
    simpa [second] using hh

private theorem second_drop_last (a j : Nat) (hj : j≤1) :
    ((second a).drop j).getLast?=some 1 := by
  have hj01 : j=0 ∨ j=1 := by omega
  rcases hj01 with rfl | rfl <;> simp [second]

private theorem trim_four_band (S R : List Nat) (e p : Nat)
    (hS : S.getLast?=some 1)
    (heq : S++rp [4,10,10] e=R++rp [4,10,10] p) :
    p≤e ∧ R=S++rp [4,10,10] (e-p) := by
  by_cases hp : p≤e
  · refine ⟨hp,?_⟩
    have he : e=(e-p)+p := by omega
    rw [he,MovingWall.rp_add,←List.append_assoc] at heq
    simpa only [List.append_left_inj] using heq.symm
  · have hp' : p=(p-e)+e := by omega
    rw [hp',MovingWall.rp_add,←List.append_assoc] at heq
    have hcore : S=R++rp [4,10,10] (p-e) := by
      simpa only [List.append_left_inj] using heq
    obtain ⟨k,hk⟩ : ∃ k,p-e=k+1 := ⟨p-e-1,by omega⟩
    rw [hk,rp_succ'] at hcore
    have hlast := congrArg List.getLast? hcore
    simp [hS] at hlast

/-- Exact second moving-cut relation, including the sole possible neutral
emission. Its permission a=2 is derived from the actual output head.
The retained tile budget is e+1, including the original physical port. -/
theorem second_cut_iff (t a e j p : Nat) (R : List Nat)
    (ht : t%6=3) (ha : a≤7) :
    capNext t (first a++rp (V t) e)++capPort t (first a++rp (V t) e)=
      List.replicate j 9++(R++rp (V (t+1)) p) ↔
    j≤1 ∧ (j=1 → a=2) ∧ p≤e+1 ∧
      R=(second a).drop j++rp (V (t+1)) (e+1-p) := by
  obtain ⟨_,_,hn,hp⟩ := phase3_with_tiles t a e ht ha
  have hm : (t+1)%6=4 := by omega
  have hv : V (t+1)=[4,10,10] := by simp [V,hm,N76AssemblyMod11.innerBands]
  have hraw : capNext t (first a++rp (V t) e)++capPort t (first a++rp (V t) e)=
      second a++rp (V (t+1)) (e+1) := by
    rw [hn,hp,rp_succ']
    simp only [List.append_assoc]
  rw [hraw]
  constructor
  · intro heq
    have hj : j≤1 := by
      by_cases hle : j≤1
      · exact hle
      obtain ⟨k,hk⟩ : ∃ k,j=k+2 := ⟨j-2,by omega⟩
      have hh := congrArg (fun W : List Nat => W.getD 1 0) heq
      have he : (second a).getD 1 0=9 := by
        simpa [hk,List.replicate_succ,second] using hh
      exact False.elim ((second_head_data a ha).2 he)
    have hja : j=1 → a=2 := by
      intro hj1
      have hh := congrArg (fun W : List Nat => W.headD 0) heq
      apply (second_head_data a ha).1.mp
      simpa [hj1,second] using hh
    have hcore : (second a).drop j++rp [4,10,10] (e+1)=R++rp [4,10,10] p := by
      rw [second_neutral_prefix a j ha hj hja,List.append_assoc] at heq
      simpa only [hv,List.append_right_inj] using heq
    obtain ⟨hple,hr⟩ := trim_four_band _ R (e+1) p (second_drop_last a j hj) hcore
    exact ⟨hj,hja,hple,by simpa only [hv] using hr⟩
  · rintro ⟨hj,hja,hple,rfl⟩
    calc
      second a++rp (V (t+1)) (e+1)=
          (List.replicate j 9++(second a).drop j)++rp (V (t+1)) (e+1) :=
        congrArg (fun W => W++rp (V (t+1)) (e+1)) (second_neutral_prefix a j ha hj hja)
      _=List.replicate j 9++
          (((second a).drop j++rp (V (t+1)) (e+1-p))++rp (V (t+1)) p) := by
        simp only [List.append_assoc,←MovingWall.rp_add,Nat.sub_add_cancel hple]

#print axioms phase2_transport
#print axioms first_cut_iff
#print axioms phase3_with_tiles
#print axioms second_cut_iff
end V3RefillCompatibility.PostRefill
