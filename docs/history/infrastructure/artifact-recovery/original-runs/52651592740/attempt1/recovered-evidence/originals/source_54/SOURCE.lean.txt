import P196.W20ScalarT240.Terminal56SixSixteenTwelveThreeSeventhsAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenTwelveSmall61Actual

namespace W20ScalarT240.Terminal56SixSixteenTwelveThreeSevenths
open ColumnNormalization Terminal56SixSixteenTwelveSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (j : Fin 3) (x : Fin 19) (a b c A C : Fin 2) (y t z : Nat) : Prop where
  future : Terminal56SixSixteenTwelveSmall61.ActualProfile width rows base
  prior : Terminal56SixSixteenTwelveSeventh.ActualProfile width rows base j x a b c A C y t z
  selected : (j.val=1 ∧ x.val=5 ∧ MiddleImage y A.val t z b.val) ∨
    ((j.val=0 ∨ j.val=2) ∧ x.val=15 ∧ OuterImage y A.val t z b.val)

theorem caps_phase56_six_sixteen_twelve_three_sevenths_source_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12) :
    ∃ (j : Fin 3) (x : Fin 19) (a b c A C : Fin 2) (y t z : Nat),
      ActualProfile width rows base j x a b c A C y t z := by
  have future :=
    Terminal56SixSixteenTwelveSmall61.caps_phase56_six_sixteen_twelve_three_sevenths_profile
      width rows hc base hb h56 h16 h12
  obtain ⟨j,x,a,b,c,A,C,y,t,z,p⟩ := future.prior.prior.prior
  have zvalues : z∈[3,7,8] := by
    simpa only [p.zval] using future.seventh55
  have hy : y<10 := by
    have link := p.link53
    omega
  let Y : Fin 10 := ⟨y,hy⟩
  have selected : (j.val=1 ∧ x.val=5 ∧ MiddleImage y A.val t z b.val) ∨
      ((j.val=0 ∨ j.val=2) ∧ x.val=15 ∧ OuterImage y A.val t z b.val) := by
    rcases p.selected with ⟨hj,hx,range⟩ | ⟨hj,hx,range⟩
    · have tailT : t=tail54 0 Y A := by
        simpa only [hx] using p.image54
      have tailZ : z=tail55 0 Y A C := by
        rw [tail55,←tailT,←p.link54]
        exact p.image55
      have projected := middle_refined Y A C p.link53
        (by simpa only [tailZ] using zvalues)
      have image : MiddleImage y A.val t z b.val := by
        simpa only [←tailT,←tailZ,←p.link54] using projected
      exact Or.inl ⟨hj,hx,image⟩
    · have lower : 5≤y := by
        have values := range.1
        simp only [List.mem_cons,List.not_mem_nil,or_false] at values
        omega
      have tailT : t=tail54 1 Y A := by
        simpa only [hx] using p.image54
      have tailZ : z=tail55 1 Y A C := by
        rw [tail55,←tailT,←p.link54]
        exact p.image55
      have projected := outer_refined Y A C lower p.link53
        (by simpa only [tailZ] using zvalues)
      have image : OuterImage y A.val t z b.val := by
        simpa only [←tailT,←tailZ,←p.link54] using projected
      exact Or.inr ⟨hj,hx,image⟩
  exact ⟨j,x,a,b,c,A,C,y,t,z,{future := future,prior := p,selected := selected}⟩

theorem caps_phase56_six_sixteen_twelve_outer52_preimage
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h12 : (rows.getD (base+56) []).getD 5 0=12)
    (hFifteen : (rows.getD (base+53) []).getD 5 0=15) :
    ((rows.getD (base+53) []).getD 6 0=5 ∧
      (rows.getD (base+52) []).getD 7 0=0) ∨
    ((rows.getD (base+53) []).getD 6 0=7 ∧
      ((rows.getD (base+52) []).getD 7 0=2 ∨
       (rows.getD (base+52) []).getD 7 0=11)) := by
  obtain ⟨j,x,a,b,c,A,C,y,t,z,p⟩ :=
    caps_phase56_six_sixteen_twelve_three_sevenths_source_profile
      width rows hc base hb h56 h16 h12
  have xv : x.val=15 := p.prior.source.xval.trans hFifteen
  have values : y∈[5,7] := by
    rcases p.selected with ⟨_,bad,_⟩ | ⟨_,_,image⟩
    · omega
    · simp only [OuterImage,List.mem_cons,List.not_mem_nil,or_false,
        Prod.mk.injEq] at image
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
  have actualValues : (rows.getD (base+53) []).getD 6 0∈[5,7] := by
    simpa only [p.prior.yval] using values
  obtain ⟨j0,x0,a0,b0,c0,source,choice⟩ := p.prior.original.source
  have xv0 : x0.val=15 := source.xval.trans hFifteen
  rcases choice with ⟨_,bad,_,_⟩ | ⟨_,s,t0,u,v,w,z0,r,y0,f,D,A0,q⟩
  · omega
  · have five : z0.val=5 := by
      rcases q.seventh52 with ⟨bad,_⟩ | ⟨_,good⟩
      · omega
      · exact good
    have yvalues : y0.val∈[5,7] := by
      simpa only [q.yval] using actualValues
    have image := q.cell_image
    rw [five] at image
    have selected := outer_preimage r.val D.val y0.val
      (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ D.isLt) yvalues image
    simpa only [q.yval,q.rval] using selected

#print axioms caps_phase56_six_sixteen_twelve_three_sevenths_source_profile
#print axioms caps_phase56_six_sixteen_twelve_outer52_preimage
end W20ScalarT240.Terminal56SixSixteenTwelveThreeSevenths
