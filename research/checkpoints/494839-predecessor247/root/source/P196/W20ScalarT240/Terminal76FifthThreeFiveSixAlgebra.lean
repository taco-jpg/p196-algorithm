import P196.W20ScalarT240.Terminal76FifthThreeReturnAlgebra

/-! Correlated return-five and return-six scalar consequences. -/
namespace W20ScalarT240.Terminal76FifthThreeFiveSix
open Terminal76FifthThreeReturn
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option profiler true
set_option profiler.threshold 100

theorem five_six_fixed_cells (w a b c e t u v x : Nat)
    (hb : b≤1) (hc : c≤1) (he : e≤1)
    (et : t=w%10+3+(w+a)/10)
    (eu : u=t%10+(t+b)%10)
    (ev : v=(u+1)%10+5+(u+c)/10)
    (hp : ThreeReturnProfile w a b e x) (hx : x=5 ∨ x=6) :
    w=9 ∧ a=1 ∧ b=0 ∧ t=13 ∧ u=6 ∧ v=12 ∧ x=5+e := by
  have bits : w=9 ∧ a=1 ∧ b=0 ∧ x=5+e := by
    rcases hp with ⟨_,_,_,h⟩ | ⟨_,h⟩ | ⟨ww,aa,h⟩
    · rcases hx with hx | hx <;> omega
    · rcases hx with hx | hx <;> omega
    · exact ⟨ww,aa,by rcases hx with hx | hx <;> omega,by omega⟩
  have tt : t=13 := by simpa only [bits.1,bits.2.1] using et
  have uu : u=6 := by simpa only [tt,bits.2.2.1] using eu
  have q : (u+c)/10=0 := by omega
  have vv : v=12 := by omega
  exact ⟨bits.1,bits.2.1,bits.2.2.1,tt,uu,vv,bits.2.2.2⟩

#print axioms five_six_fixed_cells

theorem five_six_last_formulas (w z a b c e t r u s v k y : Nat)
    (w9 : w=9) (qa : (z+a)/10=1) (t13 : t=13)
    (u6 : u=6) (v12 : v=12) (sb : s≤18) (cb : c≤1)
    (er : r=(z+w/10)%10+(w+(z+a)/10)%10)
    (es : s=(r+t/10)%10+(r+b)%10)
    (ek : k=(s+(u+1)/10)%10+(u+(s+c)/10)%10)
    (ey : y=(k+(v+1)/10)%10+(k+e)%10) :
    r=z%10 ∧ s=(r+1)%10+(r+b)%10 ∧
    k=s%10+6+(s+c)/10 ∧ y=(k+1)%10+(k+e)%10 := by
  have rr : r=z%10 := by simpa only [w9,qa] using er
  have ss : s=(r+1)%10+(r+b)%10 := by simpa only [t13] using es
  have q : (s+c)/10≤1 := by omega
  have rem : (6+(s+c)/10)%10=6+(s+c)/10 := by omega
  have kk : k=s%10+6+(s+c)/10 := by
    rw [u6] at ek
    change k=s%10+(6+(s+c)/10)%10 at ek
    rw [rem] at ek
    omega
  exact ⟨rr,ss,kk,by simpa only [v12] using ey⟩

#print axioms five_six_last_formulas

theorem five_late_cover (z a b c e r s k y : Nat)
    (zb : z≤18) (ab : a≤1) (bb : b≤1) (cb : c≤1) (eb : e≤1)
    (sb : s≤18)
    (qa : (z+a)/10=1) (qb : (r+b)/10=0)
    (er : r=z%10) (es : s=(r+1)%10+(r+b)%10)
    (ek : k=s%10+6+(s+c)/10) (qe : (k+e)/10=0)
    (ey : y=(k+1)%10+(k+e)%10) :
    (z=10 ∨ z=11 ∨ z=14 ∨ z=15) ∧
    (y=9 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18) := by
  have rb : r≤9 := by have h := Nat.mod_lt z (by decide : 0<10); omega
  have rsmall : r≤8 := by
    apply Decidable.by_contra
    intro hn
    have r9 : r=9 := by omega
    have b0 : b=0 := by omega
    have s9 : s=9 := by simpa only [r9,b0] using es
    have kk : 15≤k := by rw [s9] at ek; omega
    omega
  have rsum : (r+b)%10=r+b := by omega
  have rnext : (r+1)%10=r+1 := by omega
  have ss : s=2*r+1+b := by rw [rsum,rnext] at es; omega
  have zq : z/10=1 := by omega
  have zval : z=10+r := by omega
  have qs : s/10=0 ∨ s/10=1 := by omega
  have qc : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  have kp : (k+1)/10=0 ∨ (k+1)/10=1 := by omega
  rcases qs with qs | qs <;> rcases qc with qc | qc <;>
    rcases kp with kp | kp <;> omega

#print axioms five_late_cover

theorem five_early_inlet (y d h j : Nat)
    (hy : y=9 ∨ y=15 ∨ y=16 ∨ y=17 ∨ y=18)
    (hd : d≤1) (hh : h≤1)
    (ej : j=y%10+5+(y+d)/10) : (j+h)/10=1 := by
  rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

#print axioms five_early_inlet

theorem six_late_bounds (z a b c e r s k y : Nat)
    (zb : z≤18) (ab : a≤1) (bb : b≤1) (cb : c≤1) (eb : e≤1)
    (sb : s≤18)
    (qa : (z+a)/10=1) (qb : (r+b)/10=0)
    (er : r=z%10) (es : s=(r+1)%10+(r+b)%10)
    (ek : k=s%10+6+(s+c)/10) (qe : (k+e)/10=1)
    (ey : y=(k+1)%10+(k+e)%10) :
    9≤z ∧ z≠10 ∧ y≤14 := by
  have zl : 9≤z := by omega
  have cq : (s+c)/10≤1 := by omega
  have sr : s%10≤9 := by have h := Nat.mod_lt s (by decide : 0<10); omega
  have kb : k≤16 := by omega
  have kl : 9≤k := by omega
  have kp : (k+1)/10=1 := by omega
  have yb : y≤14 := by omega
  have zn : z≠10 := by
    intro z10
    have r0 : r=0 := by simpa only [z10] using er
    have bq : b%10=b := by omega
    have ss : s=1+b := by simpa only [r0,Nat.zero_add,bq] using es
    have sq : s/10=0 := by omega
    have sc : (s+c)/10=0 := by omega
    omega
  exact ⟨zl,zn,yb⟩

#print axioms six_late_bounds
end W20ScalarT240.Terminal76FifthThreeFiveSix
