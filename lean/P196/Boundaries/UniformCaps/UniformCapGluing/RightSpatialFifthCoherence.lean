import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorCoherence

/-! The three-edge fifth-coordinate obstruction at arbitrary spatial positions.
The earlier prefixes and all later suffixes are the actual accepted words. -/
namespace N76RightSpatialFifthCoherence
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76RightInteriorCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem coeff_append (A B : List Nat) (k : Nat) (hk : k<A.length) :
    coeff (A++B) k=coeff A k := by
  induction A generalizing k with
  | nil => simp at hk
  | cons a A ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have h : k<A.length := by simpa using hk
      simpa only [coeff,List.cons_append,List.drop_succ_cons] using ih k h

private theorem target_coeff (Z R : List Nat) (m v n : Nat) (hn : n<Z.length) :
    coeff (List.replicate m v++Z++R) (m+n)=coeff Z n := by
  rw [List.append_assoc]
  have he : coeff (List.replicate m v++(Z++R)) (m+n)=coeff (Z++R) n := by
    have hdrop := List.drop_append (l₁ := List.replicate m v) (l₂ := Z++R) n
    simpa only [coeff,List.length_replicate] using
      congrArg (fun W : List Nat => W.headD 0) hdrop
  exact he.trans (coeff_append Z R n hn)

/-- Two adjacent physical coefficients for a frame with no high-side shift. -/
theorem accepted_aligned_pair (f : CapFrame) (P T Z : List Nat)
    (a q c d v m n : Nat)
    (hH : f.highLeft0.length=0) (hM : f.targetLeft.length=m)
    (hP : P.length=m+n) (hZ : n+1<Z.length)
    (hcap : Accept (rightFrame f c d v) (P++a::q::T) Z) :
    (a+exitCarry P c)%10+(a+exitCarry (q::T).reverse f.highIn)%10=coeff Z n ∧
    (q+(a+exitCarry P c)/10)%10+(q+exitCarry T.reverse f.highIn)%10=
      coeff Z (n+1) := by
  have hraw : frameWindow (rightFrame f c d v) (P++a::q::T)=
      window (P++a::q::T) c f.highIn
        (loPad (rightFrame f c d v) (P++a::q::T)) []
        (endPad (rightFrame f c d v) (P++a::q::T)) := by
    simp [frameWindow,rightFrame,loPad,endPad,hH]
  have pair := aligned_coefficients P T
    (loPad (rightFrame f c d v) (P++a::q::T))
    (endPad (rightFrame f c d v) (P++a::q::T)) a q c f.highIn
  have e0 := congrArg (fun W => coeff W P.length) hcap.2.2.1
  have e1 := congrArg (fun W => coeff W (P.length+1)) hcap.2.2.1
  dsimp only at e0 e1
  rw [hraw,pair.1] at e0
  rw [hraw,pair.2] at e1
  simp only [rightFrame,hM,hP,Nat.add_assoc] at e0 e1
  rw [target_coeff Z f.targetRight m v n (by omega)] at e0
  rw [target_coeff Z f.targetRight m v (n+1) hZ] at e1
  exact ⟨e0,e1⟩

/-- One physical coefficient with a single high-side shift. -/
theorem accepted_shifted_coefficient (f : CapFrame) (P T Z : List Nat)
    (a q c d v m n : Nat)
    (hH : f.highLeft0.length=1) (hM : f.targetLeft.length=m)
    (hP : P.length+1=m+n) (hZ : n<Z.length)
    (hcap : Accept (rightFrame f c d v) (P++a::q::T) Z) :
    (q+(a+exitCarry P c)/10)%10+(a+exitCarry (q::T).reverse f.highIn)%10=
      coeff Z n := by
  have hraw : frameWindow (rightFrame f c d v) (P++a::q::T)=
      window (P++a::q::T) c f.highIn
        (loPad (rightFrame f c d v) (P++a::q::T)) [d]
        (endPad (rightFrame f c d v) (P++a::q::T)) := by
    simp [frameWindow,rightFrame,loPad,endPad,hH]
  have he := congrArg (fun W => coeff W (P.length+1)) hcap.2.2.1
  dsimp only at he
  rw [hraw,shifted_coefficient] at he
  simp only [rightFrame,hM,hP] at he
  rw [target_coeff Z f.targetRight m v n hZ] at he
  exact he

private theorem reverse_exit (a : Nat) (T : List Nat) (h : Nat) :
    exitCarry (a::T).reverse h=(a+exitCarry T.reverse h)/10 := by
  rw [List.reverse_cons,exit_append]
  rfl

private theorem suffix_bounds (P T : List Nat) (b c d q l h : Nat)
    (hb : bounded (P++b::c::d::q::T)) (hl : l≤1) (hh : h≤1) :
    b≤18 ∧ q≤18 ∧ exitCarry P l≤1 ∧ exitCarry T.reverse h≤1 := by
  have hp : bounded P := fun x hx => hb x (List.mem_append_left _ hx)
  have ht : bounded T.reverse := by
    intro x hx
    exact hb x (List.mem_append_right P
      (List.mem_cons_of_mem b (List.mem_cons_of_mem c
        (List.mem_cons_of_mem d (List.mem_cons_of_mem q (List.mem_reverse.mp hx))))))
  exact ⟨hb b (by simp),hb q (by simp),exit_bound P l hl hp,
    exit_bound T.reverse h hh ht⟩

/-- The first stationary edge makes the next shared coordinate nonzero. -/
theorem first_spatial_nonzero (f : CapFrame) (P T Z : List Nat)
    (b q c d v : Nat) (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=0) (hM : f.targetLeft.length=0)
    (hb : 10≤b) (hZ : P.length+3<Z.length)
    (hd : coeff Z (P.length+2)=9)
    (hcap : Accept (rightFrame f c d v) (P++b::9::9::q::T) Z) :
    coeff Z (P.length+3)≠0 := by
  obtain ⟨hb18,hq,hl,hbeta⟩ := suffix_bounds P T b 9 9 q c f.highIn hcap.1 hc hh
  have hcarry : (b+exitCarry P c)/10=1 := by omega
  have hexit : exitCarry (P++[b,9]) c=1 := by
    simp [exit_append,exitCarry,hcarry]
  have pair := accepted_aligned_pair f (P++[b,9]) T Z 9 q c d v 0 (P.length+2)
    hH hM (by simp) (by omega) (by simpa only [List.append_assoc,List.cons_append,
      List.nil_append] using hcap)
  have h9 : (9+(q+exitCarry T.reverse f.highIn)/10)%10=9 := by
    simpa [hexit,reverse_exit,exit_append,exitCarry,hd] using pair.1
  have hnext : (q+1)%10+(q+exitCarry T.reverse f.highIn)%10=
      coeff Z (P.length+3) := by
    simpa [hexit,Nat.add_assoc] using pair.2
  omega

/-- The high stationary edge cannot send a nonzero shared coordinate to ten. -/
theorem second_spatial_avoids_ten (f : CapFrame) (P T Z : List Nat)
    (b q c d v : Nat) (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=1) (hM : f.targetLeft.length=0)
    (hb : 10≤b) (hqn : q≠0) (hZ : P.length+3<Z.length)
    (hd : coeff Z (P.length+2)=9)
    (hcap : Accept (rightFrame f c d v) (P++b::9::9::q::T) Z) :
    coeff Z (P.length+3)≠10 := by
  obtain ⟨hb18,hq,hl,hbeta⟩ := suffix_bounds P T b 9 9 q c f.highIn hcap.1 hc hh
  have hcarry : (b+exitCarry P c)/10=1 := by omega
  have he1 : exitCarry (P++[b]) c=1 := by simp [exit_append,exitCarry,hcarry]
  have he2 : exitCarry (P++[b,9]) c=1 := by simp [exit_append,exitCarry,hcarry]
  have e0 := accepted_shifted_coefficient f (P++[b]) (q::T) Z 9 9 c d v 0
    (P.length+2) hH hM (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by omega)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)
  have e1 := accepted_shifted_coefficient f (P++[b,9]) T Z 9 q c d v 0
    (P.length+3) hH hM (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) hZ
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)
  have h9 : (9+(9+(q+exitCarry T.reverse f.highIn)/10)/10)%10=9 := by
    simpa [he1,reverse_exit,exit_append,exitCarry,hd] using e0
  have hnext : (q+1)%10+(9+(q+exitCarry T.reverse f.highIn)/10)%10=
      coeff Z (P.length+3) := by simpa [he2,reverse_exit,exit_append,exitCarry] using e1
  have hcarryq : (q+exitCarry T.reverse f.highIn)/10≤1 := by omega
  have hreverse : (9+(q+exitCarry T.reverse f.highIn)/10)/10≤1 := by omega
  have hreverse_zero : (9+(q+exitCarry T.reverse f.highIn)/10)/10=0 := by omega
  have hcarry_zero : (q+exitCarry T.reverse f.highIn)/10=0 := by omega
  have hnext' : (q+1)%10+9=coeff Z (P.length+3) := by
    simpa [hcarry_zero] using hnext
  omega

/-- An odd doubled target followed two positions later by zero forces the
preceding shared coordinate to ten. The accepted target equation itself
supplies the bound on the arbitrary source coefficient x. -/
theorem third_spatial_odd_forces_ten (f : CapFrame) (P T Z : List Nat)
    (b x q c d v : Nat) (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=0) (hM : f.targetLeft.length=1)
    (hb : b≤8) (hZ : P.length+2<Z.length)
    (hthree : coeff Z P.length=2*x+1) (hzero : coeff Z (P.length+2)=0)
    (hcap : Accept (rightFrame f c d v) (P++b::x::9::q::T) Z) : q=10 := by
  obtain ⟨hb18,hq,hl,hbeta⟩ := suffix_bounds P T b x 9 q c f.highIn hcap.1 hc hh
  have hcarry : (b+exitCarry P c)/10=0 := by omega
  have he1 : exitCarry (P++[b]) c=0 := by simp [exit_append,exitCarry,hcarry]
  have pair0 := accepted_aligned_pair f (P++[b]) (q::T) Z x 9 c d v 1 P.length
    hH hM (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    (by omega)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)
  have ht0 : x%10+(x+(9+(q+exitCarry T.reverse f.highIn)/10)/10)%10=2*x+1 := by
    simpa [he1,reverse_exit,exit_append,exitCarry,hthree] using pair0.1
  have hx : x≤8 := by omega
  have hxdiv : x/10=0 := Nat.div_eq_of_lt (by omega)
  have hxmod : x%10=x := Nat.mod_eq_of_lt (by omega)
  have he2 : exitCarry (P++[b,x]) c=0 := by
    simp [exit_append,exitCarry,hcarry,hxdiv]
  have pair1 := accepted_aligned_pair f (P++[b,x]) T Z 9 q c d v 1 (P.length+1)
    hH hM (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)
    (by omega)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hcap)
  have hz : q%10+(q+exitCarry T.reverse f.highIn)%10=0 := by
    simpa [he2,Nat.add_assoc,hzero] using pair1.2
  have hqcarry : (q+exitCarry T.reverse f.highIn)/10≤1 := by omega
  have hgamma : (9+(q+exitCarry T.reverse f.highIn)/10)/10≤1 := by omega
  have hnowrap : x+(9+(q+exitCarry T.reverse f.highIn)/10)/10<10 := by omega
  rw [hxmod,Nat.mod_eq_of_lt hnowrap] at ht0
  omega

/-- The moving edge forces the preceding shared coordinate to ten. -/
theorem third_spatial_forces_ten (f : CapFrame) (P T Z : List Nat)
    (b q c d v : Nat) (hc : c≤1) (hh : f.highIn≤1)
    (hH : f.highLeft0.length=0) (hM : f.targetLeft.length=1)
    (hb : b≤8) (hZ : P.length+2<Z.length)
    (hthree : coeff Z P.length=3) (hzero : coeff Z (P.length+2)=0)
    (hcap : Accept (rightFrame f c d v) (P++b::1::9::q::T) Z) : q=10 := by
  exact third_spatial_odd_forces_ten f P T Z b 1 q c d v hc hh hH hM hb hZ
    hthree hzero hcap

/-- No complete accepted three-edge trace can contain this pattern at any
common spatial index. Prefixes and tails may vary independently by phase. -/
theorem physical_spatial_odd_edge_obstruction
    (f0 f1 f2 : CapFrame) (P0 P1 P2 P3 T0 T1 T2 T3 : List Nat)
    (n b0 b1 b2 x q0 q1 q2 q3 z3 c0 c1 c2 d0 d1 d2 v0 v1 v2 : Nat)
    (hp0 : P0.length=n) (hp1 : P1.length=n)
    (hp2 : P2.length=n) (hp3 : P3.length=n)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hh0 : f0.highIn≤1) (hh1 : f1.highIn≤1) (hh2 : f2.highIn≤1)
    (hH0 : f0.highLeft0.length=0) (hM0 : f0.targetLeft.length=0)
    (hH1 : f1.highLeft0.length=1) (hM1 : f1.targetLeft.length=0)
    (hH2 : f2.highLeft0.length=0) (hM2 : f2.targetLeft.length=1)
    (hb0 : 10≤b0) (hb1 : 10≤b1) (hb2 : b2≤8)
    (edge0 : Accept (rightFrame f0 c0 d0 v0)
      (P0++b0::9::9::q0::T0) (P1++b1::9::9::q1::T1))
    (edge1 : Accept (rightFrame f1 c1 d1 v1)
      (P1++b1::9::9::q1::T1) (P2++b2::x::9::q2::T2))
    (edge2 : Accept (rightFrame f2 c2 d2 v2)
      (P2++b2::x::9::q2::T2) (P3++(2*x+1)::z3::0::q3::T3)) : False := by
  have hn := first_spatial_nonzero f0 P0 T0 (P1++b1::9::9::q1::T1)
    b0 q0 c0 d0 v0 hc0 hh0 hH0 hM0 hb0 (by simp [hp0,hp1])
    (by rw [hp0,←hp1]; simp [coeff,List.drop_append]) edge0
  have hqn : q1≠0 := by
    simpa only [hp0,←hp1,coeff,List.drop_append,List.drop_succ_cons,
      List.drop_zero,List.headD_cons] using hn
  have hnt := second_spatial_avoids_ten f1 P1 T1 (P2++b2::x::9::q2::T2)
    b1 q1 c1 d1 v1 hc1 hh1 hH1 hM1 hb1 hqn (by simp [hp1,hp2])
    (by rw [hp1,←hp2]; simp [coeff,List.drop_append]) edge1
  have hqnt : q2≠10 := by
    simpa only [hp1,←hp2,coeff,List.drop_append,List.drop_succ_cons,
      List.drop_zero,List.headD_cons] using hnt
  have heq := third_spatial_odd_forces_ten f2 P2 T2 (P3++(2*x+1)::z3::0::q3::T3)
    b2 x q2 c2 d2 v2 hc2 hh2 hH2 hM2 hb2 (by simp [hp2,hp3])
    (by rw [hp2,←hp3]; simp [coeff,List.drop_append])
    (by rw [hp2,←hp3]; simp [coeff,List.drop_append]) edge2
  exact hqnt heq

/-- No complete accepted three-edge trace can contain this pattern at any
common spatial index. Prefixes and tails may vary independently by phase. -/
theorem physical_spatial_three_edge_obstruction
    (f0 f1 f2 : CapFrame) (P0 P1 P2 P3 T0 T1 T2 T3 : List Nat)
    (n b0 b1 b2 q0 q1 q2 q3 z3 c0 c1 c2 d0 d1 d2 v0 v1 v2 : Nat)
    (hp0 : P0.length=n) (hp1 : P1.length=n)
    (hp2 : P2.length=n) (hp3 : P3.length=n)
    (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hh0 : f0.highIn≤1) (hh1 : f1.highIn≤1) (hh2 : f2.highIn≤1)
    (hH0 : f0.highLeft0.length=0) (hM0 : f0.targetLeft.length=0)
    (hH1 : f1.highLeft0.length=1) (hM1 : f1.targetLeft.length=0)
    (hH2 : f2.highLeft0.length=0) (hM2 : f2.targetLeft.length=1)
    (hb0 : 10≤b0) (hb1 : 10≤b1) (hb2 : b2≤8)
    (edge0 : Accept (rightFrame f0 c0 d0 v0)
      (P0++b0::9::9::q0::T0) (P1++b1::9::9::q1::T1))
    (edge1 : Accept (rightFrame f1 c1 d1 v1)
      (P1++b1::9::9::q1::T1) (P2++b2::1::9::q2::T2))
    (edge2 : Accept (rightFrame f2 c2 d2 v2)
      (P2++b2::1::9::q2::T2) (P3++3::z3::0::q3::T3)) : False := by
  exact physical_spatial_odd_edge_obstruction f0 f1 f2 P0 P1 P2 P3 T0 T1 T2 T3
    n b0 b1 b2 1 q0 q1 q2 q3 z3 c0 c1 c2 d0 d1 d2 v0 v1 v2
    hp0 hp1 hp2 hp3 hc0 hc1 hc2 hh0 hh1 hh2 hH0 hM0 hH1 hM1 hH2 hM2
    hb0 hb1 hb2 edge0 edge1 edge2

#print axioms accepted_aligned_pair
#print axioms accepted_shifted_coefficient
#print axioms first_spatial_nonzero
#print axioms second_spatial_avoids_ten
#print axioms third_spatial_odd_forces_ten
#print axioms third_spatial_forces_ten
#print axioms physical_spatial_odd_edge_obstruction
#print axioms physical_spatial_three_edge_obstruction
end N76RightSpatialFifthCoherence
