import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-!
Two necessary fifth-coefficient bounds on original phase34 prefixes.
The same moving32 row supplies the actual33 fifth bound; the same
stationary33 row then supplies the phase34 conclusion. The nine wrap
is retained explicitly. Public imports are accepted physical foundations.
Private helper identities are recorded separately; no pending research
theorem is imported and no arbitrary suffix carry is introduced.
SOURCE ONLY: independent review, compilation and official replay pending.
-/
namespace W20ScalarT240.Terminal34SevenSixFifthBounds
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem six_prefix (Q : List Nat) (hQ : 6≤Q.length) :
    Q.take 6=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0,Q.getD 5 0] := by
  rw [take_succ_getD Q 5 (by omega),five_prefix Q (by omega)] <;> rfl

private theorem phase32_head_ten (p q k : Nat)
    (hp : p≤18) (hq : q≤18) (hk : k≤1)
    (e0 : (p+1)%10+(18+(p+(q+k)/10)/10)%10=10) :
    p=1 ∨ p=10 := by
  have hj : (q+k)/10≤1 := by omega
  have hm : (p+(q+k)/10)/10≤1 := by omega
  have bits : (p+(q+k)/10)/10=0 ∨ (p+(q+k)/10)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e0 <;> omega

private theorem phase32_six_coordinates (p q r s g c A Z V W : Nat)
    (he : partialEdgeB 32 [18,p,q,r,s,g] [10,A,Z,V,W] c=true) :
    (p+1)%10+(18+(p+(q+(r+(s+(g+c)/10)/10)/10)/10)/10)%10=10 ∧
    (q+(p+1)/10)%10+(p+(q+(r+(s+(g+c)/10)/10)/10)/10)%10=A ∧
    (r+(q+(p+1)/10)/10)%10+(q+(r+(s+(g+c)/10)/10)/10)%10=Z ∧
    (s+(r+(q+(p+1)/10)/10)/10)%10+(r+(s+(g+c)/10)/10)%10=V ∧
    (g+(s+(r+(q+(p+1)/10)/10)/10)/10)%10+(s+(g+c)/10)%10=W := by
  have out := moving_output 32 _ _ _ (by decide) he
  have e0 := congrArg (fun X : List Nat => X.getD 0 0) out
  have e1 := congrArg (fun X : List Nat => X.getD 1 0) out
  have e2 := congrArg (fun X : List Nat => X.getD 2 0) out
  have e3 := congrArg (fun X : List Nat => X.getD 3 0) out
  have e4 := congrArg (fun X : List Nat => X.getD 4 0) out
  change (p+1)%10+(18+(p+(q+(r+(s+(g+c)/10)/10)/10)/10)/10)%10=10 at e0
  change (q+(p+1)/10)%10+(p+(q+(r+(s+(g+c)/10)/10)/10)/10)%10=A at e1
  change (r+(q+(p+1)/10)/10)%10+(q+(r+(s+(g+c)/10)/10)/10)%10=Z at e2
  change (s+(r+(q+(p+1)/10)/10)/10)%10+(r+(s+(g+c)/10)/10)%10=V at e3
  change (g+(s+(r+(q+(p+1)/10)/10)/10)/10)%10+(s+(g+c)/10)%10=W at e4
  exact ⟨e0,e1,e2,e3,e4⟩

private theorem small_decimal_carry (x k : Nat)
    (hx : x≤18) (hk : k≤1) : (x+k)/10≤1 := by
  omega

private theorem sum_lower (x y t n : Nat)
    (he : x+y=t) (hy : n≤y) : n≤t := by
  omega

private theorem phase33_seven_inverse (a z c Z : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (hZ : Z=4 ∨ Z=13)
    (he : partialEdgeB 33 [10,a,z] [1,7,Z] c=true) :
    a=3 ∧ ((Z=4 ∧ z=2) ∨ (Z=13 ∧ z=6)) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 1+(10+(a+(z+c)/10)/10)%10=1 at e0
  change (a+1)%10+(a+(z+c)/10)%10=7 at e1
  change (z+(a+1)/10)%10+(z+c)%10=Z at e2
  have zk := small_decimal_carry z c hz hc
  have ak := small_decimal_carry a ((z+c)/10) ha zk
  have azero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have asum : a+(z+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt asum] at e1
  have athree : a=3 := by omega
  subst a
  have zzero : (z+c)/10=0 := by omega
  have zsmall : z<10 := by omega
  have zsum : z+c<10 := by omega
  change z%10+(z+c)%10=Z at e2
  rw [Nat.mod_eq_of_lt zsmall,Nat.mod_eq_of_lt zsum] at e2
  exact ⟨rfl,by rcases hZ with rfl | rfl <;> omega⟩

private theorem phase33_fourth_six_inverse (Z z x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (hm : (Z=4 ∧ z=2) ∨ (Z=13 ∧ z=6))
    (he : partialEdgeB 33 [10,3,z,x] [1,7,Z,6] c=true) :
    (Z=4 ∧ z=2 ∧ x=3 ∧ c=0) ∨ (Z=13 ∧ z=6 ∧ x=13 ∧ c=0) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change z%10+(z+(x+c)/10)%10=Z at e2
  change (x+z/10)%10+(x+c)%10=6 at e3
  have zsmall : z<10 := by omega
  have zzero : z/10=0 := by omega
  rw [Nat.mod_eq_of_lt zsmall] at e2
  simp only [zzero,Nat.add_zero] at e3
  have xk := small_decimal_carry x c hx hc
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have qzero : (x+c)/10=0 := by
      rcases bits with bit | bit
      · exact bit
      · simp [bit] at e2
    have xs : x<10 := by omega
    have xcs : x+c<10 := by omega
    rw [Nat.mod_eq_of_lt xs,Nat.mod_eq_of_lt xcs] at e3
    exact Or.inl ⟨rfl,rfl,by omega,by omega⟩
  · have qone : (x+c)/10=1 := by
      rcases bits with bit | bit
      · simp [bit] at e2
      · exact bit
    have xne : x≠9 := by
      intro h9
      have c1 : c=1 := by omega
      simp [h9,c1] at e3
    have xlarge : 10≤x := by omega
    have lo : x%10=x-10 := by omega
    have hi : (x+c)%10=x+c-10 := by omega
    rw [lo,hi] at e3
    exact Or.inr ⟨rfl,rfl,by omega,by omega⟩

private theorem phase32_second_three_domain (p q k : Nat)
    (hp : p=1 ∨ p=10) (hq : q≤18) (hk : k≤1)
    (e : (q+(p+1)/10)%10+(p+(q+k)/10)%10=3) :
    q=2 ∨ q=11 := by
  have hbit := small_decimal_carry q k hq hk
  have bits : (q+k)/10=0 ∨ (q+k)/10=1 := by omega
  rcases hp with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at e <;> omega

private theorem phase32_third_two_domain (q r k l : Nat)
    (hq : q=2 ∨ q=11) (hr : r≤18) (hk : k≤1) (hl : l≤1)
    (e : (r+(q+l)/10)%10+(q+(r+k)/10)%10=2) :
    r=0 ∨ (q=11 ∧ r=9 ∧ k=1) := by
  have hbit := small_decimal_carry r k hr hk
  have bits : (r+k)/10=0 ∨ (r+k)/10=1 := by omega
  rcases hq with rfl | rfl
  · have lo : (2+l)/10=0 := by omega
    rcases bits with bit | bit <;> simp [lo,bit] at e <;> omega
  · have lo : (11+l)/10=1 := by omega
    rcases bits with bit | bit <;> simp [lo,bit] at e <;> omega

private theorem phase32_third_six_domain (q r k l : Nat)
    (hq : q=2 ∨ q=11) (hr : r≤18) (hk : k≤1) (hl : l≤1)
    (e : (r+(q+l)/10)%10+(q+(r+k)/10)%10=6) :
    r=4 ∨ r=13 := by
  have hbit := small_decimal_carry r k hr hk
  have bits : (r+k)/10=0 ∨ (r+k)/10=1 := by omega
  rcases hq with rfl | rfl
  · have lo : (2+l)/10=0 := by omega
    rcases bits with bit | bit <;> simp [lo,bit] at e <;> omega
  · have lo : (11+l)/10=1 := by omega
    rcases bits with bit | bit <;> simp [lo,bit] at e <;> omega

private theorem phase32_two_three_fifth_domain (q r s k l : Nat)
    (hq : q≤18) (hs : s≤18) (hk : k≤1) (hl : l≤1)
    (hr : r=0 ∨ (q=11 ∧ r=9 ∧ (s+k)/10=1))
    (e : (s+(r+(q+l)/10)/10)%10+(r+(s+k)/10)%10=3) :
    s=3 ∨ s=12 := by
  have qk := small_decimal_carry q l hq hl
  have sk := small_decimal_carry s k hs hk
  have bits : (s+k)/10=0 ∨ (s+k)/10=1 := by omega
  rcases hr with rfl | ⟨rfl,rfl,deep⟩
  · have low : ((q+l)/10)/10=0 := by omega
    simp only [Nat.zero_add,low,Nat.add_zero] at e
    rcases bits with bit | bit <;> simp [bit] at e <;> omega
  · have low : (11+l)/10=1 := by omega
    simp [low,deep] at e
    omega

private theorem phase32_six_thirteen_fifth_domain (r s k l : Nat)
    (hr : r=4 ∨ r=13) (hs : s≤18) (hk : k≤1) (hl : l≤1)
    (e : (s+(r+l)/10)%10+(r+(s+k)/10)%10=13) :
    (s=9 ∧ k=0) ∨ s=18 := by
  have sk := small_decimal_carry s k hs hk
  have bits : (s+k)/10=0 ∨ (s+k)/10=1 := by omega
  rcases hr with rfl | rfl
  · have low : (4+l)/10=0 := by omega
    rcases bits with bit | bit <;> simp [low,bit] at e <;> omega
  · have low : (13+l)/10=1 := by omega
    rcases bits with bit | bit <;> simp [low,bit] at e <;> omega

private theorem phase32_three_fifth_bounds (p q r s g c Z V W : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hg : g≤18) (hc : c≤1)
    (hm : (Z=2 ∧ V=3) ∨ (Z=6 ∧ V=13))
    (he : partialEdgeB 32 [18,p,q,r,s,g] [10,3,Z,V,W] c=true) :
    (Z=2 ∧ 2≤W) ∨ (Z=6 ∧ 8≤W) := by
  rcases phase32_six_coordinates p q r s g c 3 Z V W he with
    ⟨e0,e1,e2,e3,e4⟩
  have gk := small_decimal_carry g c hg hc
  have sk := small_decimal_carry s ((g+c)/10) hs gk
  have rk := small_decimal_carry r ((s+(g+c)/10)/10) hr sk
  have pd := phase32_head_ten p q ((r+(s+(g+c)/10)/10)/10) hp hq rk e0
  have qd := phase32_second_three_domain p q ((r+(s+(g+c)/10)/10)/10) pd hq rk e1
  have plow := small_decimal_carry p 1 hp (by decide)
  have qlow := small_decimal_carry q ((p+1)/10) hq plow
  rcases hm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have rd := phase32_third_two_domain q r ((s+(g+c)/10)/10) ((p+1)/10)
      qd hr sk plow e2
    have sd := phase32_two_three_fifth_domain q r s ((g+c)/10) ((p+1)/10)
      hq hs gk plow rd e3
    have high : 2≤(s+(g+c)/10)%10 := by
      have bits : (g+c)/10=0 ∨ (g+c)/10=1 := by omega
      rcases sd with rfl | rfl <;> rcases bits with bit | bit <;> simp [bit]
    exact Or.inl ⟨rfl,sum_lower _ _ W 2 e4 high⟩
  · have rd := phase32_third_six_domain q r ((s+(g+c)/10)/10) ((p+1)/10)
      qd hr sk plow e2
    have sd := phase32_six_thirteen_fifth_domain r s ((g+c)/10) ((q+(p+1)/10)/10)
      rd hs gk qlow e3
    have high : 8≤(s+(g+c)/10)%10 := by
      rcases sd with ⟨rfl,zero⟩ | rfl
      · simp [zero]
      · have bits : (g+c)/10=0 ∨ (g+c)/10=1 := by omega
        rcases bits with bit | bit <;> simp [bit]
    exact Or.inr ⟨rfl,sum_lower _ _ W 8 e4 high⟩

private theorem phase33_three_fifth_lower (y c T : Nat)
    (hy : 2≤y) (hymax : y≤18) (hc : c≤1)
    (he : partialEdgeB 33 [10,3,2,3,y] [1,7,4,6,T] c=true) :
    4≤T := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 3+(3+(y+c)/10)%10=6 at e3
  change y%10+(y+c)%10=T at e4
  have yk := small_decimal_carry y c hymax hc
  have zero : (y+c)/10=0 := by
    have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e3
  have ys : y<10 := by omega
  have sumsmall : y+c<10 := by omega
  rw [Nat.mod_eq_of_lt ys,Nat.mod_eq_of_lt sumsmall] at e4
  omega

private theorem phase33_thirteen_fifth_domain (y c T : Nat)
    (hy : 8≤y) (hymax : y≤18) (hc : c≤1)
    (he : partialEdgeB 33 [10,3,6,13,y] [1,7,13,6,T] c=true) :
    T=9 ∨ 17≤T := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 3+(13+(y+c)/10)%10=6 at e3
  change (y+1)%10+(y+c)%10=T at e4
  have yk := small_decimal_carry y c hymax hc
  have zero : (y+c)/10=0 := by
    have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e3
  have sumsmall : y+c<10 := by omega
  by_cases h9 : y=9
  · have c0 : c=0 := by omega
    exact Or.inl (by simpa [h9,c0] using e4.symm)
  · have y8 : y=8 := by omega
    subst y
    have bits : c=0 ∨ c=1 := by omega
    rcases bits with rfl | rfl <;> simp at e4 <;> omega

private theorem caps_phase34_seven_six_fifth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (Z : Nat) (hZ : Z=4 ∨ Z=13)
    (h34 : (rows.getD (b+34) []).take 4=[1,7,Z,6]) :
    (Z=4 ∧ 4≤(rows.getD (b+34) []).getD 4 0) ∨
    (Z=13 ∧ ((rows.getD (b+34) []).getD 4 0=9 ∨
      17≤(rows.getD (b+34) []).getD 4 0)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 34).take 4=[1,7,Z,6] at h34
  change (Z=4 ∧ 4≤a 34 4) ∨ (Z=13 ∧ (a 34 4=9 ∨ 17≤a 34 4))
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤34) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have raw32 := caps_head_bulk_except45 width rows hc (b+32) (by omega) (by omega)
  have raw33 := caps_head_bulk_except45 width rows hc (b+33) (by omega) (by omega)
  have ports :
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 ∧
      (leftRow (b+33)).getD (cut (b+33)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head32 : a 32 0=18 := raw32.trans ports.1
  have head33 : a 33 0=10 := raw33.trans ports.2
  have p33three : (Q 33).take 3=[10,a 33 1,a 33 2] := by
    have hh := three_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 3=[a 33 0,a 33 1,a 33 2] at hh
    simpa only [head33] using hh
  have p34three : (Q 34).take 3=[1,7,Z] := by
    have ht := congrArg (fun P : List Nat => P.take 3) h34
    simpa [List.take_take] using ht
  have e33three := caps_window_partial_edge width rows hc b hb
    33 (by decide) 3 (by decide) hw3
  change partialEdgeB 33 ((Q 33).take 3) ((Q 34).take 3) (c 33 3)=true at e33three
  rw [p33three,p34three] at e33three
  have g33three := partial_bounds 33 _ _ _ e33three
  have initial := phase33_seven_inverse (a 33 1) (a 33 2) (c 33 3) Z
    (g33three.1 _ (by simp)) (g33three.1 _ (by simp)) g33three.2 hZ e33three
  have second33 : a 33 1=3 := initial.1
  have p33four : (Q 33).take 4=[10,3,a 33 2,a 33 3] := by
    have hh := four_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 4=[a 33 0,a 33 1,a 33 2,a 33 3] at hh
    simpa only [head33,second33] using hh
  have e33four := caps_window_partial_edge width rows hc b hb
    33 (by decide) 4 (by decide) hw4
  change partialEdgeB 33 ((Q 33).take 4) ((Q 34).take 4) (c 33 4)=true at e33four
  rw [p33four,h34] at e33four
  have g33four := partial_bounds 33 _ _ _ e33four
  have modes := phase33_fourth_six_inverse Z (a 33 2) (a 33 3) (c 33 4)
    (g33four.1 _ (by simp)) g33four.2 initial.2 e33four
  have shape : (a 33 2=2 ∧ a 33 3=3) ∨ (a 33 2=6 ∧ a 33 3=13) := by
    rcases modes with ⟨_,hz,hx,_⟩ | ⟨_,hz,hx,_⟩
    · exact Or.inl ⟨hz,hx⟩
    · exact Or.inr ⟨hz,hx⟩
  have p32six : (Q 32).take 6=[18,a 32 1,a 32 2,a 32 3,a 32 4,a 32 5] := by
    have hh := six_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 6=[a 32 0,a 32 1,a 32 2,a 32 3,a 32 4,a 32 5] at hh
    simpa only [head32] using hh
  have p33five : (Q 33).take 5=[10,3,a 33 2,a 33 3,a 33 4] := by
    have hh := five_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 5=[a 33 0,a 33 1,a 33 2,a 33 3,a 33 4] at hh
    simpa only [head33,second33] using hh
  have e32six := caps_window_partial_edge width rows hc b hb
    32 (by decide) 6 (by decide) hw6
  change partialEdgeB 32 ((Q 32).take 6) ((Q 33).take 5) (c 32 6)=true at e32six
  rw [p32six,p33five] at e32six
  have g32six := partial_bounds 32 _ _ _ e32six
  have lower := phase32_three_fifth_bounds
    (a 32 1) (a 32 2) (a 32 3) (a 32 4) (a 32 5) (c 32 6)
    (a 33 2) (a 33 3) (a 33 4)
    (g32six.1 _ (by simp)) (g32six.1 _ (by simp)) (g32six.1 _ (by simp))
    (g32six.1 _ (by simp)) (g32six.1 _ (by simp)) g32six.2 shape e32six
  have p34five : (Q 34).take 5=[1,7,Z,6,a 34 4] := by
    rw [take_succ_getD (Q 34) 4 (by have := hlen 34 (by decide); omega),h34] <;> rfl
  have e33five := caps_window_partial_edge width rows hc b hb
    33 (by decide) 5 (by decide) hw5
  change partialEdgeB 33 ((Q 33).take 5) ((Q 34).take 5) (c 33 5)=true at e33five
  rw [p33five,p34five] at e33five
  have g33five := partial_bounds 33 _ _ _ e33five
  have ymax : a 33 4≤18 := g33five.1 _ (by simp)
  rcases modes with ⟨mode,hz,hx,hcarry⟩ | ⟨mode,hz,hx,hcarry⟩
  · have ylower : 2≤a 33 4 := by omega
    rw [mode,hz,hx] at e33five
    exact Or.inl ⟨mode,phase33_three_fifth_lower
      (a 33 4) (c 33 5) (a 34 4) ylower ymax g33five.2 e33five⟩
  · have ylower : 8≤a 33 4 := by omega
    rw [mode,hz,hx] at e33five
    exact Or.inr ⟨mode,phase33_thirteen_fifth_domain
      (a 33 4) (c 33 5) (a 34 4) ylower ymax g33five.2 e33five⟩

/-- Actual phase34 prefix[1,7,4,6] forces its fifth coefficient at least4. -/
theorem caps_phase34_seven_four_six_fifth_ge_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h34 : (rows.getD (b+34) []).take 4=[1,7,4,6]) :
    4≤(rows.getD (b+34) []).getD 4 0 := by
  have result := caps_phase34_seven_six_fifth_bounds width rows hc b hb 4 (Or.inl rfl) h34
  rcases result with h | h
  · exact h.2
  · omega

/-- Actual phase34 prefix[1,7,13,6] retains the fifth9 wrap or a value at least17. -/
theorem caps_phase34_seven_thirteen_six_fifth_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h34 : (rows.getD (b+34) []).take 4=[1,7,13,6]) :
    (rows.getD (b+34) []).getD 4 0=9 ∨
      17≤(rows.getD (b+34) []).getD 4 0 := by
  have result := caps_phase34_seven_six_fifth_bounds width rows hc b hb 13 (Or.inr rfl) h34
  rcases result with h | h
  · omega
  · exact h.2

#print axioms caps_phase34_seven_four_six_fifth_ge_four
#print axioms caps_phase34_seven_thirteen_six_fifth_domain
end W20ScalarT240.Terminal34SevenSixFifthBounds
