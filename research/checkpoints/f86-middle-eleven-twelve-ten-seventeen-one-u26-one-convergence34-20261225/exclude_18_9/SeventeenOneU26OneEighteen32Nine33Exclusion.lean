import SeventeenOneU26OneComplementaryThreeRows32
import ComplementaryFutureNineEighteenNine

namespace P196.Research.SeventeenOneU26OneEighteen32Nine33Exclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.SeventeenOneU26OneComplementaryRows31
open P196.Research.SeventeenOneU26OneComplementaryThreeRows32
open P196.Research.ComplementaryFutureNineEighteenNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

private theorem selected_eighteen (p u t r a b c : Nat)
    (h : (p,u,t,r,18,a,b,c) ∈ ThreeRows32) :
    p=9 ∧ u=6 ∧ t=14 ∧ r=8 ∧ a=1 ∧ b=0 ∧ c=1 := by
  simpa [ThreeRows32,Prod.mk.injEq] using h

private theorem eighteen_high (a : Nat) (ha : a≤1) : (18+a)/10=1 := by omega
private theorem nine_high_one (a : Nat) (ha : a≤1) (h : 1=(9+a)/10) : a=1 := by omega
private theorem nine_high_zero (a : Nat) (ha : a≤1) (h : 0=(9+a)/10) : a=0 := by omega

private theorem finite_dual : ∀ (u : Fin 19) (a b c : Fin 2),
    let t := u.val%10+(u.val+a.val)%10
    let r := (t+1)%10+(t+b.val)%10
    (u.val+a.val)/10=1 → (t+b.val)/10=0 → (r+c.val)/10=1 →
    r%10+(r+c.val)%10≠18 := by decide

private theorem dual_no_eighteen (u t r q a b c : Nat)
    (hu : u≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (uh : (u+a)/10=1) (th : (t+b)/10=0) (rh : (r+c)/10=1)
    (et : t=u%10+(u+a)%10) (er : r=(t+1)%10+(t+b)%10)
    (eq : q=r%10+(r+c)%10) : q≠18 := by
  subst t r q
  exact finite_dual ⟨u,Nat.lt_succ_of_le hu⟩ ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨b,Nat.lt_succ_of_le hb⟩ ⟨c,Nat.lt_succ_of_le hc⟩ uh th rh

theorem same_u26_one_eighteen32_excludes_nine33
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 1) (hU27nine : U 27 = 9) :
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → Q U L 32=18 → U 33≠9 := by
  intro u28 u29 u31 p31 q32 u33
  obtain ⟨_v34,l36,_al33,rows,_data,_nextLower,_future32⟩ :=
    same_u26_one_complementary_three_rows32 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31
  have h31L : 31<L := Nat.lt_of_lt_of_le (by decide : 31<36) l36
  have h32L : 32<L := Nat.lt_of_lt_of_le (by decide : 32<36) l36
  have h33L : 33<L := Nat.lt_of_lt_of_le (by decide : 33<36) l36
  have h34L : 34<L := Nat.lt_of_lt_of_le (by decide : 34<36) l36
  rw [q32] at rows
  obtain ⟨_p32,u32,t32,r32,uh33,th33,rh33⟩ := selected_eighteen _ _ _ _ _ _ _ rows
  obtain ⟨_,_,_,_,_,_,_,_,_,ul31,tl31,rl31,_,_,_,_,_,_,nine31⟩ :=
    same_u26_one_complementary_rows31 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29
  obtain ⟨t31,r31,q31,_,_,_,_,_,_,ql31,qh31,b31,bl31,_⟩ := nine31 u31
  have ul32 : carry U 32=1 := by rw [row_low U 31,u31,ul31]
  have tl32 : carry (T U L) 32=0 := by rw [row_low (T U L) 31,t31,tl31]
  have rl32 : carry (R U L) 32=1 := by rw [row_low (R U L) 31,r31,rl31]
  have ul33 : carry U 33=0 := by rw [row_low U 32,u32,ul32]
  have tl33 : carry (T U L) 33=1 := by rw [row_low (T U L) 32,t32,tl32]
  have rl33 : carry (R U L) 33=0 := by rw [row_low (R U L) 32,r32,rl32]
  have ub34 := row_bit U L (L-34) hU (Nat.sub_le L 34)
  have tb34 := row_bit (T U L) L (L-34) hT (Nat.sub_le L 34)
  have rb34 := row_bit (R U L) L (L-34) hR (Nat.sub_le L 34)
  have uh34 : carry U (L-34)=1 := by
    have he : 1=(9+carry U (L-34))/10 := by
      simpa only [uh33,u33] using row_high U L 33 hU h33L
    exact nine_high_one _ ub34 he
  have t33 : T U L 33=9 := by
    simpa only [T,u33,ul33,uh34] using row_ng U L 33 hU h33L hcU
  have th34 : carry (T U L) (L-34)=0 := by
    have he : 0=(9+carry (T U L) (L-34))/10 := by
      simpa only [th33,t33] using row_high (T U L) L 33 hT h33L
    exact nine_high_zero _ tb34 he
  have r33 : R U L 33=9 := by
    simpa only [R,t33,tl33,th34] using row_ng (T U L) L 33 hT h33L hcT
  have rh34 : carry (R U L) (L-34)=1 := by
    have he : 1=(9+carry (R U L) (L-34))/10 := by
      simpa only [rh33,r33] using row_high (R U L) L 33 hR h33L
    exact nine_high_one _ rb34 he
  have q33 : Q U L 33=9 := by
    simpa only [Q,r33,rl33,rh34] using row_ng (R U L) L 33 hR h33L hcR
  have ul34 : carry U 34=0 := by rw [row_low U 33,u33,ul33]
  have tl34 : carry (T U L) 34=1 := by rw [row_low (T U L) 33,t33,tl33]
  have rl34 : carry (R U L) 34=0 := by rw [row_low (R U L) 33,r33,rl33]
  have qbit := row_bit (Q U L) L (L-33) hQ (Nat.sub_le L 33)
  have qhe := row_high (Q U L) L 32 hQ h32L
  rw [q32] at qhe
  have qh32one : carry (Q U L) (L-32)=1 := qhe.trans (eighteen_high _ qbit)
  have qhe31 := row_high (Q U L) L 31 hQ h31L
  rw [q31,qh32one] at qhe31
  have qh31one : carry (Q U L) (L-31)=1 := qhe31
  have bone : carry (Q U L) (L-29)=1 := qh31.symm.trans qh31one
  have bz : nextColumns (Q U L) L 31=0 := by
    simpa only [bone,Nat.reduceAdd,Nat.reduceMod] using b31
  have forced := future_nine_eighteen_nine_forces_eighteen (Q U L) L 31
    hQ hB h34L hcQ hcB hcC hsmall q31 q32 q33 ql31 bz bl31
  have uh : (U 34+carry U (L-35))/10=1 := by
    simpa only [uh34] using (row_high U L 34 hU h34L).symm
  have th : (T U L 34+carry (T U L) (L-35))/10=0 := by
    simpa only [th34] using (row_high (T U L) L 34 hT h34L).symm
  have rh : (R U L 34+carry (R U L) (L-35))/10=1 := by
    simpa only [rh34] using (row_high (R U L) L 34 hR h34L).symm
  have et : T U L 34=U 34%10+(U 34+carry U (L-35))%10 := by
    simpa only [T,ul34,Nat.add_zero] using row_ng U L 34 hU h34L hcU
  have er : R U L 34=(T U L 34+1)%10+(T U L 34+carry (T U L) (L-35))%10 := by
    simpa only [R,tl34] using row_ng (T U L) L 34 hT h34L hcT
  have eq : Q U L 34=R U L 34%10+(R U L 34+carry (R U L) (L-35))%10 := by
    simpa only [Q,rl34,Nat.add_zero] using row_ng (R U L) L 34 hR h34L hcR
  exact dual_no_eighteen _ _ _ _ _ _ _ (hU.2.2.1 34 h34L)
    (row_bit U L (L-35) hU (Nat.sub_le L 35))
    (row_bit (T U L) L (L-35) hT (Nat.sub_le L 35))
    (row_bit (R U L) L (L-35) hR (Nat.sub_le L 35)) uh th rh et er eq forced

#print axioms same_u26_one_eighteen32_excludes_nine33
end P196.Research.SeventeenOneU26OneEighteen32Nine33Exclusion
