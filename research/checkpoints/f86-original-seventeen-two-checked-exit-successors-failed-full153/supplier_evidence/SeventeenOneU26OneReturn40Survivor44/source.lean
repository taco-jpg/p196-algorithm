import SeventeenOneU26OneReturn40Fifteen42
import EighteenNextHighExclusion
namespace P196.Research.SeventeenOneU26OneReturn40Survivor44
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24 P196.Research.NineMatchedAncestorPorts
open P196.Research.ComplementaryNineSevenPorts
open P196.Research.SeventeenOneU26OneReturn40Fifteen42 P196.Research.EighteenNextHighExclusion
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


private theorem normal_large_transfer (base p a low alpha beta delta : Nat)
    (hbase : base≤3) (hp : 4≤p ∧ p≤9)
    (tr : CarryTransfer base a low alpha beta delta p) :
    a+base=p+9*beta ∧ low=beta := by
  rcases tr with normal | lower | upper
  · exact normal
  · have e := lower.2.2.2.2.2
    omega
  · have e := upper.2.2.2.2.2
    omega
private theorem transfer_bounds (base p a low alpha beta delta : Nat)
    (ha : a≤18) (hb : beta≤1) (hd : delta≤1)
    (he : beta=(a+delta)/10) (tr : CarryTransfer base a low alpha beta delta p) :
    base≤p+1 ∧ p≤base+10 := by
  rcases tr with normal | lower | upper
  · have balance := normal.1
    by_cases b0 : beta=0
    · have a9 : a≤9 := by omega
      omega
    · have b1 : beta=1 := by omega
      have a9 : 9≤a := by omega
      omega
  · have e := lower.2.2.2.2.2
    omega
  · have e := upper.2.2.2.2.2
    omega

private theorem large_port_forces_nine (p u t a b : Nat)
    (hp : 5≤p ∧ p≤9) (ha : a≤1) (hb : b≤1)
    (he : u=(p+1)%10+9) (eu : (u+a)/10=1) (et : (t+b)/10=0)
    (ht : t=u%10+(u+a)%10) : p=9 ∧ u=9 ∧ t=9 ∧ a=1 ∧ b=0 := by
  by_cases p9 : p=9
  · rw [p9] at he
    have u9 : u=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using he
    have a1 : a=1 := by omega
    rw [u9,a1] at ht
    have t9 : t=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using ht
    exact ⟨p9,u9,t9,a1,by omega⟩
  · rw [Nat.mod_eq_of_lt (show p+1<10 by omega)] at he
    have ud : u/10=1 := by omega
    have m1 := Nat.mod_add_div u 10
    have m2 := Nat.mod_add_div (u+a) 10
    omega

private theorem next_upper_eleven (u t r q a b c : Nat) (hu : u≤18)
    (eu : (u+a)/10=1) (et : (t+b)/10=0) (er : (r+c)/10=0)
    (ht : t=(u+1)%10+(u+a)%10) (hr : r=(t+1)%10+(t+b)%10)
    (hq : q=r%10+(r+c)%10) (qn : q≠18) : u≤11 := by
  by_cases small : u≤11
  · exact small
  have ud : (u+1)/10=1 := by omega
  have m1 := Nat.mod_add_div (u+1) 10
  have m2 := Nat.mod_add_div (u+a) 10
  have balance : t+19=2*u+a := by omega
  have ts : t<10 := by omega
  have tbs : t+b<10 := by omega
  by_cases t9 : t=9
  · have b0 : b=0 := by omega
    rw [t9,b0] at hr
    have r9 : r=9 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hr
    have c0 : c=0 := by omega
    rw [r9,c0] at hq
    have q18 : q=18 := by simpa only [Nat.reduceAdd,Nat.reduceMod] using hq
    exact (qn q18).elim
  · rw [Nat.mod_eq_of_lt (show t+1<10 by omega),Nat.mod_eq_of_lt tbs] at hr
    omega

private theorem incoming_small_port (p u k d : Nat) (hp : p≤13) (hd : d≤1)
    (hk : k=(p+d)/10) (he : u=p%10+4+k) (hu : 9≤u ∧ u≤11) :
    5≤p ∧ p≤7 ∧ k=0 ∧ p+4=u := by
  by_cases ps : p<10
  · rw [Nat.mod_eq_of_lt ps] at he
    have p8 : p≤8 := by omega
    have k0 : k=0 := by rw [hk]; exact Nat.div_eq_of_lt (by omega)
    omega
  · have k1 : k=1 := by omega
    have pd : p/10=1 := by omega
    have hm := Nat.mod_add_div p 10
    omega

theorem same_u26_one_return40_survivor44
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
    U 28=12 → U 29=9 → U 31=9 → P 31=16 → U 32=6 → Q U L 32=9 → U 33=9 → U 35=9 →
    Q U L 35=0 → Q U L 36=1 → Q U L 37=8 → Q U L 40=1 →
    (((((41≤V ∧ 43≤L ∧ P 38=10 ∧ U 38=9 ∧ T U L 38=9 ∧ R U L 38=0 ∧ Q U L 38=1 ∧
    carry P (W-39)=0 ∧ carry P 40=0 ∧
    carry U 40=0 ∧ carry (T U L) 40=1 ∧ carry (R U L) 40=0 ∧
    carry (Q U L) 39=0 ∧ nextColumns (Q U L) L 39=9 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 39=9 ∧
    carry (nextColumns (Q U L) L) 39=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 39=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-40)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-40)=1 ∧
    ((P 39=4 ∧ A 39=2+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=5 ∧ T U L 39=11 ∧ R U L 39=4 ∧ Q U L 39=8 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=0) ∨
     (P 39=5 ∧ A 39=3+9*carry A (V-39) ∧ carry A 40=carry A (V-39) ∧
      U 39=6 ∧ T U L 39=13 ∧ R U L 39=8 ∧ Q U L 39=17 ∧
      carry U (L-40)=0 ∧ carry (T U L) (L-40)=1 ∧ carry (R U L) (L-40)=1))) ∧
    42≤V ∧ 44≤L ∧ P 39=5 ∧ Q U L 39=17 ∧
    U 40=7 ∧ T U L 40=14 ∧ R U L 40=10 ∧
    carry U (L-41)=0 ∧ carry (T U L) (L-41)=1 ∧ carry (R U L) (L-41)=1 ∧
    carry U 41=0 ∧ carry (T U L) 41=1 ∧ carry (R U L) 41=1 ∧
    carry (Q U L) 40=1 ∧
    nextColumns (Q U L) L 40=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 40=9 ∧
    carry (nextColumns (Q U L) L) 40=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 40=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-41)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-41)=1 ∧
    carry (Q U L) 41=0 ∧
    nextColumns (Q U L) L 41=9 ∧ nextColumns (nextColumns (Q U L) L) (L+1) 41=9 ∧
    carry (nextColumns (Q U L) L) 41=0 ∧ carry (nextColumns (nextColumns (Q U L) L) (L+1)) 41=0 ∧
    carry (nextColumns (Q U L) L) ((L+1)-42)=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) ((L+1)-42)=1 ∧
    ((P 40=2 ∧ A 40=9 ∧ carry A (V-39)=1 ∧ carry A (V-40)=0 ∧
      carry A (V-41)=0 ∧ carry A 41=1) ∨
     (P 40=11 ∧ A 40=8+9*carry A (V-40) ∧ carry A 41=carry A (V-40))) ∧
    (P 41=6 ∨ P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((U 41=8 ∧ T U L 41=16 ∧ R U L 41=13 ∧ Q U L 41=8 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=0 ∧ carry (R U L) (L-42)=1) ∨
     (U 41=9 ∧ T U L 41=18 ∧ R U L 41=18 ∧ Q U L 41=17 ∧
      carry U (L-42)=0 ∧ carry (T U L) (L-42)=1 ∧ carry (R U L) (L-42)=0))) ∧
    (P 41=7 ∨ P 41=15 ∨ P 41=16) ∧
    ((P 41=7 ∧ carry P 42=0 ∧ carry P (W-41)=0) ∨
     ((P 41=15 ∨ P 41=16) ∧ carry P 42=1 ∧ carry P (W-41)=1)) ∧
    (P 41=15 → U 41=8 ∧ Q U L 41=8) ∧
    (P 41=7 ∨ P 41=16 → U 41=9 ∧ Q U L 41=17) ∧
    ((P 40=2 ∧ P 41=15 ∧ A 41=5 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=2 ∧ P 41=16 ∧ A 41=6 ∧ carry A (V-41)=0 ∧ carry A 42=0 ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=7 ∧ A 41=9 ∧ carry A (V-40)=1 ∧ carry A (V-41)=0 ∧
       carry A (V-42)=0 ∧ carry A 42=1) ∨
     (P 40=11 ∧ P 41=15 ∧ A 41=7+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L) ∨
     (P 40=11 ∧ P 41=16 ∧ A 41=8+9*carry A (V-41) ∧ carry A 42=carry A (V-41) ∧ 43≤V ∧ 45≤L))) ∧
    44≤V ∧ 46≤L ∧ P 41=16 ∧ U 41=9 ∧ Q U L 41=17 ∧
    P 42=9 ∧ carry P 43=1 ∧ carry P (W-42)=0 ∧ carry P (W-43)=0 ∧
    U 42=6 ∧ T U L 42=13 ∧ carry U (L-43)=1 ∧
    carry U 43=0 ∧ carry (T U L) 43=1 ∧ carry (R U L) 43=0 ∧
    carry (Q U L) 42=1 ∧ carry (Q U L) 43=1 ∧
    carry (nextColumns (Q U L) L) 42=0 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 42=0 ∧
    nextColumns (Q U L) L 42+1=Q U L 42 ∧
    ((R U L 42=7 ∧ Q U L 42=15 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=7 ∧ Q U L 42=16 ∧ carry (T U L) (L-43)=0 ∧ carry (R U L) (L-43)=1) ∨
     (R U L 42=8 ∧ Q U L 42=17 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=0) ∨
     (R U L 42=8 ∧ Q U L 42=18 ∧ carry (T U L) (L-43)=1 ∧ carry (R U L) (L-43)=1)) ∧
    ((P 40=2 ∧ A 42=3+9*carry A (V-42) ∧ carry A 43=carry A (V-42)) ∨
     (P 40=11 ∧ A 42=1+9*carry A (V-42) ∧ carry A 43=carry A (V-42)))) ∧
    (Q U L 42=15 →
    45≤V ∧ 47≤L ∧ T U L 43=9 ∧ R U L 43=9 ∧ Q U L 43=18 ∧
    carry U (L-44)=1 ∧ carry (T U L) (L-44)=0 ∧ carry (R U L) (L-44)=0 ∧
    carry (T U L) 44=1 ∧ carry (R U L) 44=0 ∧ carry (Q U L) 44=1 ∧
    nextColumns (Q U L) L 43=15 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 43=11+carry (nextColumns (Q U L) L) ((L+1)-44) ∧
    carry (nextColumns (Q U L) L) 43=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 43=0 ∧
    nextColumns (nextColumns (Q U L) L) (L+1) 42=9 ∧
    ((U 43=9 ∧ P 43=9 ∧ carry U 44=0) ∨ (U 43=14 ∧ P 43=4 ∧ carry U 44=1)) ∧
    ((P 40=2 ∧ A 43+3=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43)) ∨
     (P 40=11 ∧ A 43+1=P 43+9*carry A (V-43) ∧ carry A 44=carry A (V-43))))) ∧
    (Q U L 42=15 →
    46≤V ∧ 48≤L ∧ U 43=14 ∧ P 43=4 ∧
    9≤U 44 ∧ U 44≤11 ∧ 5≤P 44 ∧ P 44≤7 ∧ P 44+4=U 44 ∧
    carry P (W-44)=0 ∧ carry P 44=0 ∧ carry P 45=0 ∧ carry U 44=1 ∧
    carry (nextColumns (Q U L) L) 44=1 ∧
    carry (nextColumns (nextColumns (Q U L) L) (L+1)) 44=1 ∧
    Q U L 44≠17 ∧ Q U L 44≠18 ∧
    ((P 40=2 ∧ A 44+1=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44)) ∨
     (P 40=11 ∧ A 44+3=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44)))) := by
  intro u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  have previous := same_u26_one_return40_fifteen42 A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26 hU27nine u28 u29 u31 p31 u32 q32 u33 u35 q35zero q36one q37eight q40one
  refine ⟨previous,?_⟩
  intro q42fifteen
  have step43 := previous.2 q42fifteen
  obtain ⟨old42,_v44,_l46,_p41,_u41,_q41,_p42,pl43,_ph42,ph43,_u42,_t42,_uh43,
    ul43,_tl43,_rl43,_ql42,_ql43,_bl42,_cl42,_bRel,_four,_anc42⟩ := previous.1
  clear old42
  obtain ⟨v45,l47,t43,r43,q43,uh44,th44,rh44,tl44,rl44,ql44,b43,c43,bl43,cl43,
    _c42,pcases,anc43⟩ := step43
  have h44V : 44<V := by omega
  have h44W : 44<W := by omega
  have h43W : 43<W := by omega
  have h44L : 44<L := by omega
  let B := nextColumns (Q U L) L
  let C := nextColumns B (L+1)
  change Admissible (L+1) B at hB
  change B 43=15 at b43
  change C 43=11+carry B ((L+1)-44) at c43
  change carry B 43=1 at bl43
  change carry C 43=0 at cl43
  have bl44 : carry B 44=1 := by rw [row_low B 43,b43,bl43]
  have cl44 : carry C 44=1 := by
    have e : carry C 44=(C 43+carry C 43)/10 := row_low C 43
    rw [c43,cl43] at e
    have bit := row_bit B (L+1) ((L+1)-44) hB (Nat.sub_le _ _)
    omega
  have qNot := future_eighteen_one_one_next_high_exclusion (Q U L) L 43 hQ hB hcQ hcB hcC
    hsmall h44L q43 bl44 cl44
  have aBound := hA.2.2.1 44 h44V
  have aBit := row_bit A V (V-44) hA (Nat.sub_le _ _)
  have dBit := row_bit A V (V-45) hA (Nat.sub_le _ _)
  have aBack : carry A (V-44)=(A 44+carry A (V-45))/10 := by
    simpa only [Nat.reduceAdd] using row_high A V 44 hA h44V
  have eu : (U 44+carry U (L-45))/10=1 := by
    simpa only [uh44,Nat.reduceAdd] using (row_high U L 44 hU h44L).symm
  have et : (T U L 44+carry (T U L) (L-45))/10=0 := by
    simpa only [th44,Nat.reduceAdd] using (row_high (T U L) L 44 hT h44L).symm
  have er : (R U L 44+carry (R U L) (L-45))/10=0 := by
    simpa only [rh44,Nat.reduceAdd] using (row_high (R U L) L 44 hR h44L).symm
  have aU := row_bit U L (L-45) hU (Nat.sub_le _ _)
  have aT := row_bit (T U L) L (L-45) hT (Nat.sub_le _ _)
  have noNine : U 43≠9 := by
    intro u9
    have p9 : P 43=9 := by
      rcases pcases with a | b
      · exact a.2.1
      · have u14 := b.1
        omega
    have ul44 : carry U 44=0 := by rw [row_low U 43,u9,ul43]
    have pl44 : carry P 44=1 := by rw [row_low P 43,p9,pl43]
    have ph44 : carry P (W-44)=0 := by
      have e : carry P (W-43)=(P 43+carry P (W-44))/10 := by
        simpa only [Nat.reduceAdd] using row_high P W 43 hP h43W
      rw [ph43,p9] at e
      omega
    have p44upper : P 44≤9 := by
      have e : carry P (W-44)=(P 44+carry P (W-45))/10 := by
        simpa only [Nat.reduceAdd] using row_high P W 44 hP h44W
      rw [ph44] at e
      omega
    have p44lower : 5≤P 44 := by
      rcases anc43 with ⟨_p2,balance,matched⟩ | ⟨_p11,balance,matched⟩
      · have a6 : A 43=6+9*carry A (V-43) := by omega
        have tr := same_matched_ancestor_transfer A P V 43 6 hA h44V hGrowA hAP (by decide) ⟨a6,matched⟩
        have bounds := transfer_bounds 6 _ _ _ _ _ _ aBound aBit dBit aBack tr
        simp only [Nat.reduceAdd] at bounds
        omega
      · have a8 : A 43=8+9*carry A (V-43) := by omega
        have tr := same_matched_ancestor_transfer A P V 43 8 hA h44V hGrowA hAP (by decide) ⟨a8,matched⟩
        have bounds := transfer_bounds 8 _ _ _ _ _ _ aBound aBit dBit aBack tr
        simp only [Nat.reduceAdd] at bounds
        omega
    have ep : U 44=(P 44+1)%10+9 := by
      have e := row_grow P W 43 hP h44W hGrowP
      rw [hPU 44 (by omega),p9,pl44,ph44] at e
      simpa only [Nat.reduceAdd,Nat.reduceMod] using e
    have ht : T U L 44=U 44%10+(U 44+carry U (L-45))%10 := by
      simpa only [T,ul44,Nat.add_zero,Nat.reduceAdd] using row_ng U L 44 hU h44L hcU
    obtain ⟨_p449,_u449,t449,_uh451,th450⟩ := large_port_forces_nine _ _ _ _ _
      ⟨p44lower,p44upper⟩ aU aT ep eu et ht
    have r449 : R U L 44=9 := by
      simpa only [R,tl44,t449,th450,Nat.reduceAdd,Nat.reduceMod] using
        row_ng (T U L) L 44 hT h44L hcT
    have rh450 : carry (R U L) (L-45)=0 := by
      rw [r449] at er
      omega
    have q4418 : Q U L 44=18 := by
      simpa only [Q,rl44,r449,rh450,Nat.reduceAdd,Nat.reduceMod] using
        row_ng (R U L) L 44 hR h44L hcR
    exact qNot.2 q4418
  have u14 : U 43=14 := by
    rcases pcases with a | b
    · exact (noNine a.1).elim
    · exact b.1
  have p4 : P 43=4 := by
    rcases pcases with a | b
    · exact (noNine a.1).elim
    · exact b.2.1
  have ul44 : carry U 44=1 := by rw [row_low U 43,u14,ul43]
  have pl44 : carry P 44=0 := by rw [row_low P 43,p4,pl43]
  have ht : T U L 44=(U 44+1)%10+(U 44+carry U (L-45))%10 := by
    simpa only [T,ul44,Nat.reduceAdd] using row_ng U L 44 hU h44L hcU
  have hr : R U L 44=(T U L 44+1)%10+(T U L 44+carry (T U L) (L-45))%10 := by
    simpa only [R,tl44,Nat.reduceAdd] using row_ng (T U L) L 44 hT h44L hcT
  have hq44 : Q U L 44=R U L 44%10+(R U L 44+carry (R U L) (L-45))%10 := by
    simpa only [Q,rl44,Nat.add_zero,Nat.reduceAdd] using row_ng (R U L) L 44 hR h44L hcR
  have upper := next_upper_eleven _ _ _ _ _ _ _ (hU.2.2.1 44 h44L) eu et er ht hr hq44 qNot.2
  have lower : 9≤U 44 := by omega
  have transfers :
      (P 40=2 ∧ CarryTransfer 1 (A 44) (carry A 45) (carry A (V-43))
        (carry A (V-44)) (carry A (V-45)) (P 44)) ∨
      (P 40=11 ∧ CarryTransfer 3 (A 44) (carry A 45) (carry A (V-43))
        (carry A (V-44)) (carry A (V-45)) (P 44)) := by
    rcases anc43 with ⟨p2,balance,matched⟩ | ⟨p11,balance,matched⟩
    · have a1 : A 43=1+9*carry A (V-43) := by omega
      exact Or.inl ⟨p2,same_matched_ancestor_transfer A P V 43 1 hA h44V hGrowA hAP (by decide) ⟨a1,matched⟩⟩
    · have a3 : A 43=3+9*carry A (V-43) := by omega
      exact Or.inr ⟨p11,same_matched_ancestor_transfer A P V 43 3 hA h44V hGrowA hAP (by decide) ⟨a3,matched⟩⟩
  have pUpper : P 44≤13 := by
    rcases transfers with ⟨_,tr⟩ | ⟨_,tr⟩
    · have bounds := transfer_bounds 1 _ _ _ _ _ _ aBound aBit dBit aBack tr
      omega
    · have bounds := transfer_bounds 3 _ _ _ _ _ _ aBound aBit dBit aBack tr
      exact bounds.2
  have ph44Bit := row_bit P W (W-44) hP (Nat.sub_le _ _)
  have ph45Bit := row_bit P W (W-45) hP (Nat.sub_le _ _)
  have pe : carry P (W-44)=(P 44+carry P (W-45))/10 := by
    simpa only [Nat.reduceAdd] using row_high P W 44 hP h44W
  have ep : U 44=P 44%10+4+carry P (W-44) := by
    have e := row_grow P W 43 hP h44W hGrowP
    rw [hPU 44 (by omega),p4,pl44,Nat.add_zero] at e
    rw [Nat.mod_eq_of_lt (show 4+carry P (W-44)<10 by omega)] at e
    simp only [Nat.reduceAdd] at e
    omega
  obtain ⟨pLower,pUpper7,ph440,port⟩ := incoming_small_port _ _ _ _ pUpper ph45Bit pe ep ⟨lower,upper⟩
  have pl45 : carry P 45=0 := by
    have e : carry P 45=(P 44+carry P 44)/10 := row_low P 44
    rw [pl44] at e
    omega
  have ancestors : 46≤V ∧
      ((P 40=2 ∧ A 44+1=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44)) ∨
       (P 40=11 ∧ A 44+3=P 44+9*carry A (V-44) ∧ carry A 45=carry A (V-44))) := by
    rcases transfers with ⟨p2,tr⟩ | ⟨p11,tr⟩
    · obtain ⟨balance,matched⟩ := normal_large_transfer 1 _ _ _ _ _ _ (by decide) (by omega) tr
      have room := matched_successor_interior A V 44 h44V hA0 hGrowA matched
      exact ⟨by omega,Or.inl ⟨p2,balance,matched⟩⟩
    · obtain ⟨balance,matched⟩ := normal_large_transfer 3 _ _ _ _ _ _ (by decide) (by omega) tr
      have room := matched_successor_interior A V 44 h44V hA0 hGrowA matched
      exact ⟨by omega,Or.inr ⟨p11,balance,matched⟩⟩
  exact ⟨ancestors.1,by omega,u14,p4,lower,upper,pLower,pUpper7,port,ph440,pl44,pl45,
    ul44,bl44,cl44,qNot.1,qNot.2,ancestors.2⟩

#print axioms same_u26_one_return40_survivor44
end P196.Research.SeventeenOneU26OneReturn40Survivor44
