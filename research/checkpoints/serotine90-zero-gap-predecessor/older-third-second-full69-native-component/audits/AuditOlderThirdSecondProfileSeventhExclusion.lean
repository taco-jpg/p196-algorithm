import P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example (m k j c : Nat → Nat) (N : Nat)
    (hm : Admissible N m)
    (hk : Admissible (N+1) k)
    (hj : Admissible (N+1) j)
    (hc : Admissible (N+1) c)
    (hRoom : 6 < N)
    (hMGrow : carry m N=1)
    (hKZero : carry k (N+1)=0)
    (hJZero : carry j (N+1)=0)
    (hCZero : carry c (N+1)=0)
    (hMK : nextColumns m N 6=k 6)
    (hKJ : nextColumns k (N+1) 6=j 6)
    (hJC : nextColumns j (N+1) 6=c 6)
    (hM5 : m 5=15)
    (hMLow : carry m 6=1)
    (hKLow : carry k 6=1)
    (hJLow : carry j 6=0)
    (hCLow : carry c 6=1)
    (hKBack : backCarry k (N+1) 6=1)
    (hJBack : backCarry j (N+1) 6=1)
    (hCBack : backCarry c (N+1) 6=1) :
k 6=14 ∧ j 6=9 ∧ c 6=9 ∧ nextColumns c (N+1) 6=0 ∧
    backCarry k (N+1) 7=0 ∧
    backCarry j (N+1) 7=1 ∧
    backCarry c (N+1) 7=1 ∧
    ((m 6=8 ∧ backCarry m N 6=0 ∧ carry m 7=0) ∨
     (m 6=17 ∧ backCarry m N 6=1 ∧ carry m 7=1)) := by
  exact P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion.physical_fifteen_forward_necessity m k j c N hm hk hj hc hRoom hMGrow hKZero hJZero hCZero hMK hKJ hJC hM5 hMLow hKLow hJLow hCLow hKBack hJBack hCBack

#print axioms P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion.physical_fifteen_forward_necessity

example (x w v s m k j c : Nat → Nat) (T N : Nat)
    (hx : Admissible T x)
    (hw : Admissible N w) (hv : Admissible N v)
    (hs : Admissible N s) (hm : Admissible N m)
    (hk : Admissible (N+1) k) (hj : Admissible (N+1) j)
    (hc : Admissible (N+1) c)
    (hTN : N=T+1) (hRoom : 9 ≤ N)
    (hXGrow : carry x T=1)
    (hWZero : carry w N=0) (hVZero : carry v N=0)
    (hSZero : carry s N=0) (hMGrow : carry m N=1)
    (hKZero : carry k (N+1)=0)
    (hJZero : carry j (N+1)=0)
    (hCZero : carry c (N+1)=0)
    (hXW : ∀ i, i<N → nextColumns x T i=w i)
    (hWV : ∀ i, i<N → nextColumns w N i=v i)
    (hVS : ∀ i, i<N → nextColumns v N i=s i)
    (hSM : ∀ i, i<N → nextColumns s N i=m i)
    (hMK : ∀ i, i<N+1 → nextColumns m N i=k i)
    (hKJ : ∀ i, i<N+1 → nextColumns k (N+1) i=j i)
    (hJC : ∀ i, i<N+1 → nextColumns j (N+1) i=c i)
    (hX5 : x 5=8 ∨ x 5=17)
    (hW : [w 0,w 1,w 2,w 3,w 4,w 5]=[1,6,8,5,5,11])
    (hV : [v 0,v 1,v 2,v 3,v 4,v 5]=[2,12,16,10,11,3])
    (hS : [s 0,s 1,s 2,s 3,s 4,s 5]=[5,5,14,2,3,7])
    (hM : [m 0,m 1,m 2,m 3,m 4,m 5]=[10,11,8,5,6,15])
    (hK : [k 0,k 1,k 2,k 3,k 4,k 5]=[1,3,10,13,11,12])
    (hJ : [j 0,j 1,j 2,j 3,j 4,j 5]=[2,7,1,8,4,6])
    (hC : [c 0,c 1,c 2,c 3,c 4,c 5]=[4,14,2,16,8,13])
    (hCBack6 : backCarry c (N+1) 6=1) :
False := by
  exact P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion.physical_second_profile_fifteen_impossible x w v s m k j c T N hx hw hv hs hm hk hj hc hTN hRoom hXGrow hWZero hVZero hSZero hMGrow hKZero hJZero hCZero hXW hWV hVS hSM hMK hKJ hJC hX5 hW hV hS hM hK hJ hC hCBack6

#print axioms P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion.physical_second_profile_fifteen_impossible
