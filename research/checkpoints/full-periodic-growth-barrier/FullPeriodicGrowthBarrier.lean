import P196.MovingWall.NineWireCore
namespace Fusion196.FullPeriodicGrowthBarrier
open Agent120.Neutral MovingWall.NineWire LatticeBand
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def period (P:List Nat)(p:Nat):Prop:=
  ∀i j,i<P.length→j<P.length→i%p=j%p→P[i]?=P[j]?

theorem growth_pair_zero (P:List Nat)(hp:0<P.length):
    (pairs ((norm 10 P 0).1++[1]))[0]?=some ((P[0]'hp)%10+1):=by
  let Q:=(norm 10 P 0).1
  have hl:Q.length=P.length:=norm_length _ _ _
  have h0:norm 10 P 0 |>.1[0]?=some ((P[0]'hp)%10):=by
    rw [norm_getElem P 0 hp,carryAt_zero,Nat.add_zero]
  have hQ:Q[0]?=some ((P[0]'hp)%10):=h0
  change (pairs (Q++[1]))[0]?=_
  unfold pairs
  rw [List.getElem?_zipWith']
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,List.getElem?_cons_zero]
  rw [List.getElem?_append_left (by omega),hQ]
  rfl

theorem growth_pair_inside (P:List Nat)(hrev:P.reverse=P)(i:Nat)(hi:i<P.length)(hpos:0<i):
    (pairs ((norm 10 P 0).1++[1]))[i]?=
      some (((P[i]'hi+carryAt P i)%10)+((P[i-1]'(by omega)+beAt P i)%10)):=by
  let Q:=(norm 10 P 0).1
  have hl:Q.length=P.length:=norm_length _ _ _
  have hq1:Q[i]?=some ((P[i]'hi+carryAt P i)%10):=norm_getElem P i hi
  have hq2:Q[P.length-i]?=some ((P[P.length-i]'(by omega)+carryAt P (P.length-i))%10):=
    norm_getElem P (P.length-i) (by omega)
  have he:P[P.length-i]'(by omega)=P[i-1]'(by omega):=by
    simpa only [show P.length-1-(i-1)=P.length-i by omega] using getElem_mirror P hrev (i-1) (by omega)
  rw [he] at hq2
  change Q[P.length-i]?=some ((P[i-1]'(by omega)+beAt P i)%10) at hq2
  change (pairs (Q++[1]))[i]?=_
  unfold pairs
  rw [List.getElem?_zipWith']
  rw [List.getElem?_append_left (by omega)]
  rw [List.getElem?_reverse (by simp [hl];omega)]
  have hidx:(Q++[1]).length-1-i=P.length-i:=by simp [hl]
  rw [hidx,List.getElem?_append_left (by omega),hq1,hq2]
  rfl

theorem growth_break (P:List Nat)(hrev:P.reverse=P)(hbound:∀x∈P,x≤18)
    (p:Nat)(hp:0<p)(hfit:p<P.length)(hperiod:period P p)(hm:P.length%p=0)
    (hg:(norm 10 P 0).2=1):
    ¬period (pairs ((norm 10 P 0).1++[1])) p:=by
  let x:=P[0]'(by omega)
  have h1:P[p]'hfit=x:=by
    have h:=hperiod p 0 hfit (by omega) (by simp [hp])
    rw [List.getElem?_eq_getElem hfit,List.getElem?_eq_getElem (by omega)] at h
    exact Option.some.inj h
  have h2:P[p-1]'(by omega)=x:=by
    obtain ⟨k,hk⟩:=Nat.dvd_of_mod_eq_zero hm
    have hkpos:0<k:=by
      by_cases hz:k=0
      · rw [hz,Nat.mul_zero] at hk;omega
      · omega
    have heq:P.length=p*(k-1+1):=by rw [hk,show k-1+1=k by omega]
    have hmod:(p-1)%p=(P.length-1)%p:=by
      rw [Nat.mod_eq_of_lt (by omega : p-1<p),heq,Nat.mul_succ,
        show p*(k-1)+p-1=p*(k-1)+(p-1) by omega,Nat.add_mod,Nat.mul_mod_right]
      simp [Nat.mod_eq_of_lt (by omega : p-1<p)]
    have h:=hperiod (p-1) (P.length-1) (by omega) (by omega) hmod
    rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)] at h
    exact (Option.some.inj h).trans (by simpa [x] using getElem_mirror P hrev 0 (by omega))
  have hhigh:beAt P 0=1:=by simp [beAt,carryAt,List.take_length,hg]
  have xhigh:=beAt_step P hrev 0 (by omega)
  have hb:=beAt_le_one P hbound 1 (by omega)
  rw [hhigh] at xhigh
  change 1=(x+beAt P 1)/10 at xhigh
  have hx9:9≤x:=by omega
  have hx18:x≤18:=hbound _ (List.getElem_mem (by omega))
  have hL:=carryAt_le_one P hbound (p-1) (by omega)
  have hH:=beAt_le_one P hbound (p+1) (by omega)
  have hL' :=carryAt_succ P (p-1) (by omega)
  have hH' :=beAt_step P hrev p hfit
  rw [show p-1+1=p by omega,h2] at hL'
  rw [h1] at hH'
  have hLp:=carryAt_le_one P hbound p (by omega)
  have hHp:=beAt_le_one P hbound p (by omega)
  intro hNew
  have hlen:(pairs ((norm 10 P 0).1++[1])).length=P.length+1:=by
    rw [length_pairs,List.length_append,norm_length];rfl
  have h:=hNew p 0 (by omega) (by omega) (by simp [hp])
  rw [growth_pair_zero P (by omega),growth_pair_inside P hrev p hfit hp,h1,h2] at h
  change some ((x+carryAt P p)%10+(x+beAt P p)%10)=some (x%10+1) at h
  have e:=Option.some.inj h
  by_cases hx:x=9
  · have hLc:carryAt P p=0∨carryAt P p=1:=by omega
    have hHc:beAt P p=0∨beAt P p=1:=by omega
    rcases hLc with hL0|hL1 <;> rcases hHc with hH0|hH1 <;> omega
  · have hL1:carryAt P p=1:=by omega
    have hH1:beAt P p=1:=by omega
    rw [hL1,hH1] at e
    omega
theorem val_bound (D:List Nat)(h:∀d∈D,d<10):val 10 D<10^D.length:=by
  induction D with
  |nil=>simp
  |cons x xs ih=>
    have h0:=h x (by simp)
    have h1:=ih (fun d hd=>h d (by simp [hd]))
    simp only [val_cons,List.length_cons,Nat.pow_succ]
    omega

theorem rev_pos (m:Nat)(hm:0<m):0<revNat 10 m:=by
  have hc:=digits_canonical 10 (by decide) m
  have hv:=val_digits 10 (by decide) m
  unfold revNat
  cases he:(digits 10 m).reverse with
  |nil=>
    have h0:=List.reverse_eq_nil_iff.mp he
    rw [h0] at hv
    simp [val] at hv
    omega
  |cons d ds=>
    have h:=List.head?_reverse (l:=digits 10 m)
    rw [he] at h
    simp only [List.head?_cons] at h
    have hd:d≠0:=by
      intro hz
      exact hc.2 (h.symm.trans (by rw [hz]))
    simp only [val_cons]
    omega

theorem orbit_lower (n:Nat)(hn:0<n):∀t,t≤orbit 10 n t:=by
  intro t
  induction t with
  |zero=>omega
  |succ t ih=>
    rw [orbit_succ]
    unfold step
    have hr:=rev_pos (orbit 10 n t) (orbit_pos n hn t)
    omega

def width (n t:Nat):Nat:=(digits 10 (orbit 10 n t)).length

theorem width_large (n t:Nat)(hn:0<n)(M:Nat)(ht:10^M≤t):M<width n t:=by
  have hv:=val_digits 10 (by decide) (orbit 10 n t)
  have hc:=digits_canonical 10 (by decide) (orbit 10 n t)
  have hb:=val_bound _ hc.1
  have h0:=orbit_lower n hn t
  rw [hv] at hb
  by_cases h:width n t≤M
  · have h1:=Nat.pow_le_pow_right (by decide:0<10) h
    change 10^(digits 10 (orbit 10 n t)).length≤10^M at h1
    omega
  · omega

theorem width_step (n:Nat)(hn:0<n)(t:Nat):
    width n t≤width n (t+1)∧width n (t+1)≤width n t+1:=by
  let m:=orbit 10 n t
  let D:=digits 10 m
  let P:=pairs D
  have hh:=digits_step_of_pos m (orbit_pos n hn t)
  dsimp only at hh
  change digits 10 (step 10 m)=if (norm 10 P 0).2=0 then (norm 10 P 0).1 else (norm 10 P 0).1++[1] at hh
  unfold width
  rw [orbit_succ]
  change D.length≤(digits 10 (step 10 m)).length∧(digits 10 (step 10 m)).length≤D.length+1
  rw [hh]
  split <;> simp [norm_length,P,length_pairs]

theorem crossing (w:Nat→Nat)(hw:∀t,w (t+1)≤w t+1)(s d H:Nat)
    (h0:w s≤H)(h1:H<w (s+d)):
    ∃t,s≤t∧w t=H∧w (t+1)=H+1:=by
  induction d with
  |zero=>simp only [Nat.add_zero] at h1;omega
  |succ d ih=>
    by_cases hg:H<w (s+d)
    · exact ih hg
    · refine ⟨s+d,by omega,?_,?_⟩ <;>
        have hstep:=hw (s+d) <;>
        rw [show s+(d+1)=s+d+1 by omega] at h1 <;> omega

/-- No positive decimal reverse-and-add orbit has an eventually fixed
spatial period in its complete symmetric raw column-sum words. This is
independent of temporal period, and includes the relaxed matched-G head
seam whenever the whole raw body is periodic. -/
theorem no_eventual_period (n p s:Nat)(hn:0<n)(hp:0<p):
    ¬∀t,s≤t→period (pairs (digits 10 (orbit 10 n t))) p:=by
  intro h
  let M:=p*(width n s+2)
  have hM0:width n s≤M:=by
    unfold M
    have h0:=Nat.le_mul_of_pos_left (width n s+2) hp
    omega
  have hMp:p<M:=by
    unfold M
    rw [Nat.mul_add]
    omega
  have hm:M%p=0:=by unfold M;exact Nat.mul_mod_right _ _
  have hb:=width_large n (s+(10^M+1)) hn M (by omega)
  obtain ⟨t,ht,hL,hNext⟩:=crossing (width n) (fun i=>(width_step n hn i).2) s (10^M+1) M hM0 hb
  let m:=orbit 10 n t
  let D:=digits 10 m
  let P:=pairs D
  have hlen:P.length=M:=by rw [length_pairs];exact hL
  have hfit:p<P.length:=by omega
  have hstep:=digits_step_of_pos m (orbit_pos n hn t)
  dsimp only at hstep
  change digits 10 (step 10 m)=if (norm 10 P 0).2=0 then (norm 10 P 0).1 else (norm 10 P 0).1++[1] at hstep
  have hbnd:=pairs_bound D (digits_canonical 10 (by decide) m).1
  have hg1: (norm 10 P 0).2≤1:=norm_carry_le_one 10 (by decide) P 0 hbnd (by decide)
  have hg:(norm 10 P 0).2=1:=by
    by_cases hz:(norm 10 P 0).2=0
    · have hq:=hNext
      unfold width at hq
      rw [orbit_succ] at hq
      change (digits 10 (step 10 m)).length=M+1 at hq
      rw [hstep,if_pos hz,norm_length,hlen] at hq
      omega
    · omega
  have hperiod:period P p:=h t ht
  have hbreak:=growth_break P (pairs_reverse D) hbnd p hp hfit hperiod (by rw [hlen];exact hm) hg
  have hNextP:=h (t+1) (by omega)
  rw [orbit_succ] at hNextP
  change period (pairs (digits 10 (step 10 m))) p at hNextP
  rw [hstep,if_neg (by omega)] at hNextP
  exact hbreak hNextP
theorem period_multiple {P:List Nat}{p k:Nat}(h:period P p)(hd:p∣k):period P k:=by
  intro i j hi hj hmod
  apply h i j hi hj
  rw [←Nat.mod_mod_of_dvd i hd,←Nat.mod_mod_of_dvd j hd,hmod]

def commonWidth:Nat→Nat
  |0=>1
  |k+1=>(k+1)*commonWidth k

theorem commonWidth_pos (k:Nat):0<commonWidth k:=by
  induction k with
  |zero=>decide
  |succ k ih=>exact Nat.mul_pos (by omega) ih

theorem dvd_commonWidth (p k:Nat)(hp:0<p)(h:p≤k):p∣commonWidth k:=by
  induction k with
  |zero=>omega
  |succ k ih=>
    by_cases he:p=k+1
    · subst p;exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

/-- Even allowing the full raw spatial period to change arbitrarily at
every clock cannot keep it bounded on an eventual tail. -/
theorem no_eventual_bounded_period (n B s:Nat)(hn:0<n):
    ¬∀t,s≤t→∃p,0<p∧p≤B∧period (pairs (digits 10 (orbit 10 n t))) p:=by
  intro h
  apply no_eventual_period n (commonWidth B) s hn (commonWidth_pos B)
  intro t ht
  obtain ⟨p,hp,hB,hP⟩:=h t ht
  exact period_multiple hP (dvd_commonWidth p B hp hB)

#print axioms growth_break
#print axioms no_eventual_period
#print axioms no_eventual_bounded_period
end Fusion196.FullPeriodicGrowthBarrier
