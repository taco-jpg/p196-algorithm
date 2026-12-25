import P196.Direct196Overflow.AZeroBalanceFiveExit
import P196.Direct196Overflow.AZeroNineBalance

/-!
One exact upper profile arising after a repeated-nine strip cannot exit
on this column. The original P..E transitions force G9 and preserve the
same successor tuple, including its upper P/L/K/J/I data.
This is one necessary step, not a finite-run or family exclusion.
-/
namespace Direct196Overflow.AZeroLowHUpperNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

/-- The balance9 arm with H low0 and balance4. -/
def UpperNine (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (s 0).delay.toNat+(s 0).low = 9+(s 0).high ∧
  ((s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = 1) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 1 ∧ (s 5).low = 0 ∧
    (s 5).delay.toNat = 4+(s 5).high) ∧
  ((s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 0) ∧
  ((s 7).overflow = 1 ∧ (s 7).low = 1 ∧ (s 7).high = 1 ∧
    (s 7).delay.toNat = 0) ∧
  ((s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)

/-- The same next tuple has P balance0 and H balance5. -/
def UpperZero (s : Nat → State) : Prop :=
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (s 0).delay.toNat+(s 0).low = (s 0).high ∧
  ((s 1).overflow = 0 ∧ (s 1).low = 1 ∧ (s 1).high = 0) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 0) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 1 ∧ (s 3).high = 0) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high = 1) ∧
  ((s 5).overflow = 1 ∧ (s 5).low = 1 ∧ (s 5).high ≤ 1 ∧
    (s 5).delay.toNat = 4+(s 5).high) ∧
  ((s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 0) ∧
  ((s 7).overflow = 1 ∧ (s 7).low = 1 ∧ (s 7).high = 1 ∧
    (s 7).delay.toNat = 0) ∧
  ((s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)

private theorem next_low (s t : State) (a : Nat) (ht : Transition s a t) :
    t.low = (a+s.low)/10 := by
  have hx := congrArg State.low ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_overflow (s t : State) (a : Nat) (ht : Transition s a t) :
    t.overflow = s.overflow := by
  have hx := congrArg State.overflow ht.2.2.2.2
  simpa only [nextState] using hx

private theorem next_delay (s t : State) (a : Nat)
    (ht : Transition s a t) (hg : s.overflow = 1) :
    t.delay.toNat = (a+t.high)%10 := by
  have hx := congrArg (fun v : State => v.delay.toNat) ht.2.2.2.2
  simpa [nextState,hg] using hx

private theorem next_nongrowth (s t : State) (a l h : Nat)
    (ht : Transition s a t) (hg : s.overflow = 0)
    (hl : (a+s.low)/10 = l) (hh : t.high = h) :
    t.overflow = 0 ∧ t.low = l ∧ t.high = h :=
  ⟨(next_overflow s t a ht).trans hg,
    (next_low s t a ht).trans hl,hh⟩

private theorem upper_emit00 (q b z : Nat) (_hq : (q+b)/10 = 0)
    (he : q%10+(q+b)%10 = z) : 2*q+b = z := by
  have hq0 : q < 10 := by omega
  have hqb : q+b < 10 := by omega
  rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
  omega

private theorem upper_emit10 (q b z : Nat) (_hb : b ≤ 1)
    (_hquot : (q+b)/10 = 0) (he : (q+1)%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 0 ∧ z = 9) ∨ 2*q+1+b = z := by
  by_cases h9 : q = 9
  · have b0 : b = 0 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b0,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add]
        using he.symm
    exact Or.inl ⟨h9,b0,z9⟩
  · have hq0 : q+1 < 10 := by omega
    have hqb : q+b < 10 := by omega
    rw [Nat.mod_eq_of_lt hq0,Nat.mod_eq_of_lt hqb] at he
    exact Or.inr (by omega)

private theorem upper_emit01 (q b z : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (hquot : (q+b)/10 = 1) (he : q%10+(q+b)%10 = z) :
    (q = 9 ∧ b = 1 ∧ z = 9) ∨ 2*q+b = z+20 := by
  by_cases h9 : q = 9
  · have b1 : b = 1 := by omega
    have z9 : z = 9 := by
      simpa only [h9,b1,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using he.symm
    exact Or.inl ⟨h9,b1,z9⟩
  · have hd : q/10 = 1 := by omega
    have hm0 := Nat.mod_add_div q 10
    have hm1 := Nat.mod_add_div (q+b) 10
    rw [hd] at hm0
    rw [hquot] at hm1
    exact Or.inr (by omega)

private theorem upper_emit11 (q b z : Nat) (_hq : q ≤ 18) (_hb : b ≤ 1)
    (hquot : (q+b)/10 = 1) (he : (q+1)%10+(q+b)%10 = z) :
    2*q+1+b = z+20 := by
  have hd : (q+1)/10 = 1 := by omega
  have hm0 := Nat.mod_add_div (q+1) 10
  have hm1 := Nat.mod_add_div (q+b) 10
  rw [hd] at hm0
  rw [hquot] at hm1
  omega

private theorem upper_zero_quotient_bound (q b : Nat)
    (hq : (q+b)/10 = 0) : q+b ≤ 9 := by
  omega

private theorem upper_linear_prefix
    (l k j i h bl bk bj bi : Nat)
    (_ll : 8 ≤ l) (_ksum : k+bk ≤ 9)
    (el : (l = 9 ∧ bl = 0 ∧ k = 9) ∨ 2*l+1+bl = k)
    (_ek : 2*k+bk = j)
    (ej : (j = 9 ∧ bj = 1 ∧ i = 9) ∨ 2*j+bj = i+20)
    (_ei : 2*i+1+bi = h+20) :
    l = 9 ∧ k = 9 ∧ j = 18 ∧ i = 16+bj ∧
      h = 13+2*bj+bi ∧ bl = 0 ∧ bk = 0 := by
  have lv : l = 9 ∧ bl = 0 ∧ k = 9 := by
    rcases el with corner | linear
    · exact corner
    · omega
  have bkv : bk = 0 := by omega
  have jv : j = 18 := by omega
  have iv : i = 16+bj := by
    rcases ej with corner | linear <;> omega
  have hv : h = 13+2*bj+bi := by omega
  exact ⟨lv.1,lv.2.2,jv,iv,hv,lv.2.1,bkv⟩

private theorem upper_h_from_prefix
    (h g bj bi bh eta : Nat)
    (_bj : bj ≤ 1) (_bi : bi ≤ 1) (_bh : bh ≤ 1)
    (_h : h = 13+2*bj+bi)
    (hq : (h+bh)/10 = eta)
    (he : h%10+(4+eta) = g)
    (gc : g = 4 ∨ g = 6 ∨ g = 9) :
    h = 14 ∧ g = 9 ∧ bj = 0 ∧ bi = 1 ∧ eta = 1 := by
  have lower : 13 ≤ h := by omega
  have upper : h ≤ 16 := by omega
  have hd : h/10 = 1 := by omega
  have hbd : (h+bh)/10 = 1 := by omega
  have ve : eta = 1 := hq.symm.trans hbd
  have hm := Nat.mod_add_div h 10
  rw [hd] at hm
  have relation : g+5 = h := by
    rw [ve] at he
    omega
  clear hq he hd hbd hm
  have vals : g = 9 ∧ bj = 0 ∧ bi = 1 := by
    rcases gc with four | six | nine <;> omega
  exact ⟨by omega,vals.1,vals.2.1,vals.2.2,ve⟩

private theorem zero_upper_linear
    (l k j i bl bk bj bi eta : Nat)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1)
    (_bi : bi ≤ 1) (_eta : eta ≤ 1)
    (el : (l = 9 ∧ bl = 0 ∧ k = 9) ∨ 2*l+1+bl = k)
    (_ek : 2*k+bk = j)
    (ej : (j = 9 ∧ bj = 0 ∧ i = 9) ∨ 2*j+1+bj = i)
    (_ei : 2*i+1+bi = (4+9*eta)+20) :
    l = eta ∧ k = 2+eta ∧ j = 5+2*eta ∧ i = 11+5*eta ∧
      bl+eta = 1 ∧ bk = 1 ∧ bj = eta ∧ bi+eta = 1 := by
  have ec : eta = 0 ∨ eta = 1 := by omega
  have iv : i = 11+5*eta ∧ bi+eta = 1 := by
    rcases ec with zero | one <;> omega
  have jv : j = 5+2*eta ∧ bj = eta := by
    rcases ec with zero | one
    all_goals rcases ej with corner | linear
    all_goals omega
  have kv : k = 2+eta ∧ bk = 1 := by
    rcases ec with zero | one <;> omega
  have lv : l = eta ∧ bl+eta = 1 := by
    rcases ec with zero | one
    all_goals rcases el with corner | linear
    all_goals omega
  exact ⟨lv.1,kv.1,jv.1,iv.1,lv.2,kv.2,jv.2,iv.2⟩

private theorem upper_numbers
    (l k j i h g bl bk bj bi bh eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18)
    (_ai : i ≤ 18) (_ah : h ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1)
    (_bi : bi ≤ 1) (_bh : bh ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 0)
    (_qj : (j+bj)/10 = 1) (_qi : (i+bi)/10 = 1)
    (_qh : (h+bh)/10 = eta)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : j%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = h)
    (eh : h%10+(4+eta) = g)
    (_ll : 8 ≤ l) (gc : g = 4 ∨ g = 6 ∨ g = 9) :
    l = 9 ∧ k = 9 ∧ j = 18 ∧ i = 16 ∧ h = 14 ∧ g = 9 ∧
      bl = 0 ∧ bk = 0 ∧ bj = 0 ∧ bi = 1 ∧ eta = 1 := by
  have ln := upper_emit10 l bl k _bl _ql el
  have kn := upper_emit00 k bk j _qk ek
  have jn := upper_emit01 j bj i _aj _bj _qj ej
  have inn := upper_emit11 i bi h _ai _bi _qi ei
  have ksum := upper_zero_quotient_bound k bk _qk
  obtain ⟨vl,vk,vj,vi,vh,bvl,bvk⟩ :=
    upper_linear_prefix l k j i h bl bk bj bi _ll ksum ln kn jn inn
  obtain ⟨hv,gv,bjv,biv,ve⟩ :=
    upper_h_from_prefix h g bj bi bh eta _bj _bi _bh vh _qh eh gc
  exact ⟨vl,vk,vj,by simpa only [bjv,Nat.add_zero] using vi,
    hv,gv,bvl,bvk,bjv,biv,ve⟩

/-- All nine original row transitions share the same next tuple. -/
theorem upper_balance_nine_forces_nine
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : UpperNine s) (hb : a 9 = 0 ∨ a 9 = 11) :
    a 1 = 9 ∧ a 2 = 9 ∧ a 3 = 18 ∧ a 4 = 16 ∧ a 5 = 14 ∧
      a 6 = 9 ∧ a 7 = 9 ∧ a 8 = 0 ∧ a 9 = 0 ∧
      (s 5).high = 1 ∧ UpperZero t := by
  rcases hp with ⟨pg,pl,ph,pbal,l,k,j,i,h,g,f,e⟩
  have casesG := tail_cases
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        he (r+6) (by omega))
    g f e hb
  have gc : a 6 = 4 ∨ a 6 = 6 ∨ a 6 = 9 := by
    rcases casesG with hg4 | hg6 | hg9
    · exact Or.inl hg4.1
    · exact Or.inr (Or.inl hg6.1)
    · exact Or.inr (Or.inr hg9.1)
  have ep : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have ll : 8 ≤ a 1 := by omega
  have el : (a 1+1)%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 1 (by decide)
  have ek : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he 2 (by decide)
  have ej : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 3 (by decide)
  have ei : (a 4+1)%10+(a 4+(t 4).high)%10 = a 5 := by
    simpa only [emit,i.1,if_true,i.2.1] using he 4 (by decide)
  have eh : a 5%10+(4+(s 5).high) = a 6 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,h.2.2,Nat.add_zero]
      using he 5 (by decide)
  obtain ⟨v1,v2,v3,v4,v5,v6,b1,b2,b3,b4,hhigh⟩ := upper_numbers
    (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)
    (t 1).high (t 2).high (t 3).high (t 4).high (t 5).high (s 5).high
    (ht 1 (by decide)).1 (ht 2 (by decide)).1 (ht 3 (by decide)).1
    (ht 4 (by decide)).1 (ht 5 (by decide)).1
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 (ht 4 (by decide)).2.2.1 (ht 5 (by decide)).2.2.1
    ((ht 1 (by decide)).2.2.2.1.trans l.2.2)
    ((ht 2 (by decide)).2.2.2.1.trans k.2.2)
    ((ht 3 (by decide)).2.2.2.1.trans j.2.2)
    ((ht 4 (by decide)).2.2.2.1.trans i.2.2)
    (ht 5 (by decide)).2.2.2.1 el ek ej ei eh ll gc
  obtain ⟨v7,v8,v9,ng,nf,ne⟩ := nine_tail_preserves_ports
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        he (r+6) (by omega))
    g f e v6 hb
  have pscalar := bounded_output_balance (a 0) (t 0).high
    (s 0).low (s 0).high (s 0).delay.toNat 9 9
    (ht 0 (by decide)).1 (ht 0 (by decide)).2.2.1 pl
    (ht 0 (by decide)).2.2.2.1 pbal (ep.trans v1)
    (by decide) (by decide)
  have npl := next_low (s 0) (t 0) (a 0) (ht 0 (by decide))
  have npd := next_delay (s 0) (t 0) (a 0) (ht 0 (by decide)) pg
  have npl' : (t 0).low = (s 0).high := npl.trans pscalar.1
  have pnext := pscalar.2
  have npb : (t 0).delay.toNat+(t 0).low = (t 0).high := by
    rw [npd,npl]
    omega
  have nl := next_nongrowth (s 1) (t 1) (a 1) 1 0 (ht 1 (by decide)) l.1
    (by simp only [v1,l.2.1,Nat.reduceAdd,Nat.reduceDiv]) b1
  have nk := next_nongrowth (s 2) (t 2) (a 2) 0 0 (ht 2 (by decide)) k.1
    (by simp only [v2,k.2.1,Nat.add_zero,Nat.reduceDiv]) b2
  have nj := next_nongrowth (s 3) (t 3) (a 3) 1 0 (ht 3 (by decide)) j.1
    (by simp only [v3,j.2.1,Nat.add_zero,Nat.reduceDiv]) b3
  have ni := next_nongrowth (s 4) (t 4) (a 4) 1 1 (ht 4 (by decide)) i.1
    (by simp only [v4,i.2.1,Nat.reduceAdd,Nat.reduceDiv]) b4
  have nhl : (t 5).low = 1 := by
    simpa only [v5,h.2.1,Nat.add_zero,Nat.reduceDiv] using
      next_low (s 5) (t 5) (a 5) (ht 5 (by decide))
  have nhd : (t 5).delay.toNat = 4+(t 5).high := by
    have hbit := (ht 5 (by decide)).2.2.1
    have hd := next_delay (s 5) (t 5) (a 5) (ht 5 (by decide)) h.1
    rw [v5] at hd
    omega
  refine ⟨v1,v2,v3,v4,v5,v6,v7,v8,v9,hhigh,?_⟩
  exact ⟨(next_overflow (s 0) (t 0) (a 0) (ht 0 (by decide))).trans pg,
    by omega,(ht 0 (by decide)).2.2.1,npb,nl,nk,nj,ni,
    ⟨(next_overflow (s 5) (t 5) (a 5) (ht 5 (by decide))).trans h.1,
      nhl,(ht 5 (by decide)).2.2.1,nhd⟩,ng,nf,ne⟩

#print axioms upper_balance_nine_forces_nine
end Direct196Overflow.AZeroLowHUpperNine

/- Additive transport of the shared UpperZero tuple through another G9. -/
namespace Direct196Overflow.AZeroLowHUpperNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBalanceFiveExit
open Direct196Overflow.AZeroNineBalance
set_option autoImplicit false
set_option Elab.async false

/-- Both small-balance upper arms are retained. -/
def SmallUpper (eta : Nat) (s : Nat → State) : Prop :=
  eta ≤ 1 ∧
  (s 0).overflow = 1 ∧ (s 0).low ≤ 1 ∧ (s 0).high ≤ 1 ∧
  (s 0).delay.toNat+(s 0).low = eta+(s 0).high ∧
  ((s 1).overflow = 0 ∧ (s 1).low = 0 ∧ (s 1).high+eta = 1) ∧
  ((s 2).overflow = 0 ∧ (s 2).low = 0 ∧ (s 2).high = 1) ∧
  ((s 3).overflow = 0 ∧ (s 3).low = 0 ∧ (s 3).high = eta) ∧
  ((s 4).overflow = 0 ∧ (s 4).low = 1 ∧ (s 4).high+eta = 1) ∧
  ((s 5).overflow = 1 ∧ (s 5).low = eta ∧ (s 5).high ≤ 1 ∧
    (s 5).delay.toNat+(s 5).low = 4+(s 5).high) ∧
  ((s 6).overflow = 0 ∧ (s 6).low = 1 ∧ (s 6).high = 0) ∧
  ((s 7).overflow = 1 ∧ (s 7).low = 1 ∧ (s 7).high = 1 ∧
    (s 7).delay.toNat = 0) ∧
  ((s 8).overflow = 0 ∧ (s 8).low = 0 ∧ (s 8).high = 0)

private theorem zero_upper_numbers
    (l k j i bl bk bj bi eta : Nat)
    (_al : l ≤ 18) (_ak : k ≤ 18) (_aj : j ≤ 18) (_ai : i ≤ 18)
    (_bl : bl ≤ 1) (_bk : bk ≤ 1) (_bj : bj ≤ 1) (_bi : bi ≤ 1)
    (_eta : eta ≤ 1)
    (_ql : (l+bl)/10 = 0) (_qk : (k+bk)/10 = 0)
    (_qj : (j+bj)/10 = 0) (_qi : (i+bi)/10 = 1)
    (el : (l+1)%10+(l+bl)%10 = k)
    (ek : k%10+(k+bk)%10 = j)
    (ej : (j+1)%10+(j+bj)%10 = i)
    (ei : (i+1)%10+(i+bi)%10 = 4+9*eta) :
    l = eta ∧ k = 2+eta ∧ j = 5+2*eta ∧ i = 11+5*eta ∧
      bl+eta = 1 ∧ bk = 1 ∧ bj = eta ∧ bi+eta = 1 := by
  have ln := upper_emit10 l bl k _bl _ql el
  have kn := upper_emit00 k bk j _qk ek
  have jn := upper_emit10 j bj i _bj _qj ej
  have inn := upper_emit11 i bi (4+9*eta) _ai _bi _qi ei
  exact zero_upper_linear l k j i bl bk bj bi eta
    _bl _bk _bj _bi _eta ln kn jn inn

theorem upper_zero_nine_transports
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : UpperZero s) (hg : a 6 = 9) (hb : a 9 = 0 ∨ a 9 = 11) :
    a 0 = (s 5).high+9*(s 0).high ∧
    a 1 = (s 5).high ∧ a 2 = 2+(s 5).high ∧
    a 3 = 5+2*(s 5).high ∧ a 4 = 11+5*(s 5).high ∧
    a 5 = 4+9*(s 5).high ∧ a 6 = 9 ∧ a 7 = 9 ∧ a 8 = 0 ∧ a 9 = 0 ∧
    SmallUpper (s 5).high t := by
  rcases hp with ⟨pg,pl,ph,pbal,l,k,j,i,h,g,f,e⟩
  have heta := h.2.2.1
  have hbal : (s 5).delay.toNat+(s 5).low = 5+(s 5).high := by
    have hl := h.2.1
    have hd := h.2.2.2
    omega
  have hs := growth_nine_complements_balance (s 5) (t 5) (a 5) 5
    (ht 5 (by decide)) ((he 5 (by decide)).trans hg)
    h.1 (by simpa only [h.2.1] using (Nat.le_refl 1)) (by decide) (by decide) hbal
  have vh : a 5 = 4+9*(s 5).high := by have hx := hs.1; omega
  have nhbal : (t 5).delay.toNat+(t 5).low = 4+(t 5).high := by
    have hx := hs.2.2
    omega
  have el : (a 1+1)%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,l.1,if_true,l.2.1] using he 1 (by decide)
  have ek : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he 2 (by decide)
  have ej : (a 3+1)%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,j.1,if_true,j.2.1] using he 3 (by decide)
  have ei : (a 4+1)%10+(a 4+(t 4).high)%10 = 4+9*(s 5).high := by
    simpa only [emit,i.1,if_true,i.2.1,vh] using he 4 (by decide)
  obtain ⟨v1,v2,v3,v4,b1,b2,b3,b4⟩ := zero_upper_numbers
    (a 1) (a 2) (a 3) (a 4) (t 1).high (t 2).high (t 3).high (t 4).high (s 5).high
    (ht 1 (by decide)).1 (ht 2 (by decide)).1
    (ht 3 (by decide)).1 (ht 4 (by decide)).1
    (ht 1 (by decide)).2.2.1 (ht 2 (by decide)).2.2.1
    (ht 3 (by decide)).2.2.1 (ht 4 (by decide)).2.2.1 heta
    ((ht 1 (by decide)).2.2.2.1.trans l.2.2)
    ((ht 2 (by decide)).2.2.2.1.trans k.2.2)
    ((ht 3 (by decide)).2.2.2.1.trans j.2.2)
    ((ht 4 (by decide)).2.2.2.1.trans i.2.2) el ek ej ei
  obtain ⟨v7,v8,v9,ng,nf,ne⟩ := nine_tail_preserves_ports
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+6) (by omega))
    g f e hg hb
  have ep : (a 0+(s 0).low)%10+(s 0).delay.toNat = (s 5).high := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false,v1] using he 0 (by decide)
  have pscalar := bounded_output_balance
    (a 0) (t 0).high (s 0).low (s 0).high (s 0).delay.toNat 0 (s 5).high
    (ht 0 (by decide)).1 (ht 0 (by decide)).2.2.1 pl
    (ht 0 (by decide)).2.2.2.1
    (by simpa only [Nat.zero_add] using pbal) ep (by omega) (by omega)
  have vp : a 0 = (s 5).high+9*(s 0).high := by
    have hm := Nat.mod_add_div (a 0+(s 0).low) 10
    rw [pscalar.1] at hm
    omega
  have npl := next_low (s 0) (t 0) (a 0) (ht 0 (by decide))
  have npd := next_delay (s 0) (t 0) (a 0) (ht 0 (by decide)) pg
  have npl' : (t 0).low = (s 0).high := npl.trans pscalar.1
  have npb : (t 0).delay.toNat+(t 0).low = (s 5).high+(t 0).high := by
    have hx := pscalar.2
    rw [← npd,← npl] at hx
    simpa only [Nat.add_zero] using hx
  have nl := next_nongrowth (s 1) (t 1) (a 1) 0 (t 1).high
    (ht 1 (by decide)) l.1
    (by rw [v1,l.2.1]; omega) rfl
  have nk := next_nongrowth (s 2) (t 2) (a 2) 0 1
    (ht 2 (by decide)) k.1
    (by rw [v2,k.2.1]; omega) b2
  have nj := next_nongrowth (s 3) (t 3) (a 3) 0 (s 5).high
    (ht 3 (by decide)) j.1
    (by rw [v3,j.2.1]; omega) b3
  have ni := next_nongrowth (s 4) (t 4) (a 4) 1 (t 4).high
    (ht 4 (by decide)) i.1
    (by rw [v4,i.2.1]; omega) rfl
  refine ⟨vp,v1,v2,v3,v4,vh,hg,v7,v8,v9,?_⟩
  exact ⟨heta,(next_overflow (s 0) (t 0) (a 0) (ht 0 (by decide))).trans pg,
    by omega,(ht 0 (by decide)).2.2.1,npb,
    ⟨nl.1,nl.2.1,b1⟩,nk,nj,⟨ni.1,ni.2.1,b4⟩,
    ⟨(next_overflow (s 5) (t 5) (a 5) (ht 5 (by decide))).trans h.1,
      hs.2.1,(ht 5 (by decide)).2.2.1,nhbal⟩,ng,nf,ne⟩

#print axioms upper_zero_nine_transports
end Direct196Overflow.AZeroLowHUpperNine

/- Additive exclusion of only the eta0 small-upper profile. -/
namespace Direct196Overflow.AZeroLowHUpperNine
open Agent107.FoldedTransducer
open Direct196Overflow.AZeroBalanceFiveExit
set_option autoImplicit false
set_option Elab.async false

theorem small_upper_zero_binary_impossible
    (s t : Nat → State) (a : Nat → Nat)
    (ht : ∀ r, r < 9 → Transition (s r) (a r) (t r))
    (he : ∀ r, r < 9 → emit (s r) (a r) (t r).high = a (r+1))
    (hp : SmallUpper 0 s) (hb : a 9 = 0 ∨ a 9 = 11) : False := by
  rcases hp with ⟨_eta,pg,_pl,ph,pbal,l,k,j,i,h,g,f,e⟩
  have pdelay : (s 0).delay.toNat ≤ 1 := by omega
  have ep : (a 0+(s 0).low)%10+(s 0).delay.toNat = a 1 := by
    simpa only [emit,pg,Nat.one_ne_zero,if_false] using he 0 (by decide)
  have prem := Nat.mod_lt (a 0+(s 0).low) (by decide : 0 < 10)
  have lcap : a 1 ≤ 10 := by omega
  have lh : (s 1).high = 1 := by have hx := l.2.2; omega
  have bL := (ht 1 (by decide)).2.2.1
  have bK := (ht 2 (by decide)).2.2.1
  have bJ := (ht 3 (by decide)).2.2.1
  have bI := (ht 4 (by decide)).2.2.1
  have qL := (ht 1 (by decide)).2.2.2.1.trans lh
  have qK := (ht 2 (by decide)).2.2.2.1.trans k.2.2
  have qJ := (ht 3 (by decide)).2.2.2.1.trans j.2.2
  have el : a 1%10+(a 1+(t 1).high)%10 = a 2 := by
    simpa only [emit,l.1,if_true,l.2.1,Nat.add_zero] using he 1 (by decide)
  have ek : a 2%10+(a 2+(t 2).high)%10 = a 3 := by
    simpa only [emit,k.1,if_true,k.2.1,Nat.add_zero] using he 2 (by decide)
  have ej : a 3%10+(a 3+(t 3).high)%10 = a 4 := by
    simpa only [emit,j.1,if_true,j.2.1,Nat.add_zero] using he 3 (by decide)
  have kmin : 9 ≤ a 2 := by omega
  have l9 : a 1 = 9 := by
    have lc : a 1 = 9 ∨ a 1 = 10 := by omega
    rcases lc with l9 | l10
    · exact l9
    · have qd : (10+(t 1).high)/10 = 1 := by omega
      have hm := Nat.mod_add_div (10+(t 1).high) 10
      rw [qd] at hm
      rw [l10] at el
      simp only [Nat.reduceMod,Nat.zero_add] at el
      omega
  have bl1 : (t 1).high = 1 := by omega
  have k9 : a 2 = 9 := by
    simpa only [l9,bl1,Nat.reduceAdd,Nat.reduceMod] using el.symm
  have bk1 : (t 2).high = 1 := by omega
  have j9 : a 3 = 9 := by
    simpa only [k9,bk1,Nat.reduceAdd,Nat.reduceMod] using ek.symm
  have bj0 : (t 3).high = 0 := by omega
  have i18 : a 4 = 18 := by
    simpa only [j9,bj0,Nat.reduceAdd,Nat.reduceMod] using ej.symm
  have ei : 19%10+(18+(t 4).high)%10 = a 5 := by
    simpa only [emit,i.1,if_true,i.2.1,i18,Nat.reduceAdd] using he 4 (by decide)
  have idiv : (18+(t 4).high)/10 = 1 := by omega
  have irm := Nat.mod_add_div (18+(t 4).high) 10
  rw [idiv] at irm
  simp only [Nat.reduceMod] at ei
  have hinput : a 5 = 17+(t 4).high := by omega
  have hq := (ht 5 (by decide)).2.2.2.1
  have hbit := (ht 5 (by decide)).2.2.1
  have hh : (s 5).high = 1 := by omega
  have hd : (s 5).delay.toNat = 5 := by
    have hl := h.2.1
    have hbal := h.2.2.2
    omega
  have eh : a 5%10+5 = a 6 := by
    simpa only [emit,h.1,Nat.one_ne_zero,if_false,h.2.1,Nat.add_zero,hd]
      using he 5 (by decide)
  have hdiv : a 5/10 = 1 := by omega
  have hrm := Nat.mod_add_div (a 5) 10
  rw [hdiv] at hrm
  have gmin : 12 ≤ a 6 := by omega
  have tc := tail_cases
    (fun r => s (r+6)) (fun r => t (r+6)) (fun r => a (r+6))
    (by intro r hr; exact ht (r+6) (by omega))
    (by
      intro r hr
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using he (r+6) (by omega))
    g f e hb
  rcases tc with h4 | h6 | h9
  · have hg : a 6 = 4 := h4.1
    omega
  · have hg : a 6 = 6 := h6.1
    omega
  · have hg : a 6 = 9 := h9.1
    omega

#print axioms small_upper_zero_binary_impossible
end Direct196Overflow.AZeroLowHUpperNine
