import P196.N228RootSuffixObstruction.Bridge

/-! A genuine two-row carry obstruction for an inner source. The low
pad follows the same physical exit carry and both reverse inlets remain1. -/
namespace NeutralNineCap.EightBulkNineInnerOpeningAlphabet
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_last (U : List Nat) (m : Nat) :
    aligned (U++[m]) 0 0=
      aligned U 0 (m/10)++[(m+exitCarry U 0)%10+m%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem aligned_last_one (U : List Nat) (a : Nat) :
    aligned (U++[a]) 0 1=
      aligned U 0 ((a+1)/10)++[(a+exitCarry U 0)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem two_digits_range (d c : Nat) (hd5 : 5≤d) (hd7 : d≤7) (hc : c≤1) :
    11≤(d+c)%10+(d+1)%10 ∧ (d+c)%10+(d+1)%10≤16 := by
  have hdc : d+c<10 := by omega
  have hd1 : d+1<10 := by omega
  rw [Nat.mod_eq_of_lt hdc,Nat.mod_eq_of_lt hd1]
  omega

private theorem large_carry_one (p c : Nat) (hp11 : 11≤p) (hp16 : p≤16) (hc : c≤1) :
    (p+c)/10=1 := by omega

private theorem last_digit_small (p : Nat) (hp11 : 11≤p) (hp16 : p≤16) :
    (p+1)%10≤8 := by omega

private theorem small_exit (p c : Nat) (hp : p≤8) (hc : c≤1) :
    (p+c)/10=0 := Nat.div_eq_of_lt (by omega)

/-- The full actual image is kept; this is not a rule about an unrelated
prefix having a feasible carry. -/
theorem five_to_seven_inner_window_exit_zero
    (D E F V : List Nat) (d J : Nat)
    (hD : bounded D) (hE : bounded E) (hF : bounded F)
    (hDsplit : D=V++[d]) (hd5 : 5≤d) (hd7 : d≤7)
    (hErow : E=aligned D 0 1)
    (hFrow : F=window E 1 1 [(9+exitCarry E 1)%10] [J] []) :
    exitCarry F 0=0 := by
  have hV : bounded V := fun x hx => hD x (by rw [hDsplit]; exact List.mem_append_left [d] hx)
  let cD := exitCarry V 0
  have hcD : cD≤1 := exit_bound V 0 (by decide) hV
  let P := aligned V 0 ((d+1)/10)
  let p := (d+cD)%10+(d+1)%10
  have hEsplit : E=P++[p] := by
    rw [hErow,hDsplit,aligned_last_one]
  have hP : bounded P := fun x hx => hE x (by rw [hEsplit]; exact List.mem_append_left [p] hx)
  let cE := exitCarry P 1
  have hcE : cE≤1 := exit_bound P 1 (by decide) hP
  have hp := two_digits_range d cD hd5 hd7 hcD
  have hEone : exitCarry E 1=1 := by
    simpa only [hEsplit,exit_append,exitCarry] using large_carry_one p cE hp.1 hp.2 hcE
  let Q := window P 1 ((p+1)/10) [(p+exitCarry P 1)%10] [J] []
  have hFsplit : F=Q++[(p+1)%10] := by
    rw [hFrow,hEone,hEsplit,padded_window_append]
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add,Q]
  have hQ : bounded Q := fun x hx => hF x (by
    rw [hFsplit]
    exact List.mem_append_left [(p+1)%10] hx)
  have hcQ : exitCarry Q 0≤1 := exit_bound Q 0 (by decide) hQ
  rw [hFsplit,exit_append]
  exact small_exit ((p+1)%10) (exitCarry Q 0) (last_digit_small p hp.1 hp.2) hcQ

private theorem terminal_range (s c d : Nat)
    (hs : s=12 ∨ s=16) (hc : c≤1) (hd : d≤1) :
    let u := (s+1)%10
    let a := (u+c)%10+u%10
    5≤(a+d)/10+a%10 ∧ (a+d)/10+a%10≤7 := by
  have hc' : c=0 ∨ c=1 := by omega
  have hd' : d=0 ∨ d=1 := by omega
  rcases hs with rfl|rfl <;> rcases hc' with rfl|rfl <;>
    rcases hd' with rfl|rfl <;> decide

private theorem forbidden_tail
    (T S U K D E F : List Nat) (s J : Nat)
    (hs : s=12 ∨ s=16) (hSsplit : S=T++[s])
    (hU : bounded U) (hK : bounded K) (hD : bounded D)
    (hE : bounded E) (hF : bounded F)
    (hUrow : U=window S 1 1 [0] [J] [])
    (hKrow : K=aligned U 0 0)
    (hDrow : D=window K 1 0 [exitCarry K 1] [J] [])
    (hErow : E=aligned D 0 1)
    (hFrow : F=window E 1 1 [(9+exitCarry E 1)%10] [J] [])
    (hFone : exitCarry F 0=1) : False := by
  let U0 := window T 1 ((s+1)/10) [(s+exitCarry T 1)%10] [J] []
  let u := (s+1)%10
  have hUsplit : U=U0++[u] := by
    rw [hUrow,hSsplit,padded_window_append]
    simp only [Nat.zero_add,U0,u]
  have hU0 : bounded U0 := fun x hx => hU x (by
    rw [hUsplit]
    exact List.mem_append_left [u] hx)
  let cU := exitCarry U0 0
  have hcU : cU≤1 := exit_bound U0 0 (by decide) hU0
  let K0 := aligned U0 0 (u/10)
  let a := (u+cU)%10+u%10
  have hKsplit : K=K0++[a] := by
    rw [hKrow,hUsplit,aligned_last]
  have hK0 : bounded K0 := fun x hx => hK x (by
    rw [hKsplit]
    exact List.mem_append_left [a] hx)
  let cK := exitCarry K0 1
  have hcK : cK≤1 := exit_bound K0 1 (by decide) hK0
  have hKcarry : exitCarry K 1=(a+cK)/10 := by
    simp only [hKsplit,exit_append,exitCarry]
  let V := window K0 1 (a/10) [(a+exitCarry K0 1)%10] [J] []
  let d := (a+cK)/10+a%10
  have hDsplit : D=V++[d] := by
    rw [hDrow,hKcarry,hKsplit,padded_window_append]
    simp only [Nat.add_zero,V,d,cK]
  have hd := terminal_range s cU cK hs hcU hcK
  have hz := five_to_seven_inner_window_exit_zero D E F V d J hD hE hF hDsplit
    hd.1 hd.2 hErow hFrow
  exact (by decide : (0:Nat)≠1) (hz.symm.trans hFone)

private theorem source_last_range (s c : Nat) (hs : s≤18) (hc : c≤1)
    (hone : (s+c)/10=1) : 9≤s ∧ s≤18 := by omega

private theorem source_options (s : Nat) (hs9 : 9≤s) (hs18 : s≤18)
    (h12 : s≠12) (h16 : s≠16) :
    s=9 ∨ s=10 ∨ s=11 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=17 ∨ s=18 := by omega

theorem nine_inner_opening_predecessors
    (S U K D E F : List Nat) (J : Nat)
    (hS : bounded S) (hU : bounded U) (hK : bounded K) (hD : bounded D)
    (hE : bounded E) (hF : bounded F) (hSone : exitCarry S 1=1)
    (hUrow : U=window S 1 1 [0] [J] [])
    (hKrow : K=aligned U 0 0)
    (hDrow : D=window K 1 0 [exitCarry K 1] [J] [])
    (hDzero : exitCarry D 0=0)
    (hErow : E=aligned D 0 1)
    (hFrow : F=window E 1 1 [(9+exitCarry E 1)%10] [J] [])
    (hFone : exitCarry F 0=1) (hJ : J=9) :
    ∃ T : List Nat, ∃ s : Nat, S=T++[s] ∧
      (s=9 ∨ s=10 ∨ s=11 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=17 ∨ s=18) := by
  have hSne : S≠[] := by
    intro hn
    have hUeq : U=[9] := by
      simp only [hUrow,hn,hJ,window,digits,List.reverse_nil,List.nil_append,
        List.append_nil,List.zipWith_cons_cons,List.zipWith_nil_left,Nat.zero_add,Nat.add_zero]
    have hKeq : K=[18] := by
      simp [hKrow,hUeq,NeutralRunInverse.aligned,digits]
    have hDeq : D=[18,9] := by
      simp [hDrow,hKeq,hJ,window,digits,exitCarry]
    have hbad : (1:Nat)=0 := by simpa [hDeq,exitCarry] using hDzero
    exact (by decide : (1:Nat)≠0) hbad
  rcases List.eq_nil_or_concat S with hn|⟨T,s,hSsplit⟩
  · exact False.elim (hSne hn)
  rw [List.concat_eq_append] at hSsplit
  have hT : bounded T := fun x hx => hS x (by rw [hSsplit]; exact List.mem_append_left [s] hx)
  have hs18 : s≤18 := hS s (by rw [hSsplit]; simp)
  have hcT : exitCarry T 1≤1 := exit_bound T 1 (by decide) hT
  have hone : (s+exitCarry T 1)/10=1 := by
    simpa only [hSsplit,exit_append,exitCarry] using hSone
  have hr := source_last_range s (exitCarry T 1) hs18 hcT hone
  have h12 : s≠12 := by
    intro he
    exact forbidden_tail T S U K D E F s J (Or.inl he) hSsplit
      hU hK hD hE hF hUrow hKrow hDrow hErow hFrow hFone
  have h16 : s≠16 := by
    intro he
    exact forbidden_tail T S U K D E F s J (Or.inr he) hSsplit
      hU hK hD hE hF hUrow hKrow hDrow hErow hFrow hFone
  exact ⟨T,s,hSsplit,source_options s hr.1 hr.2 h12 h16⟩

#print axioms five_to_seven_inner_window_exit_zero
#print axioms nine_inner_opening_predecessors
end NeutralNineCap.EightBulkNineInnerOpeningAlphabet
