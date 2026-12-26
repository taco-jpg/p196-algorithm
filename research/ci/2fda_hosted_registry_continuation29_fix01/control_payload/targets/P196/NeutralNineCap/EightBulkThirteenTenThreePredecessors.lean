import Lean.PrivateName
import P196.NeutralNineCap.EightBulkThirteenTenOpening
import P196.NeutralNineCap.EightBulkFirstCropFive
import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! Source-only draft. Correlated predecessor restrictions in the a3/12
branch before the actual root suffix[13,10,1,4]. The opening transport
changes only its auxiliary row0; every later row is from the same return. -/
namespace NeutralNineCap.EightBulkThirteenTenThreePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkTenCorridorTransport
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem route_three (p : EightBulkFourThirteenArithmetic.Route)
    (ha : p.a=3 ∨ p.a=12) (hj : p.j=1) :
    p.s=7 ∧ p.b=6+p.c1 ∧ p.c1+p.c3=1 ∧
      p.w=5+p.c1 ∧ p.c5=0 := by
  have hc0 := p.c0_le
  have hc1 := p.c1_le
  have hc2 := p.c2_le
  have hc3 := p.c3_le
  have hc4 := p.c4_le
  have hs : p.s=7 := by
    rcases ha with ha|ha
    · have hq : (p.a+p.c0)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (p.a+p.j)%10=4 := by rw [ha,hj] <;> rfl
      have he := p.s_eq
      rw [hm,hj,hq] at he
      omega
    · have hq : (p.a+p.c0)/10=1 := by omega
      have hm : (p.a+p.j)%10=3 := by rw [ha,hj] <;> rfl
      have he := p.s_eq
      rw [hm,hj,hq] at he
      omega
  have ht : p.t=14+p.c1 := by have he:=p.t_eq; omega
  have hq : (p.t+p.c2)/10=1 := by omega
  have hm : (p.t+1)%10=5+p.c1 := by omega
  have hb : p.b=6+p.c1 := by have he:=p.b_eq; omega
  have hv : p.v=12+2*p.c1+p.c3 := by have he:=p.v_eq; omega
  have hqv : (p.v+p.c4)/10=1 := by omega
  have hmv : (p.v+1)%10=3+2*p.c1+p.c3 := by omega
  have hw : p.w=4+2*p.c1+p.c3 := by have he:=p.w_eq; omega
  have ho := (EightBulkFourThirteenArithmetic.route_options p).2.1
  rcases ho with h0|h1|h5|h6 <;> omega

private theorem first_pair (z a c : Nat) (hz : z≤18)
    (ha : a=3 ∨ a=12) (hc : c≤1) :
    evenTail [z,a,13,1,1,4] c 1 0=
      [(a+(z+c)/10)%10+(z+(a+1)/10)%10,7,5,2,5,5] := by
  have hq : (z+c)/10≤1 := by omega
  rcases ha with rfl|rfl
  · have hd : (3+(z+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (3+(z+c)/10)%10=3+(z+c)/10 := Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd,hm]
  · have hd : (12+(z+c)/10)/10=1 := by omega
    have hm : (12+(z+c)/10)%10=2+(z+c)/10 := by omega
    simp [evenTail,digits,exitCarry,hd,hm]

private theorem odd_one (L b c : Nat) (hb : b≤1)
    (hq : (L+c)/10=b) :
    oddTail [L,7,5,2,5] c 5=
      [(L+c)%10+L%10,14+b,10,4,10,10] := by
  have hd : (7+b)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (7+b)%10=7+b := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hd,hm] <;> omega

private theorem even_two (T b c : Nat) (hT : T≤18)
    (hb : b≤1) (hc : c≤1) :
    evenTail [T,14+b,10,4,10] c 1 0=
      [4+b+(T+c)/10+(T+1)%10,6+b,5,5,2] := by
  have hq : (T+c)/10≤1 := by omega
  have hd : (14+b+(T+c)/10)/10=1 := by omega
  have hm : (14+b+(T+c)/10)%10=4+b+(T+c)/10 := by omega
  have hdr : (14+b+1)/10=1 := by omega
  have hmr : (14+b+1)%10=5+b := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hdr,hmr] <;> omega

private theorem odd_three (U b c : Nat) (hb : b≤1)
    (hq : (U+c)/10=1-b) :
    oddTail [U,6+b,5,5] c 2=
      [(U+c)%10+U%10,13+b,10,10,4] := by
  have hlo : 6+b+(U+c)/10=7 := by omega
  have hdr : (6+b)/10=0 := Nat.div_eq_of_lt (by omega)
  have hmr : (6+b)%10=6+b := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hlo,hdr,hmr] <;> omega

private theorem even_four (N b c : Nat) (hN : N≤18)
    (hb : b≤1) (hc : c≤1) :
    evenTail [N,13+b,10,10] c 0 4=
      [3+b+(N+c)/10+(N+1)%10,5+b,2,5] := by
  have hq : (N+c)/10≤1 := by omega
  have hd : (13+b+(N+c)/10)/10=1 := by omega
  have hm : (13+b+(N+c)/10)%10=3+b+(N+c)/10 := by omega
  have hdr : (13+b+1)/10=1 := by omega
  have hmr : (13+b+1)%10=4+b := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hdr,hmr] <;> omega

private theorem odd_five (F b c : Nat) (hb : b≤1)
    (hreset : (F+c)/10=0) :
    oddTail [F,5+b,2] c 5=[2*F+c,10+2*b,4,10] := by
  have hFm : F%10=F := Nat.mod_eq_of_lt (by omega)
  have hcm : (F+c)%10=F+c := Nat.mod_eq_of_lt (by omega)
  have hd : (5+b)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+b)%10=5+b := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset,hFm,hcm,hd,hm] <;> omega

private theorem even_six (d b c : Nat) (hd : d≤18)
    (hb : b≤1) (hc : c≤1) :
    evenTail [d,10+2*b,4] c 1 0=
      [2*b+(d+c)/10+(d+1)%10,5+2*b,5] := by
  have hq : (d+c)/10≤1 := by omega
  have hdiv : (10+2*b+(d+c)/10)/10=1 := by omega
  have hmod : (10+2*b+(d+c)/10)%10=2*b+(d+c)/10 := by omega
  have hdr : (10+2*b)/10=1 := by omega
  have hmr : (10+2*b)%10=2*b := by omega
  simp [evenTail,digits,exitCarry,hdiv,hmod,hdr,hmr] <;> omega

private theorem crop_prefix_options (F b c e d g : Nat)
    (hc : c≤1) (he : e≤1) (hd : d≤18)
    (hdeq : d=2*F+c) (hgeq : g=2*b+(d+e)/10+(d+1)%10)
    (hg : (b=0 ∧ (g=2 ∨ g=4 ∨ g=6)) ∨ (b=1 ∧ (g=2 ∨ g=7))) :
    (b=0 ∧ (F=0 ∨ F=1 ∨ F=2 ∨ F=5 ∨ F=6 ∨ F=7)) ∨
    (b=1 ∧ (F=2 ∨ F=4 ∨ F=6)) := by
  by_cases hlo : d≤8
  · have hq : (d+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (d+1)%10=d+1 := Nat.mod_eq_of_lt (by omega)
    rcases hg with h0|h1 <;> omega
  · by_cases h9 : d=9
    · have hq : (d+e)/10=e := by omega
      have hm : (d+1)%10=0 := by omega
      rcases hg with h0|h1 <;> omega
    · have hq : (d+e)/10=1 := by omega
      have hm : (d+1)%10=d-9 := by omega
      rcases hg with h0|h1 <;> omega

private theorem root_inverse (z a c L b : Nat)
    (hz : z≤18) (ha : a=3 ∨ a=12) (hc : c≤1)
    (hL : L=(a+(z+c)/10)%10+(z+(a+1)/10)%10)
    (ho : (b=0 ∧ (L=2 ∨ L=3 ∨ L=7)) ∨ (b=1 ∧ (L=9 ∨ L=14))) :
    (b=0 ∧ (z=0 ∨ z=4 ∨ z=9 ∨ z=13)) ∨
    (b=1 ∧ (z=6 ∨ z=15)) := by
  rcases ha with ha|ha
  · have har : (a+1)/10=0 := by rw [ha] <;> rfl
    by_cases hlo : z≤8
    · have hq : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : z%10=z := Nat.mod_eq_of_lt (by omega)
      have hv : L=3+z := by
        rw [hq,har] at hL
        simpa only [ha,Nat.add_zero,Nat.reduceMod,hm] using hL
      rcases ho with h0|h1 <;> omega
    · by_cases h9 : z=9
      · have hq : (z+c)/10=c := by omega
        have hm : (a+c)%10=3+c := by omega
        have hv : L=12+c := by
          have he := hL
          simp only [hq,har,Nat.add_zero,hm,h9,Nat.reduceMod] at he
          omega
        rcases ho with h0|h1 <;> omega
      · have hq : (z+c)/10=1 := by omega
        have hm : z%10=z-10 := by omega
        have hv : L=z-6 := by
          have he := hL
          simp only [ha,hq,har,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,hm] at he
          omega
        rcases ho with h0|h1 <;> omega
  · have har : (a+1)/10=1 := by rw [ha] <;> rfl
    by_cases hlo : z≤8
    · have hq : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
      have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      have hv : L=3+z := by
        have he := hL
        simp only [ha,hq,har,Nat.add_zero,Nat.reduceMod,hm] at he
        omega
      rcases ho with h0|h1 <;> omega
    · by_cases h9 : z=9
      · have hq : (z+c)/10=c := by omega
        have hm : (a+c)%10=2+c := by omega
        have hv : L=2+c := by
          rw [hq,har,hm] at hL
          simpa only [h9,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] using hL
        rcases ho with h0|h1 <;> omega
      · have hq : (z+c)/10=1 := by omega
        have hm : (z+1)%10=z-9 := by omega
        have hv : L=z-6 := by
          have he := hL
          simp only [ha,hq,har,Nat.reduceAdd,Nat.reduceMod,hm] at he
          omega
        rcases ho with h0|h1 <;> omega

private theorem selection_binary (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by
  omega

private theorem selection_complement (b c : Nat) (hs : b+c=1) : c=1-b := by
  omega

private theorem selection_time_guard (t : Nat) (ht : t≤12) : t<19 := by
  omega

private theorem selection_reset_double (x c y : Nat)
    (hq : (x+c)/10=0) (he : y=(x+c)%10+x%10) : y=2*x+c := by
  have hxc : x+c<10 := by omega
  have hx : x<10 := by omega
  have hm : (x+c)%10=x+c := Nat.mod_eq_of_lt hxc
  have hm' : x%10=x := Nat.mod_eq_of_lt hx
  rw [hm,hm'] at he
  omega

private theorem selection_quotient_one_lower (x c : Nat)
    (hc : c≤1) (hq : (x+c)/10=1) : 9≤x := by
  omega

private theorem selection_phase2_zero_upper (T c U : Nat)
    (hT : T≤18) (hc : c≤1)
    (he : U=4+(T+c)/10+(T+1)%10) : U≤14 := by
  have hq : (T+c)/10≤1 := by omega
  have hr : (T+1)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem selection_odd_one_upper (U c N : Nat)
    (hlo : 9≤U) (hhi : U≤14) (hc : c≤1)
    (hq : (U+c)/10=1) (he : N=(U+c)%10+U%10) : N≤9 := by
  by_cases h9 : U=9
  · have hc1 : c=1 := by omega
    have hm : (U+c)%10=0 := by rw [h9,hc1]
    have hm' : U%10=9 := by rw [h9]
    omega
  · have hm : (U+c)%10=U+c-10 := by omega
    have hm' : U%10=U-10 := by omega
    omega

private theorem selection_phase4_zero_options (N c F : Nat)
    (he : F=3+(N+c)/10+(N+1)%10)
    (ho : F=0 ∨ F=1 ∨ F=2 ∨ F=5 ∨ F=6 ∨ F=7) :
    F=5 ∨ F=6 ∨ F=7 := by
  omega

private theorem selection_phase4_zero_inverse (N c F : Nat)
    (hN : N≤9) (hc : c≤1)
    (he : F=3+(N+c)/10+(N+1)%10) (ho : F=5 ∨ F=6 ∨ F=7) :
    N=1 ∨ N=2 ∨ N=3 := by
  by_cases h9 : N=9
  · have hq : (N+c)/10=c := by omega
    have hm : (N+1)%10=0 := by omega
    omega
  · have hq : (N+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (N+1)%10=N+1 := Nat.mod_eq_of_lt (by omega)
    omega

private theorem selection_odd_one_inverse (U c N : Nat)
    (hlo : 9≤U) (hhi : U≤14) (hc : c≤1)
    (hq : (U+c)/10=1) (he : N=(U+c)%10+U%10)
    (ho : N=1 ∨ N=2 ∨ N=3) : U=10 ∨ U=11 := by
  by_cases h9 : U=9
  · have hc1 : c=1 := by omega
    have hm : (U+c)%10=0 := by rw [h9,hc1]
    have hm' : U%10=9 := by rw [h9]
    omega
  · have hm : (U+c)%10=U+c-10 := by omega
    have hm' : U%10=U-10 := by omega
    omega

private theorem selection_phase2_zero_inverse (T c U : Nat)
    (hT : T≤18) (hc : c≤1)
    (he : U=4+(T+c)/10+(T+1)%10) (ho : U=10 ∨ U=11) :
    T=5 ∨ T=6 ∨ T=14 ∨ T=15 := by
  by_cases hlo : T≤8
  · have hq : (T+c)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : T=9
    · have hq : (T+c)/10=c := by omega
      have hm : (T+1)%10=0 := by omega
      omega
    · have hq : (T+c)/10=1 := by omega
      have hm : (T+1)%10=T-9 := by omega
      omega

private theorem selection_zero_root (L c T : Nat)
    (hc : c≤1) (he : T=2*L+c)
    (ho : T=5 ∨ T=6 ∨ T=14 ∨ T=15) : L=2 ∨ L=3 ∨ L=7 := by
  omega

private theorem selection_phase2_one_lower (T c U : Nat)
    (he : U=5+(T+c)/10+(T+1)%10) : 5≤U := by
  omega

private theorem selection_double_lower (U c N : Nat)
    (hu : 5≤U) (he : N=2*U+c) : 10≤N := by
  omega

private theorem selection_phase4_one_inverse (N c F : Nat)
    (hlo : 10≤N) (hhi : N≤18) (hc : c≤1)
    (he : F=4+(N+c)/10+(N+1)%10) (ho : F=2 ∨ F=4 ∨ F=6) :
    N=10 := by
  have hq : (N+c)/10=1 := by omega
  have hm : (N+1)%10=N-9 := by omega
  omega

private theorem selection_double_ten (U c N : Nat)
    (hu : 5≤U) (hn : N=10) (he : N=2*U+c) : U=5 := by
  omega

private theorem selection_phase2_one_inverse (T c U : Nat)
    (hT : T≤18) (hc : c≤1)
    (hu : U=5) (he : U=5+(T+c)/10+(T+1)%10) : T=9 := by
  by_cases hlo : T≤8
  · have hm : (T+1)%10=T+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · by_cases h9 : T=9
    · exact h9
    · have hq : (T+c)/10=1 := by omega
      omega

private theorem selection_one_root (L c T : Nat)
    (_hL : L≤18) (hc : c≤1) (hq : (L+c)/10=1)
    (ht : T=9) (he : T=(L+c)%10+L%10) : L=9 ∨ L=14 := by
  have hlo : 9≤L := by omega
  by_cases h9 : L=9
  · exact Or.inl h9
  · have hm : (L+c)%10=L+c-10 := by omega
    have hm' : L%10=L-10 := by omega
    exact Or.inr (by omega)

private theorem prefix_selection (L T U N F b c1 c2 c3 c4 : Nat)
    (hL : L≤18) (hT : T≤18) (hN : N≤18)
    (hc1 : c1≤1) (hc2 : c2≤1) (hc3 : c3≤1) (hc4 : c4≤1)
    (hLq : (L+c1)/10=b)
    (hTeq : T=(L+c1)%10+L%10)
    (hUeq : U=4+b+(T+c2)/10+(T+1)%10)
    (hUq : (U+c3)/10=1-b)
    (hNeq : N=(U+c3)%10+U%10)
    (hFeq : F=3+b+(N+c4)/10+(N+1)%10)
    (ho : (b=0 ∧ (F=0 ∨ F=1 ∨ F=2 ∨ F=5 ∨ F=6 ∨ F=7)) ∨
      (b=1 ∧ (F=2 ∨ F=4 ∨ F=6))) :
    (b=0 ∧ (L=2 ∨ L=3 ∨ L=7)) ∨ (b=1 ∧ (L=9 ∨ L=14)) := by
  rcases ho with ⟨rfl,hF⟩|⟨rfl,hF⟩
  · have hTlinear := selection_reset_double L c1 T hLq hTeq
    have hUlo := selection_quotient_one_lower U c3 hc3 hUq
    have hUhi := selection_phase2_zero_upper T c2 U hT hc2 hUeq
    have hNhi := selection_odd_one_upper U c3 N hUlo hUhi hc3 hUq hNeq
    have hFsel := selection_phase4_zero_options N c4 F hFeq hF
    have hNsel := selection_phase4_zero_inverse N c4 F hNhi hc4 hFeq hFsel
    have hUsel := selection_odd_one_inverse U c3 N hUlo hUhi hc3 hUq hNeq hNsel
    have hTsel := selection_phase2_zero_inverse T c2 U hT hc2 hUeq hUsel
    exact Or.inl ⟨rfl,selection_zero_root L c1 T hc1 hTlinear hTsel⟩
  · have hUlo := selection_phase2_one_lower T c2 U hUeq
    have hNlinear := selection_reset_double U c3 N hUq hNeq
    have hNlo := selection_double_lower U c3 N hUlo hNlinear
    have hNten := selection_phase4_one_inverse N c4 F hNlo hN hc4 hFeq hF
    have hUfive := selection_double_ten U c3 N hUlo hNten hNlinear
    have hTnine := selection_phase2_one_inverse T c2 U hT hc2 hUfive hUeq
    exact Or.inr ⟨rfl,selection_one_root L c1 T hL hc1 hLq hTnine hTeq⟩

private theorem phase5_previous_options (r : Nat) (R : Nat → List Nat)
    (P : List Nat) (F b : Nat) (hb : b≤1)
    (hroot : wordAt r 5++R 5=P++[F,5+b,2])
    (hreset : exitCarry (P++[F]) (lowInAt r 5)=0)
    (hsteps : ∀ t, 5≤t → t≤12 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    (b=0 ∧ (F=0 ∨ F=1 ∨ F=2 ∨ F=5 ∨ F=6 ∨ F=7)) ∨
    (b=1 ∧ (F=2 ∨ F=4 ∨ F=6)) := by
  have e5 := hsteps 5 (by decide) (by decide)
  have e6 := hsteps 6 (by decide) (by decide)
  have e7 := hsteps 7 (by decide) (by decide)
  have e8 := hsteps 8 (by decide) (by decide)
  have e9 := hsteps 9 (by decide) (by decide)
  have e10 := hsteps 10 (by decide) (by decide)
  have e11 := hsteps 11 (by decide) (by decide)
  have e12 := hsteps 12 (by decide) (by decide)
  let c := exitCarry P (lowInAt r 5)
  have hc : c≤1 := exit_bound P (lowInAt r 5) (lowInAt_le r 5) (by
    intro z hz
    apply e5.1 z
    rw [hroot]
    exact List.mem_append_left _ hz)
  have hq : (F+c)/10=0 := by
    simpa only [exit_append,exitCarry] using hreset
  let d := 2*F+c
  obtain ⟨P6,hw5⟩ := odd_window_split P [F,5+b,2] (lowInAt r 5) 5
  have h6 : wordAt r 6++R 6=P6++[d,10+2*b,4] := by
    have he := hw5.symm.trans (by
      simpa only [hroot] using existingCorridorRefinementWindow5 r _ _ e5)
    change P6++oddTail [F,5+b,2] c 5=(wordAt r 6++R 6)++[10] at he
    rw [odd_five F b c hb hq] at he
    have hh : (P6++[d,10+2*b,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hd : d≤18 := e6.1 d (by rw [h6]; simp)
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro z hz
    apply e6.1 z
    rw [h6]
    exact List.mem_append_left _ hz)
  let g := 2*b+(d+e)/10+(d+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [10+2*b,4] d (lowInAt r 6) 1 0 (highAAt r 6)
  have h7 : wordAt r 7++R 7=P7++[g,5+2*b] := by
    have hx := hw6.symm.trans (by
      simpa only [h6,Nat.zero_add] using existingCorridorRefinementWindow6 r _ _ e6)
    change P7++evenTail [d,10+2*b,4] e 1 0=(wordAt r 7++R 7)++[5] at hx
    rw [even_six d b e hd hb he] at hx
    have hh : (P7++[g,5+2*b])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [g,List.append_assoc,List.cons_append,List.nil_append] using hx
    exact (List.append_cancel_right hh).symm
  have hg : (b=0 ∧ (g=2 ∨ g=4 ∨ g=6)) ∨ (b=1 ∧ (g=2 ∨ g=7)) := by
    have hb01 : b=0 ∨ b=1 := selection_binary b hb
    rcases hb01 with h0|h1
    · have hs : wordAt r 7++R 7=(P7++[g])++[5] := by
        simpa only [h0,Nat.mul_zero,Nat.add_zero,List.append_assoc,List.singleton_append] using h7
      obtain ⟨Q,a,_P8,_P9,_P10,_z,_u,ha,ho,_⟩ :=
        EightBulkFirstCropFive.first_crop_five_extension r
          (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (P7++[g])
          hs e7 e8 e9 e10 e11 e12
      have heq : Q++[a]=P7++[g] := by
        have hh : (Q++[a])++[5]=(P7++[g])++[5] := by
          simpa only [List.append_assoc,List.singleton_append] using ha.symm.trans hs
        exact List.append_cancel_right hh
      have hag : a=g := by
        simpa only [List.getLastD_concat] using congrArg (fun Z : List Nat => Z.getLastD 0) heq
      have hgopts : g=2 ∨ g=4 ∨ g=6 := by
        rcases ho with h2|h4|h6
        · exact Or.inl (hag.symm.trans h2.1)
        · exact Or.inr (Or.inl (hag.symm.trans h4.1))
        · exact Or.inr (Or.inr (hag.symm.trans h6.1))
      exact Or.inl ⟨h0,hgopts⟩
    · have hs : wordAt r 7++R 7=(P7++[g])++[7] := by
        simpa only [h1,Nat.mul_one,Nat.reduceAdd,List.append_assoc,List.singleton_append] using h7
      obtain ⟨Q,a,_P8,_P9,_P10,ha,ho,_⟩ :=
        EightBulkCorridorAdvance.first_crop_seven_extension r
          (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (P7++[g])
          hs e7 e8 e9 e10 e11 e12
      have heq : Q++[a]=P7++[g] := by
        have hh : (Q++[a])++[7]=(P7++[g])++[7] := by
          simpa only [List.append_assoc,List.singleton_append] using ha.symm.trans hs
        exact List.append_cancel_right hh
      have hag : a=g := by
        simpa only [List.getLastD_concat] using congrArg (fun Z : List Nat => Z.getLastD 0) heq
      have hgopts : g=2 ∨ g=7 := by
        rcases ho with h2|h7
        · exact Or.inl (hag.symm.trans h2.1)
        · exact Or.inr (hag.symm.trans h7.1)
      exact Or.inr ⟨h1,hgopts⟩
  exact crop_prefix_options F b c e d g hc he hd rfl rfl hg

/-- For a3/12, the two actual opening carry branches retain different
predecessor restrictions. Every displayed positive row is from the
original return; the auxiliary opening row is used only by transport. -/
theorem returning_full_three_twelve_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat) (ha : a=3 ∨ a=12)
    (hroot : word 0++R 0=P++[z,a,13,10,1,4]) :
    ∃ b, b≤1 ∧ ∃ P1 P3 P5,
      word 1++R 1=P1++[7,5,2,5] ∧ exitCarry P1 0=b ∧
      word 3++R 3=P3++[6+b,5,5] ∧ exitCarry P3 0=1-b ∧
      word 5++R 5=P5++[5+b,2] ∧ exitCarry P5 0=0 ∧
      ((b=0 ∧ (z=0 ∨ z=4 ∨ z=9 ∨ z=13)) ∨
       (b=1 ∧ (z=6 ∨ z=15))) := by
  have hs : word 0++R 0=(P++[z])++[a,13,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨p,hpa,hpj,_hpc0,P1,P3,_P4,P5,_P7,
      hp1,hpc1,hp3,hpc3,_hp4,hp5,hpc5,_hp7,_hpc7⟩ :=
    EightBulkThirteenTenOpening.returning_full_thirteen_ten_route
      k R hk h (P++[z]) a hs
  have hap : p.a=3 ∨ p.a=12 := by simpa only [hpa] using ha
  obtain ⟨hps,hpb,hpsum,hpw,hpc50⟩ := route_three p hap hpj
  let b := p.c1
  have hb : b≤1 := p.c1_le
  have hpc3value : p.c3=1-b := selection_complement p.c1 p.c3 hpsum
  have hs1 : word 1++R 1=P1++[7,5,2,5] := by
    simpa only [hps] using hp1
  have hcP1 : exitCarry P1 0=b := hpc1
  have hs3 : word 3++R 3=P3++[6+b,5,5] := by
    simpa only [hpb] using hp3
  have hcP3 : exitCarry P3 0=1-b := hpc3.trans hpc3value
  have hs5 : word 5++R 5=P5++[5+b,2] := by
    simpa only [hpw] using hp5
  have hcP5 : exitCarry P5 0=0 := hpc5.trans hpc50
  let A : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hA : OpeningWindows A C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hactual13 : A 0=(P++[z,a])++[13,10,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  let X : Nat → List Nat := fun t =>
    if t=0 then P++[z,a,13,1,1,4] else A t
  have hW : OpeningWindows X C (fun _ => 9) := by
    have ht := tenCorridorOpeningTransport A C (fun _ => 9) hA
      (P++[z,a]) 13 (by decide) hactual13
    simpa only [X,List.append_assoc,List.cons_append,List.nil_append] using ht
  have bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro v hv
      apply hW.source_bounded t ht v
      rw [hX]
      exact List.mem_append_left _ hv)
  have h0 : X 0=P++[z,a,13,1,1,4] := rfl
  have hz : z≤18 := hW.source_bounded 0 (by decide) z (by rw [h0]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := bound 0 (by decide) P _ h0
  let L := (a+(z+c0)/10)%10+(z+(a+1)/10)%10
  obtain ⟨Q1,hw0⟩ := even_window_split P [a,13,1,1,4] z (C 0) 1 0 9
  have h1 : X 1=Q1++[L,7,5,2,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q1++evenTail [z,a,13,1,1,4] c0 1 0=X 1++[5] at he
    rw [first_pair z a c0 hz ha hc0] at he
    have hh : (Q1++[L,7,5,2,5])++[5]=X 1++[5] := by
      simpa only [L,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hL : L≤18 := hW.source_bounded 1 (by decide) L (by rw [h1]; simp)
  have hpref1 : P1=Q1++[L] := by
    have hh : P1++[7,5,2,5]=(Q1++[L])++[7,5,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs1.symm.trans h1
    exact List.append_cancel_right hh
  let c1 := exitCarry Q1 (C 1)
  have hc1 : c1≤1 := bound 1 (by decide) Q1 _ h1
  have hLq : (L+c1)/10=b := by
    have ht := hcP1
    rw [hpref1,exit_append] at ht
    exact ht
  let T := (L+c1)%10+L%10
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [L,7,5,2,5] (C 1) 5
  have h2 : X 2=Q2++[T,14+b,10,4,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change Q2++oddTail [L,7,5,2,5] c1 5=X 2++[10] at he
    rw [odd_one L b c1 hb hLq] at he
    have hh : (Q2++[T,14+b,10,4,10])++[10]=X 2++[10] := by
      simpa only [T,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hT : T≤18 := hW.source_bounded 2 (by decide) T (by rw [h2]; simp)
  let c2 := exitCarry Q2 (C 2)
  have hc2 : c2≤1 := bound 2 (by decide) Q2 _ h2
  let U := 4+b+(T+c2)/10+(T+1)%10
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [14+b,10,4,10] T (C 2) 1 0 9
  have h3 : X 3=Q3++[U,6+b,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [T,14+b,10,4,10] c2 1 0=X 3++[2] at he
    rw [even_two T b c2 hT hb hc2] at he
    have hh : (Q3++[U,6+b,5,5])++[2]=X 3++[2] := by
      simpa only [U,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref3 : P3=Q3++[U] := by
    have hh : P3++[6+b,5,5]=(Q3++[U])++[6+b,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hs3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry Q3 (C 3)
  have hc3 : c3≤1 := bound 3 (by decide) Q3 _ h3
  have hUq : (U+c3)/10=1-b := by
    have ht := hcP3
    rw [hpref3,exit_append] at ht
    exact ht
  let N := (U+c3)%10+U%10
  obtain ⟨Q4,hw3⟩ := odd_window_split Q3 [U,6+b,5,5] (C 3) 2
  have h4 : X 4=Q4++[N,13+b,10,10] := by
    have he := hw3.symm.trans (by simpa only [h3] using hW.window3)
    change Q4++oddTail [U,6+b,5,5] c3 2=X 4++[4] at he
    rw [odd_three U b c3 hb hUq] at he
    have hh : (Q4++[N,13+b,10,10])++[4]=X 4++[4] := by
      simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hN : N≤18 := hW.source_bounded 4 (by decide) N (by rw [h4]; simp)
  let c4 := exitCarry Q4 (C 4)
  have hc4 : c4≤1 := bound 4 (by decide) Q4 _ h4
  let F := 3+b+(N+c4)/10+(N+1)%10
  obtain ⟨Q5,hw4⟩ := even_window_split Q4 [13+b,10,10] N (C 4) 0 4 9
  have h5 : X 5=Q5++[F,5+b,2] := by
    have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
    change Q5++evenTail [N,13+b,10,10] c4 0 4=X 5++[5] at he
    rw [even_four N b c4 hN hb hc4] at he
    have hh : (Q5++[F,5+b,2])++[5]=X 5++[5] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hpref5 : P5=Q5++[F] := by
    have hh : P5++[5+b,2]=(Q5++[F])++[5+b,2] := by
      simpa only [List.append_assoc,List.singleton_append] using hs5.symm.trans h5
    exact List.append_cancel_right hh
  have hsource5 : wordAt 0 5++R 5=Q5++[F,5+b,2] := h5
  have hreset5 : exitCarry (Q5++[F]) (lowInAt 0 5)=0 := by
    change exitCarry (Q5++[F]) 0=0
    simpa only [hpref5] using hcP5
  have hsteps : ∀ t, 5≤t → t≤12 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t _htlo hthi
    simpa only [wordAt_time,right_frame_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (selection_time_guard t hthi))
  have hFopts := phase5_previous_options 0 R Q5 F b hb hsource5 hreset5 hsteps
  have hLopts := prefix_selection L T U N F b c1 c2 c3 c4
    hL hT hN hc1 hc2 hc3 hc4 hLq rfl rfl hUq rfl rfl hFopts
  have hzopts := root_inverse z a c0 L b hz ha hc0 rfl hLopts
  exact ⟨b,hb,P1,P3,P5,hs1,hcP1,hs3,hcP3,hs5,hcP5,hzopts⟩

theorem returning_cap_three_twelve_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (z a : Nat) (ha : a=3 ∨ a=12)
    (hroot : R 0=P++[z,a,13,10,1,4]) :
    ∃ b, b≤1 ∧ ∃ P1 P3 P5,
      word 1++R 1=P1++[7,5,2,5] ∧ exitCarry P1 0=b ∧
      word 3++R 3=P3++[6+b,5,5] ∧ exitCarry P3 0=1-b ∧
      word 5++R 5=P5++[5+b,2] ∧ exitCarry P5 0=0 ∧
      ((b=0 ∧ (z=0 ∨ z=4 ∨ z=9 ∨ z=13)) ∨
       (b=1 ∧ (z=6 ∨ z=15))) := by
  apply returning_full_three_twelve_predecessors k R hk h (word 0++P) z a ha
  simp only [hroot,List.append_assoc]

#print axioms returning_full_three_twelve_predecessors
#print axioms returning_cap_three_twelve_predecessors
end NeutralNineCap.EightBulkThirteenTenThreePredecessors
