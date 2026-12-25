import P196.N228ClosingPrefix85.Phase53HeadLowerBound

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem phase52_nine_head_choices (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (hhead : (a+1)%10+(2+(a+r)/10)=9) : a=6 ∨ a=15 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  have hdl := Nat.mod_add_div (a+1) 10
  have hdh := Nat.mod_add_div (a+r) 10
  rcases hl with hl0|hl0 <;> rcases hh with hh0|hh0
  all_goals
    rw [hl0] at hdl
    rw [hh0] at hdh hhead
    omega

private theorem phase52_no_singleton_nine (A : List Nat)
    (h52 : Accept closing52 A [9]) : False := by
  obtain ⟨a,rfl⟩ : ∃ a, A=[a] := by
    have hn := accepted_length closing52 A [9] (by decide) h52
    cases A with
    | nil => simp at hn
    | cons a F =>
      cases F with
      | nil => exact ⟨a,rfl⟩
      | cons b G => simp at hn
  have ha : a≤18 := h52.1 a (by simp)
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : a/10=0 ∨ a/10=1 := by omega
  have hw0 := h52.2.2.1
  have hw :
      [(a+1)%10+(2+a/10),(4+(a+1)/10)+a%10]=[9,5] := by
    rcases hl with hl0|hl0 <;> rcases hh with hh0|hh0
    all_goals simpa [frameWindow,closing52,window,digits,exitCarry,hl0,hh0]
      using hw0
  simp only [List.cons.injEq] at hw
  have hc : a=6 ∨ a=15 :=
    phase52_nine_head_choices a 0 ha (by decide) (by simpa using hw.1)
  rcases hc with rfl|rfl <;> simp at hw

private theorem phase52_nine_five_scalar (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+(2+(a+(b+k)/10)/10)=9)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=5) :
    a=15 ∧ b=9 ∧ k=0 := by
  have hr : (b+k)/10≤1 := by omega
  have hc := phase52_nine_head_choices a ((b+k)/10) ha hr h0
  rcases hc with rfl|rfl
  · have hlt : 6+(b+k)/10<10 := by omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    omega
  · have hrem : (15+(b+k)/10)%10=5+(b+k)/10 := by omega
    rw [hrem] at h1
    have hr0 : (b+k)/10=0 := by omega
    have hb0 : (b+1)%10=0 := by omega
    have hb9 : b=9 := by omega
    exact ⟨rfl,hb9,by omega⟩

/-- A complete phase52 target beginning9,5 forces its actual source to
begin15,9 and fixes the actual reverse exit of the remaining source to0. -/
theorem phase52_prefix95_source (A G : List Nat)
    (h52 : Accept closing52 A (9::5::G)) :
    ∃ H, A=15::9::H ∧ exitCarry H.reverse 0=0 := by
  obtain ⟨a,b,H,rfl⟩ : ∃ a b H, A=a::b::H := by
    have hn := accepted_length closing52 A (9::5::G) (by decide) h52
    cases A with
    | nil => simp at hn
    | cons a A =>
      cases A with
      | nil => simp at hn
      | cons b H => exact ⟨a,b,H,rfl⟩
  have ha : a≤18 := h52.1 a (by simp)
  have hb : b≤18 := h52.1 b (by simp)
  have bH : bounded H := fun z hz => h52.1 z (by simp [hz])
  have hk : exitCarry H.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (by simpa using bH)
  have hr : (b+exitCarry H.reverse 0)/10≤1 := by omega
  have he : (a+(b+exitCarry H.reverse 0)/10)/10=0 ∨
      (a+(b+exitCarry H.reverse 0)/10)/10=1 := by omega
  have hp := take_window_prefix closing52 [a,b] H
  have hw := h52.2.2.1
  change frameWindow closing52 ([a,b]++H)=[]++(9::5::G)++[5] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing52 [a,b] (exitCarry H.reverse 0)=[9,5] := by
    simpa [closing52] using hp.symm
  have hp1 :
      [(a+1)%10+(2+(a+(b+exitCarry H.reverse 0)/10)/10),
       (b+(a+1)/10)%10+(a+(b+exitCarry H.reverse 0)/10)%10]=[9,5] := by
    rcases he with he0|he0
    all_goals simpa [prefixFrame,closing52,digits,exitCarry,he0] using hp0
  simp only [List.cons.injEq] at hp1
  obtain ⟨ha15,hb9,hk0⟩ := phase52_nine_five_scalar a b
    (exitCarry H.reverse 0) ha hb hk hp1.1 hp1.2.1
  exact ⟨H,by simp [ha15,hb9],hk0⟩

/-- The head10 case retains both complete incoming edges. It forces the
next phase54 cell18; the one-cell and two-cell source cases are excluded
by the actual phase52 right border5. -/
theorem phases52_53_head10_forces18 (A P T : List Nat)
    (h52 : Accept closing52 A P)
    (h53 : Accept closing53 P (10::T)) : ∃ U, T=18::U := by
  obtain ⟨a,F,rfl⟩ : ∃ a F, P=a::F := by
    have hn := accepted_length closing53 P (10::T) (by decide) h53
    cases P with
    | nil => simp at hn
    | cons a F => exact ⟨a,F,rfl⟩
  have ha : a≤18 := h53.1 a (by simp)
  have bF : bounded F := fun z hz => h53.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (by simpa using bF)
  have hhi : exitCarry (a::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::F).reverse 0=0
    · exact hz
    · have hg := h53.2.1
      change (if exitCarry (a::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+exitCarry F.reverse 0)/10=0 := by
    simpa only [high_cons] using hhi
  have he : exitCarry (a::F) 0≤1 := exit_bound _ 0 (by decide) h53.1
  have heCases : exitCarry (a::F) 0=0 ∨ exitCarry (a::F) 0=1 := by omega
  have hw0 := h53.2.2.1
  have hw : window (a::F) 0 0 [5+exitCarry (a::F) 0] [] [5]=18::10::T := by
    rcases heCases with he0|he0
    all_goals simpa [frameWindow,closing53,he0] using hw0
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hcell : a%10+(a+exitCarry F.reverse 0)%10=18 := by
    simpa [aligned_cons] using congrArg (fun L : List Nat => L.headD 0) hw
  have ha9k0 : a=9 ∧ exitCarry F.reverse 0=0 := by
    have hlt : a+exitCarry F.reverse 0<10 := by omega
    have halt : a<10 := by omega
    rw [Nat.mod_eq_of_lt halt,Nat.mod_eq_of_lt hlt] at hcell
    omega
  obtain ⟨rfl,hk0⟩ := ha9k0
  have hdrop := congrArg (List.drop 1) hw
  have htail : aligned F 0 0++[5+exitCarry F 0+5]=10::T := by
    simpa only [aligned_cons,List.cons_append,List.drop_succ_cons,
      List.drop_zero,exitCarry,Nat.add_zero,Nat.reduceDiv] using hdrop
  cases F with
  | nil =>
    exact False.elim (phase52_no_singleton_nine A h52)
  | cons c G =>
    have bG : bounded G := fun z hz => h53.1 z (by simp [hz])
    have hkG : exitCarry G.reverse 0≤1 :=
      exit_bound _ 0 (by decide) (by simpa using bG)
    have hq0 : (c+exitCarry G.reverse 0)/10=0 := by
      simpa only [high_cons] using hk0
    have hlt : c+exitCarry G.reverse 0<10 := by omega
    have hcLt : c<10 := by omega
    have hnext : c%10+(c+exitCarry G.reverse 0)%10=10 := by
      simpa [aligned_cons] using congrArg (fun L : List Nat => L.headD 0) htail
    rw [Nat.mod_eq_of_lt hcLt,Nat.mod_eq_of_lt hlt] at hnext
    have hc5k0 : c=5 ∧ exitCarry G.reverse 0=0 := by omega
    obtain ⟨rfl,hG0⟩ := hc5k0
    obtain ⟨H,rfl,hH0⟩ := phase52_prefix95_source A G h52
    have hGne : G≠[] := by
      intro hG
      subst G
      have hn := accepted_length closing52 (15::9::H) [9,5] (by decide) h52
      cases H with
      | nil =>
        have hw := h52.2.2.1
        simp [frameWindow,closing52,window,digits,exitCarry] at hw
      | cons d J =>
        simp only [List.length_cons,List.length_nil] at hn
        omega
    obtain ⟨g,E,rfl⟩ : ∃ g E, G=g::E := by
      cases G with
      | nil => exact False.elim (hGne rfl)
      | cons g E => exact ⟨g,E,rfl⟩
    obtain ⟨d,J,rfl⟩ : ∃ d J, H=d::J := by
      have hn := accepted_length closing52 (15::9::H) (9::5::g::E)
        (by decide) h52
      cases H with
      | nil =>
        simp only [List.length_cons,List.length_nil] at hn
        omega
      | cons d J => exact ⟨d,J,rfl⟩
    have hd0 : (d+exitCarry J.reverse 0)/10=0 := by
      simpa only [high_cons] using hH0
    have hg0 : (g+exitCarry E.reverse 0)/10=0 := by
      simpa only [high_cons] using hG0
    have hp := take_window_prefix closing52 [15,9,d] J
    have hw := h52.2.2.1
    change frameWindow closing52 ([15,9,d]++J)=[]++(9::5::g::E)++[5] at hw
    rw [hw] at hp
    have hp0 : prefixFrame closing52 [15,9,d] (exitCarry J.reverse 0)=[9,5,g] := by
      simpa [closing52] using hp.symm
    have hp1 : [9,5,(d+1)%10+9]=[9,5,g] := by
      simpa [prefixFrame,closing52,digits,exitCarry,hd0] using hp0
    simp only [List.cons.injEq] at hp1
    have hg9e0 : g=9 ∧ exitCarry E.reverse 0=0 := by omega
    obtain ⟨rfl,he0⟩ := hg9e0
    have hdrop1 := congrArg (List.drop 1) htail
    have ht0 : aligned (9::E) 0 0++[5+exitCarry (9::E) 0+5]=T := by
      simpa only [aligned_cons,List.cons_append,List.drop_succ_cons,
        List.drop_zero,exitCarry,Nat.add_zero,Nat.reduceDiv] using hdrop1
    refine ⟨aligned E 0 0++[5+exitCarry E 0+5],?_⟩
    simpa [aligned_cons,he0,exitCarry] using ht0.symm

/-- The forced successor applies separately to each original lap, with
the same complete words on the actual phase52 and phase53 edges. -/
theorem first228_phase54_head10_forces18
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h54 : Q ((76*k.val+206)%228)=10::T) : ∃ U, T=18::U := by
  let s : Nat := (76*k.val+204)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=52 := by dsimp [s]; omega
  have hm1 : (s+1)%76=53 := by dsimp [s]; omega
  have hr2 : (76*k.val+206)%228=s+2 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he52 : Accept closing52 (Q s) (Q (s+1)) := by
    simpa only [hm0,table52,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he53 : Accept closing53 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table53,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht : Q (s+2)=10::T := by simpa only [hr2] using h54
  have he : Accept closing53 (Q (s+1)) (10::T) := by
    simpa only [ht] using he53
  exact phases52_53_head10_forces18 (Q s) (Q (s+1)) T he52 he

#print axioms phase52_prefix95_source
#print axioms phases52_53_head10_forces18
#print axioms first228_phase54_head10_forces18
end N228ClosingPrefix85
