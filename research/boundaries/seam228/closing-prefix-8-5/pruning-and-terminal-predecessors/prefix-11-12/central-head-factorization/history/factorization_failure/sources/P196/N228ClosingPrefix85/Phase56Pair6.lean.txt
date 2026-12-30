import P196.N228ClosingPrefix85.Phase57Pair12
import P196.N152CarrySeparation.NeutralEvenBarrier

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem pair6_formula (a b k : Nat)
    (ha : a≤18) (hb : b≤18) (hk : k≤1) :
    prefixFrame closing56 [a,b] k =
      [(a+1)%10+(4+(a+(b+k)/10)/10),
       (b+(a+1)/10)%10+(a+(b+k)/10)%10] := by
  have hr : (b+k)/10≤1 := by omega
  have he : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
  rcases he with he|he <;> simp [prefixFrame,closing56,digits,exitCarry,he]

private theorem pair6_head_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1)
    (h : (a+1)%10+(4+(a+r)/10)=6) : a=1 ∨ a=10 := by
  have hd := Nat.mod_add_div (a+1) 10
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have hh : (a+r)/10=0 ∨ (a+r)/10=1 := by omega
  rcases hl with hl|hl <;> rcases hh with hh|hh
  all_goals
    rw [hl] at hd
    rw [hh] at h
    omega

private theorem pair6_second_scalar (a b k c : Nat)
    (ha : a=1 ∨ a=10) (hb : b≤18) (hk : k≤1)
    (hc : c=4 ∨ c=8)
    (h : (b+(a+1)/10)%10+(a+(b+k)/10)%10=c) :
    (c=4 ∧ (b=3 ∨ b=12)) ∨ (c=8 ∧ (b=7 ∨ b=16)) := by
  have hr : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  rcases ha with rfl|rfl
  · have hd := Nat.mod_add_div b 10
    have hbd : b/10=0 ∨ b/10=1 := by omega
    rcases hr with hr|hr <;> rcases hbd with hbd|hbd
    all_goals
      rw [hbd] at hd
      simp only [hr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h
      rcases hc with rfl|rfl <;> omega
  · have hd := Nat.mod_add_div (b+1) 10
    have hbd : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
    rcases hr with hr|hr <;> rcases hbd with hbd|hbd
    all_goals
      rw [hbd] at hd
      simp only [hr,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero] at h
      rcases hc with rfl|rfl <;> omega

private theorem pair6_complete_window (P Z : List Nat)
    (h56 : Accept closing56 P Z) :
    window P 1 0 [4+exitCarry P 1] [4+exitCarry P.reverse 0] []=Z++[5] := by
  have hlo : exitCarry P 1≤1 := exit_bound P 1 (by decide) h56.1
  have hhi : exitCarry P.reverse 0≤1 :=
    exit_bound P.reverse 0 (by decide) (by simpa using h56.1)
  have hl : exitCarry P 1=0 ∨ exitCarry P 1=1 := by omega
  have hh : exitCarry P.reverse 0=0 ∨ exitCarry P.reverse 0=1 := by omega
  have hw := h56.2.2.1
  rcases hl with hl|hl <;> rcases hh with hh|hh <;>
    simpa [frameWindow,closing56,hl,hh] using hw

/-- The complete phase56 inverse of target6,4 or6,8 retains the actual
source suffix and its entire terminal5 window. The target tail is nonempty. -/
theorem phase56_prefix6_pair_sources (P G : List Nat) (c : Nat)
    (hc : c=4 ∨ c=8) (h56 : Accept closing56 P (6::c::G)) :
    ∃ a b H, P=a::b::H ∧ bounded H ∧ (a=1 ∨ a=10) ∧
      ((c=4 ∧ (b=3 ∨ b=12)) ∨ (c=8 ∧ (b=7 ∨ b=16))) ∧
      G.length=H.length ∧ G≠[] ∧
      G++[5]=window H (b/10) 0 [4+exitCarry H (b/10)]
        [(b+exitCarry H.reverse 0)%10] [] := by
  obtain ⟨a,b,H,rfl⟩ : ∃ a b H, P=a::b::H := by
    have hn := accepted_length closing56 P (6::c::G) (by decide) h56
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b H => exact ⟨a,b,H,rfl⟩
  have ha : a≤18 := h56.1 a (by simp)
  have hb : b≤18 := h56.1 b (by simp)
  have bH : bounded H := fun x hx => h56.1 x (by simp [hx])
  have hk : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide) (fun x hx => bH x (List.mem_reverse.mp hx))
  have hr : (b+exitCarry H.reverse 0)/10≤1 := by omega
  have hp := take_window_prefix closing56 [a,b] H
  have hw0 := h56.2.2.1
  change frameWindow closing56 ([a,b]++H)=[]++(6::c::G)++[5] at hw0
  rw [hw0] at hp
  have hp' : prefixFrame closing56 [a,b] (exitCarry H.reverse 0)=[6,c] := by
    simpa [closing56] using hp.symm
  rw [pair6_formula a b _ ha hb hk] at hp'
  simp only [List.cons.injEq] at hp'
  have haCases := pair6_head_scalar a ((b+exitCarry H.reverse 0)/10) ha hr hp'.1
  have hcases := pair6_second_scalar a b (exitCarry H.reverse 0) c
    haCases hb hk hc hp'.2.1
  have hbCases : b=3 ∨ b=12 ∨ b=7 ∨ b=16 := by
    rcases hcases with ⟨_,hb3|hb12⟩|⟨_,hb7|hb16⟩
    · exact Or.inl hb3
    · exact Or.inr (Or.inl hb12)
    · exact Or.inr (Or.inr (Or.inl hb7))
    · exact Or.inr (Or.inr (Or.inr hb16))
  have hlow : (b+(a+1)/10)/10=b/10 := by
    rcases haCases with rfl|rfl <;> rcases hbCases with rfl|rfl|rfl|rfl <;> rfl
  have hfullExit : exitCarry (a::b::H) 1=exitCarry H (b/10) := by
    change exitCarry H ((b+(a+1)/10)/10)=exitCarry H (b/10)
    rw [hlow]
  have hw := pair6_complete_window (a::b::H) (6::c::G) h56
  have hd := congrArg (List.drop 2) hw
  rw [N152CarrySeparation.NeutralEvenBarrier.window_cons,
      N152CarrySeparation.NeutralEvenBarrier.window_cons] at hd
  simp only [List.cons_append,List.drop_succ_cons,List.drop_zero] at hd
  have htail : G++[5]=window H (b/10) 0 [4+exitCarry H (b/10)]
      [(b+exitCarry H.reverse 0)%10] [] := by
    simpa only [hlow,hfullExit] using hd.symm
  have hlen : G.length=H.length := by
    have hn := accepted_length closing56 (a::b::H) (6::c::G) (by decide) h56
    simp only [List.length_cons] at hn
    omega
  have hne : G≠[] := by
    intro hG
    have hH : H=[] := by
      apply List.length_eq_zero.mp
      simpa only [hG,List.length_nil] using hlen.symm
    rcases hbCases with rfl|rfl|rfl|rfl <;>
      simp [hG,hH,window,digits,exitCarry] at htail
  exact ⟨a,b,H,rfl,bH,haCases,hcases,hlen,hne,htail⟩

/-- Each independent original lap supplies its own complete phase56 edge. -/
theorem first228_phase57_prefix6_pair_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (G : List Nat) (c : Nat) (hc : c=4 ∨ c=8)
    (h57 : Q ((76*k.val+209)%228)=6::c::G) :
    ∃ a b H, Q ((76*k.val+208)%228)=a::b::H ∧ bounded H ∧ (a=1 ∨ a=10) ∧
      ((c=4 ∧ (b=3 ∨ b=12)) ∨ (c=8 ∧ (b=7 ∨ b=16))) ∧
      G.length=H.length ∧ G≠[] ∧
      G++[5]=window H (b/10) 0 [4+exitCarry H (b/10)]
        [(b+exitCarry H.reverse 0)%10] [] := by
  let s : Nat := (76*k.val+208)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=56 := by dsimp [s]; omega
  have hr : (76*k.val+209)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing56 (Q s) (Q (s+1)) := by
    simpa only [hm,table56,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have ht : Q (s+1)=6::c::G := by simpa only [hr] using h57
  have he' : Accept closing56 (Q s) (6::c::G) := by
    simpa only [ht] using he
  exact phase56_prefix6_pair_sources (Q s) G c hc he'

/-- The same phase59 target9,11 retains three consecutive original source
words, both phase57 tail carries and the full phase56 terminal window. -/
theorem first228_phase59_prefix911_three_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ b c F G a d H, bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+210)%228)=12::b::F ∧
      Q ((76*k.val+209)%228)=6::c::G ∧
      Q ((76*k.val+208)%228)=a::d::H ∧
      exitCarry G 0=0 ∧ F=aligned G 0 0 ∧
      ((b=8 ∧ c=4 ∧ exitCarry G.reverse 0=0) ∨
       (b=17 ∧ c=8 ∧ exitCarry G.reverse 0=1)) ∧
      (a=1 ∨ a=10) ∧
      ((c=4 ∧ (d=3 ∨ d=12)) ∨ (c=8 ∧ (d=7 ∨ d=16))) ∧
      G.length=H.length ∧ G≠[] ∧
      G++[5]=window H (d/10) 0 [4+exitCarry H (d/10)]
        [(d+exitCarry H.reverse 0)%10] [] := by
  obtain ⟨b,c,F,G,bF,bG,h58,h57,hlo,hF,hcases⟩ :=
    first228_phase59_prefix911_two_sources Q h k T h59
  have hc : c=4 ∨ c=8 := by
    rcases hcases with ⟨_,hc4,_⟩|⟨_,hc8,_⟩
    · exact Or.inl hc4
    · exact Or.inr hc8
  obtain ⟨a,d,H,h56,bH,ha,hcd,hlen,hne,htail⟩ :=
    first228_phase57_prefix6_pair_sources Q h k G c hc h57
  exact ⟨b,c,F,G,a,d,H,bF,bG,bH,h58,h57,h56,hlo,hF,hcases,
    ha,hcd,hlen,hne,htail⟩

#print axioms phase56_prefix6_pair_sources
#print axioms first228_phase57_prefix6_pair_sources
#print axioms first228_phase59_prefix911_three_sources
end N228ClosingPrefix85
