import P196.N228ClosingPrefix85.Phase58Pair911

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem pair12_two_formula (a c k : Nat) :
    prefixFrame closing57 [a,c] k =
      [a%10+(a+(c+k)/10)%10,
       (c+a/10)%10+(c+k)%10] := by
  simp [prefixFrame,closing57,digits,exitCarry]

private theorem pair12_head_scalar (a r : Nat)
    (ha : a≤18) (hr : r≤1) (hgate : (a+r)/10=0)
    (h : a%10+(a+r)%10=12) : a=6 ∧ r=0 := by
  have ha10 : a<10 := by omega
  have har10 : a+r<10 := by omega
  rw [Nat.mod_eq_of_lt ha10,Nat.mod_eq_of_lt har10] at h
  omega

private theorem pair12_second_scalar (c k b : Nat)
    (hc : c≤18) (hk : k≤1) (hcarry : (c+k)/10=0)
    (hb : b=8 ∨ b=17) (h : c%10+(c+k)%10=b) :
    (b=8 ∧ c=4 ∧ k=0) ∨ (b=17 ∧ c=8 ∧ k=1) := by
  have hc10 : c<10 := by omega
  have hck10 : c+k<10 := by omega
  rw [Nat.mod_eq_of_lt hc10,Nat.mod_eq_of_lt hck10] at h
  rcases hb with rfl|rfl <;> omega

private theorem pair12_complete_aligned (P Z : List Nat)
    (h57 : Accept closing57 P Z) :
    aligned P 0 0=Z ∧ exitCarry P 0=0 := by
  have he : exitCarry P 0≤1 := exit_bound P 0 (by decide) h57.1
  have heCases : exitCarry P 0=0 ∨ exitCarry P 0=1 := by omega
  have hw0 := h57.2.2.1
  have hw : window P 0 0 [5+exitCarry P 0] [] [5]=Z++[10] := by
    rcases heCases with he0|he1
    · simpa [frameWindow,closing57,he0] using hw0
    · simpa [frameWindow,closing57,he1] using hw0
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp at hlast
  have hz : exitCarry P 0=0 := by omega
  refine ⟨?_,hz⟩
  have ha : aligned P 0 0++[10]=Z++[10] := by simpa [hz] using hw
  exact List.append_cancel_right ha

/-- The complete phase57 source of target12,8 or12,17 retains the
same physical remainder, both actual exits, and its exact aligned image. -/
theorem phase57_prefix12_pair_source (P T : List Nat) (b : Nat)
    (hb : b=8 ∨ b=17) (h57 : Accept closing57 P (12::b::T)) :
    ∃ c G, P=6::c::G ∧ bounded G ∧ exitCarry G 0=0 ∧
      T=aligned G 0 0 ∧
      ((b=8 ∧ c=4 ∧ exitCarry G.reverse 0=0) ∨
       (b=17 ∧ c=8 ∧ exitCarry G.reverse 0=1)) := by
  obtain ⟨a,c,G,rfl⟩ : ∃ a c G, P=a::c::G := by
    have hn := accepted_length closing57 P (12::b::T) (by decide) h57
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons c G => exact ⟨a,c,G,rfl⟩
  have ha : a≤18 := h57.1 a (by simp)
  have hc : c≤18 := h57.1 c (by simp)
  have bG : bounded G := fun v hv => h57.1 v (by simp [hv])
  have hk : exitCarry G.reverse 0≤1 :=
    exit_bound G.reverse 0 (by decide)
      (fun v hv => bG v (List.mem_reverse.mp hv))
  have hr : (c+exitCarry G.reverse 0)/10≤1 := by omega
  have hgate : exitCarry (a::c::G).reverse 0=0 := by
    have hg := h57.2.1
    change (if exitCarry (a::c::G).reverse 0=0 then true else false)=true at hg
    by_cases hz : exitCarry (a::c::G).reverse 0=0
    · exact hz
    · rw [if_neg hz] at hg
      cases hg
  have hgate' : (a+(c+exitCarry G.reverse 0)/10)/10=0 := by
    simpa only [high_cons] using hgate
  have hp := take_window_prefix closing57 [a,c] G
  have hw := h57.2.2.1
  change frameWindow closing57 ([a,c]++G)=[]++(12::b::T)++[10] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing57 [a,c] (exitCarry G.reverse 0)=[12,b] := by
    simpa [closing57] using hp.symm
  rw [pair12_two_formula] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,hr0⟩ := pair12_head_scalar a
    ((c+exitCarry G.reverse 0)/10) ha hr hgate' hp'.1
  have hsecond : c%10+(c+exitCarry G.reverse 0)%10=b := by
    simpa only [Nat.reduceDiv,Nat.add_zero] using hp'.2.1
  have hcases := pair12_second_scalar c (exitCarry G.reverse 0) b
    hc hk hr0 hb hsecond
  have hcCases : c=4 ∨ c=8 := by
    rcases hcases with ⟨_,hc4,_⟩|⟨_,hc8,_⟩
    · exact Or.inl hc4
    · exact Or.inr hc8
  obtain ⟨himage,hlo⟩ := pair12_complete_aligned (6::c::G) (12::b::T) h57
  have hlow : exitCarry (6::c::G) 0=exitCarry G 0 := by
    rcases hcCases with rfl|rfl <;>
      simp only [exitCarry,Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero]
  have hdrop : (aligned (6::c::G) 0 0).drop 2=aligned G 0 0 := by
    rcases hcCases with rfl|rfl <;>
      simp only [aligned_cons,List.drop_succ_cons,List.drop_zero,
        Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero]
  have hG : exitCarry G 0=0 := by simpa only [hlow] using hlo
  have ht := congrArg (List.drop 2) himage
  rw [hdrop] at ht
  have hT : T=aligned G 0 0 := by
    simpa only [List.drop_succ_cons,List.drop_zero] using ht.symm
  exact ⟨c,G,rfl,bG,hG,hT,hcases⟩

/-- Each independent original lap uses its own complete phase57 edge. -/
theorem first228_phase58_prefix12_pair_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (b : Nat) (hb : b=8 ∨ b=17)
    (h58 : Q ((76*k.val+210)%228)=12::b::T) :
    ∃ c G, Q ((76*k.val+209)%228)=6::c::G ∧ bounded G ∧
      exitCarry G 0=0 ∧ T=aligned G 0 0 ∧
      ((b=8 ∧ c=4 ∧ exitCarry G.reverse 0=0) ∨
       (b=17 ∧ c=8 ∧ exitCarry G.reverse 0=1)) := by
  let s : Nat := (76*k.val+209)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=57 := by dsimp [s]; omega
  have hr : (76*k.val+210)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing57 (Q s) (Q (s+1)) := by
    simpa only [hm,table57,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have ht : Q (s+1)=12::b::T := by simpa only [hr] using h58
  have he' : Accept closing57 (Q s) (12::b::T) := by
    simpa only [ht] using he
  exact phase57_prefix12_pair_source (Q s) T b hb he'

/-- Consecutive actual phase57/58 words retain the original phase59
target9,11 and both earlier tails, without identifying independent laps. -/
theorem first228_phase59_prefix911_two_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ b c F G, bounded F ∧ bounded G ∧
      Q ((76*k.val+210)%228)=12::b::F ∧
      Q ((76*k.val+209)%228)=6::c::G ∧
      exitCarry G 0=0 ∧ F=aligned G 0 0 ∧
      ((b=8 ∧ c=4 ∧ exitCarry G.reverse 0=0) ∨
       (b=17 ∧ c=8 ∧ exitCarry G.reverse 0=1)) := by
  obtain ⟨b,F,bF,h58,hb⟩ := first228_phase59_prefix911_source Q h k T h59
  obtain ⟨c,G,h57,bG,hlo,hF,hcases⟩ :=
    first228_phase58_prefix12_pair_source Q h k F b hb h58
  exact ⟨b,c,F,G,bF,bG,h58,h57,hlo,hF,hcases⟩

#print axioms phase57_prefix12_pair_source
#print axioms first228_phase58_prefix12_pair_source
#print axioms first228_phase59_prefix911_two_sources
end N228ClosingPrefix85
