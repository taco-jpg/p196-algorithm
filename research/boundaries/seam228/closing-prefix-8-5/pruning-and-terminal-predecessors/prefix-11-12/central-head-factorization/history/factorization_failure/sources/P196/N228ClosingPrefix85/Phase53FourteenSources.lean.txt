import P196.N228ClosingPrefix85.Phase54FourteenSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The complete phase54 right border2 forces its last source cell to be1
or10. The prefix contributes its actual forward normalization exit. -/
theorem phase54_right_end (P Z : List Nat) (a : Nat)
    (h54 : Accept closing54 (P++[a]) Z) : a=1 ∨ a=10 := by
  have ha : a≤18 := h54.1 a (by simp)
  have bP : bounded P := fun x hx => h54.1 x (List.mem_append_left [a] hx)
  have hb : exitCarry P 1≤1 := exit_bound P 1 (by decide) bP
  have hlo := exit_bound (P++[a]) 1 (by decide) h54.1
  have hhi := exit_bound (P++[a]).reverse 1 (by decide)
    (fun x hx => h54.1 x (List.mem_reverse.mp hx))
  have hl : exitCarry (P++[a]) 1=0 ∨ exitCarry (P++[a]) 1=1 := by omega
  have hh : exitCarry (P++[a]).reverse 1=0 ∨
      exitCarry (P++[a]).reverse 1=1 := by omega
  have hw : window (P++[a]) 1 1 [exitCarry (P++[a]) 1]
      [8+exitCarry (P++[a]).reverse 1] []=Z++[2] := by
    have hhr : exitCarry (a::P.reverse) 1=0 ∨
        exitCarry (a::P.reverse) 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append] using hh
    rcases hl with hl|hl <;> rcases hhr with hhr|hhr
    all_goals simpa [frameWindow,closing54,hl,hhr] using h54.2.2.1
  have hlast :
      (window (P++[a]) 1 1 [exitCarry (P++[a]) 1]
        [8+exitCarry (P++[a]).reverse 1] []).getLastD 0=
        exitCarry (P++[a]) 1+(a+1)%10 := by
    unfold window
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,digits,List.append_nil]
    change (List.zipWith (·+·)
      (digits (P++[a]) 1++[exitCarry (P++[a]) 1])
      (([8+exitCarry (a::P.reverse) 1]++
        (digits P.reverse ((a+1)/10)).reverse)++[(a+1)%10])).getLastD 0=_
    rw [List.zipWith_append (by simp [digits_length,Nat.add_comm])]
    simp
  have he := congrArg (fun L : List Nat => L.getLastD 0) hw
  change (window (P++[a]) 1 1 [exitCarry (P++[a]) 1]
    [8+exitCarry (P++[a]).reverse 1] []).getLastD 0=
    (Z++[2]).getLastD 0 at he
  rw [hlast,List.getLastD_concat] at he
  have he' : (a+exitCarry P 1)/10+(a+1)%10=2 := by
    simpa only [exit_append,exitCarry] using he
  have hc : (a+exitCarry P 1)/10=0 ∨ (a+exitCarry P 1)/10=1 := by omega
  rcases hc with hc0|hc1 <;> omega

/-- A full phase53 edge into one of the four phase54 prefixes exposes the
actual source9,7,g and its correlated reverse exit. The complete remaining
target is an aligned tail followed by its actual terminal cell10 or11. -/
theorem phase53_prefix14_pair_source (P T : List Nat) (v : Nat)
    (hv : v=6 ∨ v=15 ∨ v=8 ∨ v=17)
    (h53 : Accept closing53 P (14::v::T)) :
    ∃ g H, P=9::7::g::H ∧ bounded H ∧
      ((v=6 ∧ g=3 ∧ exitCarry H.reverse 0=0) ∨
       (v=15 ∧ g=7 ∧ exitCarry H.reverse 0=1) ∨
       (v=8 ∧ g=4 ∧ exitCarry H.reverse 0=0) ∨
       (v=17 ∧ g=8 ∧ exitCarry H.reverse 0=1)) ∧
      T=aligned H 0 0++[5+exitCarry H 0+5] := by
  obtain ⟨a,F,rfl⟩ : ∃ a F, P=a::F := by
    have hn := accepted_length closing53 P (14::v::T) (by decide) h53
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
  have he := exit_bound (a::F) 0 (by decide) h53.1
  have heCases : exitCarry (a::F) 0=0 ∨ exitCarry (a::F) 0=1 := by omega
  have hw : window (a::F) 0 0 [5+exitCarry (a::F) 0] [] [5]=
      18::14::v::T := by
    rcases heCases with he0|he0
    all_goals simpa [frameWindow,closing53,he0] using h53.2.2.1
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
  have htail : aligned F 0 0++[5+exitCarry F 0+5]=14::v::T := by
    simpa only [aligned_cons,List.cons_append,List.drop_succ_cons,
      List.drop_zero,exitCarry,Nat.add_zero,Nat.reduceDiv] using hdrop
  obtain ⟨b,G,rfl⟩ : ∃ b G, F=b::G := by
    cases F with
    | nil => simp [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry] at htail
    | cons b G => exact ⟨b,G,rfl⟩
  have bG : bounded G := fun z hz => h53.1 z (by simp [hz])
  have hkG : exitCarry G.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (by simpa using bG)
  have hq0 : (b+exitCarry G.reverse 0)/10=0 := by
    simpa only [high_cons] using hk0
  have hbLt : b<10 := by omega
  have hbGlt : b+exitCarry G.reverse 0<10 := by omega
  have hnext : b%10+(b+exitCarry G.reverse 0)%10=14 := by
    simpa [aligned_cons] using congrArg (fun L : List Nat => L.headD 0) htail
  rw [Nat.mod_eq_of_lt hbLt,Nat.mod_eq_of_lt hbGlt] at hnext
  have hb7 : b=7 ∧ exitCarry G.reverse 0=0 := by omega
  obtain ⟨rfl,hG0⟩ := hb7
  have hdrop1 := congrArg (List.drop 1) htail
  have htail1 : aligned G 0 0++[5+exitCarry G 0+5]=v::T := by
    simpa only [aligned_cons,List.cons_append,List.drop_succ_cons,
      List.drop_zero,exitCarry,Nat.add_zero,Nat.reduceDiv] using hdrop1
  obtain ⟨g,H,rfl⟩ : ∃ g H, G=g::H := by
    cases G with
    | nil =>
      have hv10 : 10=v := by
        simpa [N152CarrySeparation.NeutralRunInverse.aligned,digits,exitCarry]
          using congrArg (fun L : List Nat => L.headD 0) htail1
      omega
    | cons g H => exact ⟨g,H,rfl⟩
  have bH : bounded H := fun z hz => h53.1 z (by simp [hz])
  have hkH : exitCarry H.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (by simpa using bH)
  have hg0 : (g+exitCarry H.reverse 0)/10=0 := by
    simpa only [high_cons] using hG0
  have hgLt : g<10 := by omega
  have hgHlt : g+exitCarry H.reverse 0<10 := by omega
  have hthird : g%10+(g+exitCarry H.reverse 0)%10=v := by
    simpa [aligned_cons] using congrArg (fun L : List Nat => L.headD 0) htail1
  rw [Nat.mod_eq_of_lt hgLt,Nat.mod_eq_of_lt hgHlt] at hthird
  have hcases :
      (v=6 ∧ g=3 ∧ exitCarry H.reverse 0=0) ∨
      (v=15 ∧ g=7 ∧ exitCarry H.reverse 0=1) ∨
      (v=8 ∧ g=4 ∧ exitCarry H.reverse 0=0) ∨
      (v=17 ∧ g=8 ∧ exitCarry H.reverse 0=1) := by omega
  have hgdiv : g/10=0 := by omega
  have hdrop2 := congrArg (List.drop 1) htail1
  have hfinal : aligned H 0 0++[5+exitCarry H 0+5]=T := by
    simpa only [aligned_cons,List.cons_append,List.drop_succ_cons,
      List.drop_zero,exitCarry,Nat.add_zero,hgdiv] using hdrop2
  exact ⟨g,H,rfl,bH,hcases,hfinal.symm⟩

/-- The remaining prefix9,11 route now has five actual predecessor words.
The phase54 right border rules out the terminal11 case and fixes the
forward exit of H to0. The original phase54 tail equation is retained. -/
theorem first228_phase59_prefix911_phase53_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ u v g J H, bounded J ∧ bounded H ∧
      Q ((76*k.val+207)%228)=14::u::J ∧
      Q ((76*k.val+206)%228)=14::v::(aligned H 0 0++[10]) ∧
      Q ((76*k.val+205)%228)=9::7::g::H ∧
      ((u=11 ∧ v=6 ∧ g=3 ∧ exitCarry H.reverse 0=0) ∨
       (u=11 ∧ v=15 ∧ g=7 ∧ exitCarry H.reverse 0=1) ∨
       (u=13 ∧ v=8 ∧ g=4 ∧ exitCarry H.reverse 0=0) ∨
       (u=13 ∧ v=17 ∧ g=8 ∧ exitCarry H.reverse 0=1)) ∧
      exitCarry H 0=0 ∧ exitCarry J.reverse 0=0 ∧ exitCarry J 1=0 ∧
      J≠[] ∧ J.length=(aligned H 0 0++[10]).length ∧
      J++[2]=window (aligned H 0 0++[10]) ((v+1)/10) 1
        [exitCarry (aligned H 0 0++[10]) ((v+1)/10)]
        [(v+exitCarry (aligned H 0 0++[10]).reverse 1)%10] [] := by
  obtain ⟨u,v,J,K,bJ,bK,h55,h54,hpair,hJhi,hJlo,hlen,hJne,hKne,htail⟩ :=
    first228_phase59_prefix911_phase54_sources Q h k T h59
  have hv : v=6 ∨ v=15 ∨ v=8 ∨ v=17 := by omega
  let s : Nat := (76*k.val+205)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=53 := by dsimp [s]; omega
  have hm1 : (s+1)%76=54 := by dsimp [s]; omega
  have hr1 : (76*k.val+206)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+207)%228=s+2 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he53 : Accept closing53 (Q s) (Q (s+1)) := by
    simpa only [hm0,table53,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he54 : Accept closing54 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table54,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have ht54 : Q (s+1)=14::v::K := by simpa only [hr1] using h54
  have ht55 : Q (s+2)=14::u::J := by simpa only [hr2] using h55
  have hedge53 : Accept closing53 (Q s) (14::v::K) := by
    simpa only [ht54] using he53
  obtain ⟨g,H,h53,bH,hcases,hK⟩ :=
    phase53_prefix14_pair_source (Q s) K v hv hedge53
  have hedge54 : Accept closing54
      ((14::v::aligned H 0 0)++[5+exitCarry H 0+5]) (14::u::J) := by
    simpa only [ht54,ht55,hK,List.cons_append] using he54
  have hlast := phase54_right_end (14::v::aligned H 0 0) (14::u::J)
    (5+exitCarry H 0+5) hedge54
  have hHlo : exitCarry H 0=0 := by omega
  have hK0 : K=aligned H 0 0++[10] := by simpa only [hHlo] using hK
  have hcombined :
      (u=11 ∧ v=6 ∧ g=3 ∧ exitCarry H.reverse 0=0) ∨
      (u=11 ∧ v=15 ∧ g=7 ∧ exitCarry H.reverse 0=1) ∨
      (u=13 ∧ v=8 ∧ g=4 ∧ exitCarry H.reverse 0=0) ∨
      (u=13 ∧ v=17 ∧ g=8 ∧ exitCarry H.reverse 0=1) := by omega
  refine ⟨u,v,g,J,H,bJ,bH,h55,?_,?_,hcombined,hHlo,hJhi,hJlo,hJne,?_,?_⟩
  · simpa only [hK0] using h54
  · simpa only [s] using h53
  · simpa only [hK0] using hlen
  · simpa only [hK0] using htail

#print axioms phase54_right_end
#print axioms phase53_prefix14_pair_source
#print axioms first228_phase59_prefix911_phase53_sources
end N228ClosingPrefix85
