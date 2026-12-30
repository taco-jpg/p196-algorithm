import P196.N228ClosingPrefix85.Phase56Pair6Refined
import P196.N228ClosingPrefix85.Phase55HighBranchExclusions

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem ten_pair55_formula (a b k : Nat) :
    prefixFrame closing55 [a,b] k =
      [(a+1)%10+(a+(b+k)/10)%10,
       (b+(a+1)/10)%10+(b+k)%10] := by
  simp [prefixFrame,closing55,digits,exitCarry]

private theorem ten_pair55_complete_aligned (P Z : List Nat)
    (h55 : Accept closing55 P Z) :
    aligned P 1 0=Z ∧ exitCarry P 1=0 ∧ exitCarry P.reverse 0=1 := by
  have he : exitCarry P 1≤1 := exit_bound P 1 (by decide) h55.1
  have heCases : exitCarry P 1=0 ∨ exitCarry P 1=1 := by omega
  have hw0 := h55.2.2.1
  have hw : window P 1 0 [2+exitCarry P 1] [] [2]=Z++[4] := by
    rcases heCases with he0|he1
    · simpa [frameWindow,closing55,he0] using hw0
    · simpa [frameWindow,closing55,he1] using hw0
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp at hlast
  have hz : exitCarry P 1=0 := by omega
  have himage : aligned P 1 0=Z := by
    have ha : aligned P 1 0++[4]=Z++[4] := by simpa [hz] using hw
    exact List.append_cancel_right ha
  have hhiBound : exitCarry P.reverse 0≤1 :=
    exit_bound P.reverse 0 (by decide) (by simpa using h55.1)
  have hhiNonzero : exitCarry P.reverse 0≠0 := by
    intro hn
    have hg := h55.2.1
    change (if exitCarry P.reverse 0=0 then false else true)=true at hg
    simp [hn] at hg
  have hhi : exitCarry P.reverse 0=1 := by omega
  exact ⟨himage,hz,hhi⟩

/-- A phase55 output10,3 or10,7 has a unique correlated source
prefix14,11 or14,13. The exact tail, both carries and terminal border4
are retained, including the exclusion of an empty source remainder. -/
theorem phase55_prefix10_small_source (P T : List Nat) (d : Nat)
    (hd : d=3 ∨ d=7) (h55 : Accept closing55 P (10::d::T)) :
    ∃ b F, P=14::b::F ∧ bounded F ∧
      ((d=3 ∧ b=11) ∨ (d=7 ∧ b=13)) ∧
      exitCarry F.reverse 0=0 ∧ exitCarry F 1=0 ∧
      T=aligned F 1 0 ∧ T.length=F.length ∧ F≠[] := by
  obtain ⟨a,b,F,rfl⟩ : ∃ a b F, P=a::b::F := by
    have hn := accepted_length closing55 P (10::d::T) (by decide) h55
    cases P with
    | nil => simp at hn
    | cons a P =>
      cases P with
      | nil => simp at hn
      | cons b F => exact ⟨a,b,F,rfl⟩
  have ha : a≤18 := h55.1 a (by simp)
  have hb : b≤18 := h55.1 b (by simp)
  have bF : bounded F := fun q hq => h55.1 q (by simp [hq])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by omega) (by simpa using bF)
  have hr : (b+exitCarry F.reverse 0)/10≤1 := by omega
  obtain ⟨himage,hlo,hhi⟩ :=
    ten_pair55_complete_aligned (a::b::F) (10::d::T) h55
  have hgate : (a+(b+exitCarry F.reverse 0)/10)/10=1 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing55 [a,b] F
  have hw := h55.2.2.1
  change frameWindow closing55 ([a,b]++F)=[]++(10::d::T)++[4] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing55 [a,b] (exitCarry F.reverse 0)=[10,d] := by
    simpa [closing55] using hp.symm
  rw [ten_pair55_formula] at hp'
  simp only [List.cons.injEq] at hp'
  have hfirst := hp'.1
  have hu := nonnine_cell_unique a 14 1 ((b+exitCarry F.reverse 0)/10) 1
    ha (by decide) (by decide) hr (by decide)
    (by simpa using hgate) (by simpa using hfirst) (by omega)
  have ha14 : a=14 := hu.1
  have hr1 : (b+exitCarry F.reverse 0)/10=1 := hu.2
  subst a
  have hsecond : (b+1)%10+(b+exitCarry F.reverse 0)%10=d := by
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using hp'.2.1
  have hcases :
      (d=3 ∧ b=11 ∧ exitCarry F.reverse 0=0) ∨
      (d=7 ∧ b=13 ∧ exitCarry F.reverse 0=0) := by
    rcases hd with hd3|hd7
    · have hv := nonnine_cell_unique b 11 1 (exitCarry F.reverse 0) 0
        hb (by decide) (by decide) hk (by decide)
        (by simpa using hr1) (by simpa [hd3] using hsecond) (by omega)
      exact Or.inl ⟨hd3,hv.1,hv.2⟩
    · have hv := nonnine_cell_unique b 13 1 (exitCarry F.reverse 0) 0
        hb (by decide) (by decide) hk (by decide)
        (by simpa using hr1) (by simpa [hd7] using hsecond) (by omega)
      exact Or.inr ⟨hd7,hv.1,hv.2⟩
  have hpair : (d=3 ∧ b=11) ∨ (d=7 ∧ b=13) := by omega
  have hk0 : exitCarry F.reverse 0=0 := by omega
  have hbcarry : (b+1)/10=1 := by omega
  have he : exitCarry F 1=0 := by
    change exitCarry F ((b+(14+1)/10)/10)=0 at hlo
    simpa only [Nat.reduceAdd,Nat.reduceDiv,hbcarry] using hlo
  have ht : aligned F 1 0=T := by
    have hdrop := congrArg (List.drop 2) himage
    simpa only [aligned_cons,List.drop_succ_cons,List.drop_zero,
      Nat.reduceAdd,Nat.reduceDiv,hbcarry] using hdrop
  have hn := accepted_length closing55 (14::b::F) (10::d::T) (by decide) h55
  have hlen : T.length=F.length := by simpa using hn
  have hne : F≠[] := by
    intro hf
    subst F
    simpa [exitCarry] using he
  exact ⟨b,F,rfl,bF,hpair,hk0,he,ht.symm,hlen,hne⟩

/-- The same inverse applies at each independently indexed original lap. -/
theorem first228_phase56_prefix10_small_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (d : Nat) (hd : d=3 ∨ d=7)
    (h56 : Q ((76*k.val+208)%228)=10::d::T) :
    ∃ b F, Q ((76*k.val+207)%228)=14::b::F ∧ bounded F ∧
      ((d=3 ∧ b=11) ∨ (d=7 ∧ b=13)) ∧
      exitCarry F.reverse 0=0 ∧ exitCarry F 1=0 ∧
      T=aligned F 1 0 ∧ T.length=F.length ∧ F≠[] := by
  let s : Nat := (76*k.val+207)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=55 := by dsimp [s]; omega
  have hr : (76*k.val+208)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he55 : Accept closing55 (Q s) (Q (s+1)) := by
    simpa only [hm,table55,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have ht : Q (s+1)=10::d::T := by simpa only [hr] using h56
  have he : Accept closing55 (Q s) (10::d::T) := by
    simpa only [ht] using he55
  simpa only [s] using phase55_prefix10_small_source (Q s) T d hd he

/-- A phase59 prefix9,11 determines these two correlated four-source
families. Every equality refers to its actual original word and every
finite tail and boundary carry remains attached to that word. -/
theorem first228_phase59_prefix911_four_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ b c d u F G H J,
      bounded F ∧ bounded G ∧ bounded H ∧ bounded J ∧
      Q ((76*k.val+210)%228)=12::b::F ∧
      Q ((76*k.val+209)%228)=6::c::G ∧
      Q ((76*k.val+208)%228)=10::d::H ∧
      Q ((76*k.val+207)%228)=14::u::J ∧
      exitCarry G 0=0 ∧ F=aligned G 0 0 ∧
      ((b=8 ∧ c=4 ∧ d=3 ∧ u=11 ∧ exitCarry G.reverse 0=0) ∨
       (b=17 ∧ c=8 ∧ d=7 ∧ u=13 ∧ exitCarry G.reverse 0=1)) ∧
      exitCarry J.reverse 0=0 ∧ exitCarry J 1=0 ∧ H=aligned J 1 0 ∧
      G.length=H.length ∧ H.length=J.length ∧ G≠[] ∧ J≠[] ∧
      G++[5]=window H 0 0 [4+exitCarry H 0]
        [(d+exitCarry H.reverse 0)%10] [] := by
  obtain ⟨b,c,d,F,G,H,bF,bG,bH,h58,h57,h56,hlo,hF,hcases,
      hlen,hne,htail⟩ :=
    first228_phase59_prefix911_two_cases Q h k T h59
  have hd : d=3 ∨ d=7 := by omega
  obtain ⟨u,J,h55,bJ,hdu,hJhi,hJlo,hH,hJlen,hJne⟩ :=
    first228_phase56_prefix10_small_source Q h k H d hd h56
  have hcases' :
      (b=8 ∧ c=4 ∧ d=3 ∧ u=11 ∧ exitCarry G.reverse 0=0) ∨
      (b=17 ∧ c=8 ∧ d=7 ∧ u=13 ∧ exitCarry G.reverse 0=1) := by
    rcases hcases with ⟨hb,hc,hd,hr⟩|⟨hb,hc,hd,hr⟩
    · exact Or.inl ⟨hb,hc,hd,by omega,hr⟩
    · exact Or.inr ⟨hb,hc,hd,by omega,hr⟩
  exact ⟨b,c,d,u,F,G,H,J,bF,bG,bH,bJ,h58,h57,h56,h55,hlo,hF,
    hcases',hJhi,hJlo,hH,hlen,hJlen,hne,hJne,htail⟩

#print axioms phase55_prefix10_small_source
#print axioms first228_phase56_prefix10_small_source
#print axioms first228_phase59_prefix911_four_sources
end N228ClosingPrefix85
