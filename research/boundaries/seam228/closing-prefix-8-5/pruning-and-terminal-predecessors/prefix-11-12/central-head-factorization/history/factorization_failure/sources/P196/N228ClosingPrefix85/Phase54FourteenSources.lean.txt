import P196.N228ClosingPrefix85.Phase55TenPairSources

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- A phase54 edge from head14 to prefix14,11 or14,13 has four
correlated possibilities for its second source cell. The complete tail
equation keeps the actual reverse carry and the terminal target border2. -/
theorem phase54_prefix14_pair_source
    (S T : List Nat) (u : Nat) (hu : u=11 ∨ u=13)
    (h54 : Accept closing54 (14::S) (14::u::T)) :
    ∃ v F, S=v::F ∧ bounded F ∧
      ((u=11 ∧ (v=6 ∨ v=15)) ∨ (u=13 ∧ (v=8 ∨ v=17))) ∧
      T.length=F.length ∧
      T++[2]=window F ((v+1)/10) 1 [exitCarry F ((v+1)/10)]
        [(v+exitCarry F.reverse 1)%10] [] := by
  obtain ⟨v,F,rfl⟩ : ∃ v F, S=v::F := by
    have hn := accepted_length closing54 (14::S) (14::u::T) (by decide) h54
    cases S with
    | nil => simp at hn
    | cons v F => exact ⟨v,F,rfl⟩
  have hv : v≤18 := h54.1 v (by simp)
  have bF : bounded F := fun z hz => h54.1 z (by simp [hz])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (by simpa using bF)
  have hr : (v+exitCarry F.reverse 1)/10≤1 := by omega
  have hhi : (14+(v+exitCarry F.reverse 1)/10)/10=1 := by omega
  have hp := take_window_prefix closing54 [14,v] F
  have hw0 := h54.2.2.1
  change frameWindow closing54 ([14,v]++F)=[]++(14::u::T)++[2] at hw0
  rw [hw0] at hp
  have hp0 : prefixFrame closing54 [14,v] (exitCarry F.reverse 1)=[14,u] := by
    simpa [closing54] using hp.symm
  have hp1 :
      [14,(v+1)%10+(14+(v+exitCarry F.reverse 1)/10)%10]=[14,u] := by
    simpa [prefixFrame,closing54,digits,exitCarry,hhi] using hp0
  simp only [List.cons.injEq] at hp1
  have hs := hp1.2.1
  have hmod : (14+(v+exitCarry F.reverse 1)/10)%10=
      4+(v+exitCarry F.reverse 1)/10 := by omega
  rw [hmod] at hs
  have hcases :
      (u=11 ∧ (v=6 ∨ v=15)) ∨ (u=13 ∧ (v=8 ∨ v=17)) := by
    have hvq : (v+1)/10=0 ∨ (v+1)/10=1 := by omega
    have hd := Nat.mod_add_div (v+1) 10
    rcases hu with hu11|hu13 <;> rcases hvq with hvq|hvq
    all_goals
      rw [hvq] at hd
      omega
  have hreverse : exitCarry (14::v::F).reverse 1=1 := by
    simpa only [high_cons] using hhi
  have he : exitCarry (14::v::F) 1≤1 :=
    exit_bound _ 1 (by decide) h54.1
  have heCases : exitCarry (14::v::F) 1=0 ∨
      exitCarry (14::v::F) 1=1 := by omega
  have hw : window (14::v::F) 1 1 [exitCarry (14::v::F) 1] [9] []=
      (14::u::T)++[2] := by
    have hwindow := h54.2.2.1
    change window (14::v::F) 1 1
      (if exitCarry (14::v::F) 1=0 then [0] else [1])
      (if exitCarry (14::v::F).reverse 1=0 then [8] else [9])
      (if exitCarry (14::v::F) 1=0 then [] else [])=
        (14::u::T)++[2] at hwindow
    rw [hreverse] at hwindow
    rcases heCases with he0|he1
    · rw [he0] at hwindow
      simpa [he0] using hwindow
    · rw [he1] at hwindow
      simpa [he1] using hwindow
  rw [NeutralEvenBarrier.window_cons,NeutralEvenBarrier.window_cons] at hw
  have hlo : exitCarry (14::v::F) 1=exitCarry F ((v+1)/10) := by
    simp only [exitCarry,Nat.reduceAdd,Nat.reduceDiv]
  have hdrop := congrArg (List.drop 2) hw
  have htail : window F ((v+1)/10) 1 [exitCarry F ((v+1)/10)]
      [(v+exitCarry F.reverse 1)%10] []=T++[2] := by
    simpa only [List.cons_append,List.drop_succ_cons,List.drop_zero,
      Nat.reduceAdd,Nat.reduceDiv,hlo] using hdrop
  have hn := accepted_length closing54 (14::v::F) (14::u::T) (by decide) h54
  have hlen : T.length=F.length := by simpa using hn
  exact ⟨v,F,rfl,bF,hcases,hlen,htail.symm⟩

/-- The actual phase53 lower bound fixes the source head14. This inverse
therefore applies to each independently indexed original lap. -/
theorem first228_phase55_prefix14_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (u : Nat) (hu : u=11 ∨ u=13)
    (h55 : Q ((76*k.val+207)%228)=14::u::T) :
    ∃ v F, Q ((76*k.val+206)%228)=14::v::F ∧ bounded F ∧
      ((u=11 ∧ (v=6 ∨ v=15)) ∨ (u=13 ∧ (v=8 ∨ v=17))) ∧
      T.length=F.length ∧
      T++[2]=window F ((v+1)/10) 1 [exitCarry F ((v+1)/10)]
        [(v+exitCarry F.reverse 1)%10] [] := by
  let s : Nat := (76*k.val+206)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=54 := by dsimp [s]; omega
  have hr : (76*k.val+207)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he54 : Accept closing54 (Q s) (Q (s+1)) := by
    simpa only [hm,table54,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have ht : Q (s+1)=14::u::T := by simpa only [hr] using h55
  have hedge : Accept closing54 (Q s) (14::u::T) := by
    simpa only [ht] using he54
  obtain ⟨a,S,hsource⟩ : ∃ a S, Q s=a::S := by
    have hn := accepted_length closing54 (Q s) (14::u::T) (by decide) hedge
    cases he : Q s with
    | nil => simp [he] at hn
    | cons a S => exact ⟨a,S,rfl⟩
  have hindex : Q ((76*k.val+206)%228)=a::S := by
    simpa only [s] using hsource
  have ha10 := first228_phase54_head_ge_ten Q h k S a hindex
  have hsourceEdge : Accept closing54 (a::S) (14::u::T) := by
    simpa only [hsource] using hedge
  have ha14 : a=14 :=
    (phase54_source_head_ge_ten_preserved S (u::T) a 14 ha10 hsourceEdge).symm
  subst a
  obtain ⟨v,F,hS,bF,hcases,hlen,htail⟩ :=
    phase54_prefix14_pair_source S T u hu hsourceEdge
  exact ⟨v,F,by simpa only [s,hS] using hsource,bF,hcases,hlen,htail⟩

/-- The phase59 prefix9,11 route reaches these four correlated phase54
prefixes. Both retained source remainders are nonempty, and the full
phase54 window remains attached to the actual same words of Q. -/
theorem first228_phase59_prefix911_phase54_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T) :
    ∃ u v J K, bounded J ∧ bounded K ∧
      Q ((76*k.val+207)%228)=14::u::J ∧
      Q ((76*k.val+206)%228)=14::v::K ∧
      ((u=11 ∧ (v=6 ∨ v=15)) ∨ (u=13 ∧ (v=8 ∨ v=17))) ∧
      exitCarry J.reverse 0=0 ∧ exitCarry J 1=0 ∧
      J.length=K.length ∧ J≠[] ∧ K≠[] ∧
      J++[2]=window K ((v+1)/10) 1 [exitCarry K ((v+1)/10)]
        [(v+exitCarry K.reverse 1)%10] [] := by
  obtain ⟨b,c,d,u,F,G,H,J,bF,bG,bH,bJ,h58,h57,h56,h55,hGlo,hF,
      hcases,hJhi,hJlo,hH,hGH,hHJ,hGne,hJne,hGHtail⟩ :=
    first228_phase59_prefix911_four_sources Q h k T h59
  have hu : u=11 ∨ u=13 := by omega
  obtain ⟨v,K,h54,bK,hpair,hlen,htail⟩ :=
    first228_phase55_prefix14_source Q h k J u hu h55
  have hKne : K≠[] := by
    intro hK
    have hzero : J.length=0 := by simpa only [hK,List.length_nil] using hlen
    exact hJne (List.length_eq_zero.mp hzero)
  exact ⟨u,v,J,K,bJ,bK,h55,h54,hpair,hJhi,hJlo,hlen,hJne,hKne,htail⟩

#print axioms phase54_prefix14_pair_source
#print axioms first228_phase55_prefix14_source
#print axioms first228_phase59_prefix911_phase54_sources
end N228ClosingPrefix85
