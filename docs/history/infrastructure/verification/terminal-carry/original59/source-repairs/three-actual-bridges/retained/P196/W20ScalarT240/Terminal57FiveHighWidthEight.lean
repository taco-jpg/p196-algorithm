import P196.W20ScalarT240.Terminal57FiveHighWidthEightAlgebra
import P196.W20ScalarT240.Terminal55SevenSeventhBoundary
import P196.W20ScalarT240.Terminal55SevenForwardJoinActual

namespace W20ScalarT240.Terminal57FiveHighWidthEight
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      exact congrArg (fun p : List Nat => z::p)
        (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem physical_seventh (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 6 0=scalar t := by
  simpa only [tailDigit] using caps_scalar_tail 7 rows hc t ht

private theorem physical_cut7 (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 7=scalarCarry t := by
  have ports := edge_ports 7 t _ _ (actual_edge 7 rows hc t ht)
  simpa only [ports.1] using highCarryAt_length (rows.getD t []) (scalarCarry t)

private theorem physical_cut6 (rows : List (List Nat))
    (hc : capsB 7 rows=true) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 6=scalarCarry t := by
  have ports := edge_ports 7 t _ _ (actual_edge 7 rows hc t ht)
  have hi : 6<(rows.getD t []).length := by
    rw [ports.1]
    decide
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 6 =
        ((rows.getD t []).getD 6 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 7)/10 :=
      highCarryAt_eq _ _ 6 hi
    _ = (scalar t+scalarCarry t)/10 := by
      rw [physical_seventh rows hc t ht,physical_cut7 rows hc t ht]
    _ = scalarCarry t := (scalar_facts_all t).2.2.1

private theorem source_parity (base m z u : Nat)
    (source : Terminal55SevenSeventhBoundary.SourceAtSeven base m z u) :
    u%2=(if base=160 then 1 else 0) := by
  rcases source with ⟨hb,_,_,hu⟩ | ⟨rfl,_,_,hu⟩
  · have hn : base≠160 := by omega
    rw [if_neg hn]
    omega
  · simp only [↓reduceIte]
    omega

private theorem actual_width_seven_false
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) : False := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal55SevenForwardJoin.caps_phase57_five_high_incoming_pair_profile
      7 rows hc base hb hfive hhigh
  obtain ⟨w,x,t,f,g,h,F⟩ := p.forward
  have hs : s.val=scalar (base+56) :=
    p.sval.trans (physical_seventh rows hc (base+56) (by omega))
  have hbeta : beta.val=scalarCarry (base+56) :=
    p.prior.beta_cut.trans (physical_cut7 rows hc (base+56) (by omega))
  have hb6 : b.val=scalarCarry (base+56) :=
    p.prior.prior.prior.bcut.trans (physical_cut6 rows hc (base+56) (by omega))
  have hk : k.val=Terminal55SevenSeventh.sixth57 u.val
      (scalar (base+56)) (scalarCarry (base+56)) := by
    simpa only [hs,hbeta] using p.prior.k_eq
  have source := Terminal55SevenSeventhBoundary.caps_phase57_five_incoming_width_seven_source
    7 rows hc base hb hfive hhigh rfl
  rw [←p.uval] at source
  have parity := source_parity base _ _ u.val source
  have joint : Terminal55SevenForwardJoin.Joint v.val u.val (scalar (base+56)) := by
    simpa only [hs] using p.selected
  have q57six : (rows.getD (base+57) []).take 6=
      [8,9,5,10+v.val,
        Terminal55SevenSixth.fifth57 v.val u.val (scalarCarry (base+56)),
        Terminal55SevenSeventh.sixth57 u.val (scalar (base+56))
          (scalarCarry (base+56))] := by
    simpa only [hb6,hk] using p.prior.q57
  have ports57 := edge_ports 7 (base+57) _ _
    (actual_edge 7 rows hc (base+57) (by omega))
  have q57 : (rows.getD (base+57) []).take 7=row57 base v.val u.val := by
    calc
      _ = (rows.getD (base+57) []).take 6 ++
          [(rows.getD (base+57) []).getD 6 0] :=
        take_succ_getD _ 6 (by rw [ports57.1]; decide)
      _ = row57 base v.val u.val := by
        rw [q57six,physical_seventh rows hc (base+57) (by omega)]
        rfl
  obtain ⟨f7,hf7,out57⟩ := actual_forward 7 rows hc base hb
    57 (by decide) 7 (by decide) (by decide) 7 (by decide)
  have hf7value : f7.val=scalarCarry (base+57) :=
    hf7.trans (physical_cut7 rows hc (base+57) (by omega))
  have q58 : (rows.getD (base+58) []).take 7=row58 base v.val u.val := by
    change (rows.getD (base+58) []).take 7=
      (step 57 ((rows.getD (base+57) []).take 7) f7.val).take 7 at out57
    simpa only [q57,hf7value,row58] using out57
  obtain ⟨g7,hg7,out58⟩ := actual_forward 7 rows hc base hb
    58 (by decide) 7 (by decide) (by decide) 7 (by decide)
  have hg7value : g7.val=scalarCarry (base+58) :=
    hg7.trans (physical_cut7 rows hc (base+58) (by omega))
  have q59 : (rows.getD (base+59) []).take 7=row59 base v.val u.val := by
    change (rows.getD (base+59) []).take 7=
      (step 58 ((rows.getD (base+58) []).take 7) g7.val).take 7 at out58
    simpa only [q58,hg7value,row59] using out58
  have last58 : (row58 base v.val u.val).getD 6 0=scalar (base+58) :=
    (take_value _ _ 7 6 (by decide) q58).symm.trans
      (physical_seventh rows hc (base+58) (by omega))
  have last59 : (row59 base v.val u.val).getD 6 0=scalar (base+59) :=
    (take_value _ _ 7 6 (by decide) q59).symm.trans
      (physical_seventh rows hc (base+59) (by omega))
  have fifth59 : (Terminal57FiveHighSixthForward.row59 w.val x t f g).getD 4 0=
      (row59 base v.val u.val).getD 4 0 :=
    (take_value _ _ 6 4 (by decide) F.q59).symm.trans
      (take_value _ _ 7 4 (by decide) q59)
  have sixth59 : (Terminal57FiveHighSixthForward.row59 w.val x t f g).getD 5 0=
      (row59 base v.val u.val).getD 5 0 :=
    (take_value _ _ 6 5 (by decide) F.q59).symm.trans
      (take_value _ _ 7 5 (by decide) q59)
  have hc6 : h.val=scalarCarry (base+59) :=
    F.ccut.trans (physical_cut6 rows hc (base+59) (by omega))
  have pair := F.pair
  have future := F.future
  rw [fifth59,sixth59,hc6] at pair future
  exact physical_width_seven_excluded base v.val u hb p.vvalues parity joint
    last58 last59 pair future

theorem caps_phase57_five_high_width_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) (hw : width=7) : False := by
  have hc7 : capsB 7 rows=true := by simpa only [hw] using hc
  exact actual_width_seven_false rows hc7 base hb hfive hhigh

theorem caps_phase57_five_high_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) : 8≤width := by
  have lower := Terminal57FiveHighWidthSeven.caps_phase57_five_high_width_seven
    width rows hc base hb hfive hhigh
  have different : width≠7 := by
    intro hw
    exact caps_phase57_five_high_width_seven_excluded width rows hc base hb hfive hhigh hw
  omega

/-- The complete same-row incoming and forward witnesses remain available. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma : Fin 2) : Prop where
  prior : Terminal55SevenForwardJoin.ActualProfile width rows base m y v z u r s k
    A B a b e alpha beta gamma
  width_eight : 8≤width

theorem caps_phase57_five_high_width_eight_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal55SevenForwardJoin.caps_phase57_five_high_incoming_pair_profile
      width rows hc base hb hfive hhigh
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,{
    prior := p
    width_eight := caps_phase57_five_high_width_eight width rows hc base hb hfive hhigh }⟩

#print axioms caps_phase57_five_high_width_seven_excluded
#print axioms caps_phase57_five_high_width_eight
#print axioms caps_phase57_five_high_width_eight_profile
end W20ScalarT240.Terminal57FiveHighWidthEight
