import P196.W20ScalarT240.Terminal56SixSixteenSeventeenWidthNineAlgebra
import P196.W20ScalarT240.Terminal56SixSixteenSeventeenIncomingActual
import P196.W20ScalarT240.Terminal49HighWidthEightActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixSixteenSeventeenWidthNine
open ExceptionalPrefix ColumnNormalization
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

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

private theorem phase_edge (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤58) :
    edgeB 8 (base+s) (rows.getD (base+s) []) (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge 8 rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

private theorem width_eight_excluded
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,10])
    (h55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1) :
    False := by
  have edge55 := phase_edge rows hc base hb 55 (by decide)
  have p55 := edge_ports 8 (base+55) _ _ edge55
  have tail55 := caps_scalar_tail 8 rows hc (base+55) (phase_lt base 55 hb (by decide))
  change (rows.getD (base+55) []).getD 7 0=scalar (base+55) at tail55
  have full55 : (rows.getD (base+55) []).take 8=rows.getD (base+55) [] := by
    rw [←p55.1]
    simp
  have initial : rows.getD (base+55) []=row55 base := by
    calc
      _ = (rows.getD (base+55) []).take 8 := full55.symm
      _ = (rows.getD (base+55) []).take 7 ++ [(rows.getD (base+55) []).getD 7 0] :=
        take_succ_getD _ 7 (by rw [p55.1]; decide)
      _ = row55 base := by rw [q55,tail55]; rfl
  have q56 : row56 base=rows.getD (base+56) [] := by
    change Terminal49HighWidthEight.physicalNext 8 (base+55) (row55 base)=_
    rw [←initial]
    exact (Terminal49HighWidthEight.edge_next 8 (base+55) _ _
      (phase_edge rows hc base hb 55 (by decide))).symm
  have q57 : row57 base=rows.getD (base+57) [] := by
    change Terminal49HighWidthEight.physicalNext 8 (base+56) (row56 base)=_
    rw [q56]
    exact (Terminal49HighWidthEight.edge_next 8 (base+56) _ _
      (phase_edge rows hc base hb 56 (by decide))).symm
  have q58 : row58 base=rows.getD (base+58) [] := by
    change Terminal49HighWidthEight.physicalNext 8 (base+57) (row57 base)=_
    rw [q57]
    exact (Terminal49HighWidthEight.edge_next 8 (base+57) _ _
      (phase_edge rows hc base hb 57 (by decide))).symm
  have q59 : row59 base=rows.getD (base+59) [] := by
    change Terminal49HighWidthEight.physicalNext 8 (base+58) (row58 base)=_
    rw [q58]
    exact (Terminal49HighWidthEight.edge_next 8 (base+58) _ _
      (phase_edge rows hc base hb 58 (by decide))).symm
  have first : highCarryAt (row55 base) (scalarCarry (base+55)) 7=1 := by
    rw [←initial]
    exact h55
  have tail58 : (row58 base).getD 7 0=scalar (base+58) := by
    rw [q58]
    exact caps_scalar_tail 8 rows hc (base+58) (phase_lt base 58 hb (by decide))
  have tail59 : (row59 base).getD 7 0=scalar (base+59) := by
    rw [q59]
    exact caps_scalar_tail 8 rows hc (base+59) (phase_lt base 59 hb (by decide))
  rcases hb with rfl | rfl | rfl
  · exact boundary 0 first tail58 tail59
  · exact boundary 1 first tail58 tail59
  · exact boundary 2 first tail58 tail59

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ (j : Fin 3) (u v : Fin 19) (r : Fin 2)
    (z : Fin 14) (a b c d e f : Fin 2),
    Terminal56SixSixteenSeventeenIncoming.ActualProfile width rows base j u v r z a b c d e f
  width_nine : 9≤width

theorem caps_phase56_six_sixteen_seventeen_width_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    ActualProfile width rows base := by
  obtain ⟨j,u,v,r,z,a,b,c,d,e,f,p⟩ :=
    Terminal56SixSixteenSeventeenIncoming.caps_phase56_six_sixteen_seventeen_profile
      width rows hc base hb h56 h16 h17
  rcases p.selected with ⟨z10,a1,c0,q56,q57,q58,q59,q60,q61⟩
  have q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,8,8,10] := by
    simpa only [z10] using p.trace.q55
  have h55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1 :=
    p.trace.acut.symm.trans a1
  have hw9 : 9≤width := by
    by_cases h : 9≤width
    · exact h
    · have hw7 := p.trace.source.width_seven
      have widths : width=7 ∨ width=8 := by omega
      rcases widths with hw | hw
      · subst width
        have tail := caps_scalar_tail 7 rows hc (base+56)
          (phase_lt base 56 hb (by decide))
        change (rows.getD (base+56) []).getD 6 0=scalar (base+56) at tail
        have value : (rows.getD (base+56) []).getD 6 0=1 :=
          take_value _ _ 7 6 (by decide) q56
        have bad : 1=scalar (base+56) := value.symm.trans tail
        rcases hb with rfl | rfl | rfl <;> simp [scalar] at bad
      · subst width
        exact (width_eight_excluded rows hc base hb q55 h55).elim
  exact ⟨⟨j,u,v,r,z,a,b,c,d,e,f,p⟩,hw9⟩

theorem caps_phase56_six_sixteen_seventeen_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h16 : (rows.getD (base+56) []).getD 4 0=16)
    (h17 : (rows.getD (base+56) []).getD 5 0=17) :
    9≤width :=
  (caps_phase56_six_sixteen_seventeen_width_profile width rows hc base hb h56 h16 h17).width_nine

#print axioms caps_phase56_six_sixteen_seventeen_width_profile
#print axioms caps_phase56_six_sixteen_seventeen_width_nine
end W20ScalarT240.Terminal56SixSixteenSeventeenWidthNine
