import P196.W20ScalarT240.Terminal49HighWidthNineAlgebra
import P196.W20ScalarT240.Terminal49HighWidthEightActual

namespace W20ScalarT240.Terminal49HighWidthNine
open ColumnNormalization Terminal49HighWidthEight
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (s : Nat) (hs : s≤53) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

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

private theorem extend_prefix
    (q p : List Nat) (n : Nat) (hn : n<q.length)
    (hbound : ∀ x ∈ q, x≤18) (hpref : q.take n=p) :
    ∃ x : Fin 19, q.take (n+1)=p++[x.val] := by
  let x := q.getD n 0
  have hnext := take_succ_getD q n hn
  have hm : x ∈ q.take (n+1) := by
    rw [hnext]
    simp [x]
  have hx : x≤18 := hbound x (List.mem_of_mem_take hm)
  refine ⟨⟨x,by omega⟩,?_⟩
  simpa only [hpref] using hnext

/-- The complete width-eight phase49 row is reconstructed using the accepted scalar tail. -/
theorem caps_width_eight_source49
    (rows : List (List Nat)) (hc : capsB 8 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    ∃ x y : Fin 19, rows.getD (base+49) []=source49 base x y := by
  have h49 := (Terminal49HighTenEleven.caps_phase49_ten_eleven_rows
    8 rows hc base hb entry49 entry53).1
  have ports := edge_ports 8 (base+49) _ _
    (phase_edge 8 rows hc base hb 49 (by decide))
  have hl : (rows.getD (base+49) []).length=8 := ports.1
  have hbound : ∀ x ∈ rows.getD (base+49) [], x≤18 := ports.2.2.1
  obtain ⟨x,h6⟩ := extend_prefix (rows.getD (base+49) [])
    [10,3,9,13,9] 5 (by omega) hbound h49
  change (rows.getD (base+49) []).take 6=[10,3,9,13,9,x.val] at h6
  obtain ⟨y,h7⟩ := extend_prefix (rows.getD (base+49) [])
    [10,3,9,13,9,x.val] 6 (by omega) hbound h6
  change (rows.getD (base+49) []).take 7=[10,3,9,13,9,x.val,y.val] at h7
  have h8 := take_succ_getD (rows.getD (base+49) []) 7 (by omega)
  rw [h7] at h8
  change (rows.getD (base+49) []).take 8=
    [10,3,9,13,9,x.val,y.val,(rows.getD (base+49) []).getD 7 0] at h8
  have htail := caps_scalar_tail 8 rows hc (base+49) (by omega)
  change (rows.getD (base+49) []).getD 7 0=scalar (base+49) at htail
  rw [htail] at h8
  refine ⟨x,y,?_⟩
  simpa only [←hl,List.take_length,source49] using h8

/-- The original SAME-row high49/53 caller forces width at least nine.
The width-eight contradiction uses the actual phase53 edge and the
accepted global scalar tail at both actual phases53 and54. -/
theorem caps_phase49_ten_eleven_width_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    9≤width := by
  have hw8 := caps_phase49_ten_eleven_width_eight
    width rows hc base hb entry49 entry53
  by_cases hw9 : 9≤width
  · exact hw9
  · have hw : width=8 := by omega
    subst width
    obtain ⟨x,y,h49⟩ := caps_width_eight_source49 rows hc base hb entry49 entry53
    have hp := caps_pathB 8 rows hc base hb entry53
    rw [h49] at hp
    have q53 := (caps_physical_rows 8 rows hc base hb).2.2.2
    rw [h49] at q53
    have e53 : edgeB 8 (base+53) (rows.getD (base+53) [])
        (rows.getD (base+54) [])=true :=
      phase_edge 8 rows hc base hb 53 (by decide)
    have q54 : row54 base x y=rows.getD (base+54) [] := by
      dsimp only [row54]
      rw [q53]
      exact (edge_next 8 (base+53) _ _ e53).symm
    have he : edgeB 8 (base+53)
        (row53 8 base (source49 base x y)) (row54 base x y)=true := by
      rw [q53,q54]
      exact e53
    have ht53 : tailDigit 8 (row53 8 base (source49 base x y))=
        scalar (base+53) := by
      rw [q53]
      exact caps_scalar_tail 8 rows hc (base+53) (by omega)
    have ht54 : tailDigit 8 (row54 base x y)=scalar (base+54) := by
      rw [q54]
      exact caps_scalar_tail 8 rows hc (base+54) (by omega)
    have hbfin : ∃ b : Fin 3, base=80*b.val := by
      rcases hb with rfl | rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    obtain ⟨b,hb80⟩ := hbfin
    rw [hb80] at hp he ht53 ht54
    exact (width_eight b x y hp he ht53 ht54).elim

#print axioms caps_width_eight_source49
#print axioms caps_phase49_ten_eleven_width_nine
end W20ScalarT240.Terminal49HighWidthNine
