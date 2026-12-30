import P196.W20ScalarT240.Terminal49HighWidthEightAlgebra
import P196.W20ScalarT240.Terminal49HighTenElevenActual
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal49HighWidthEight
open ColumnNormalization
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
    (hb : base=0 ∨ base=80 ∨ base=160) (s : Nat) (hs : s≤52) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

/-- An actual complete edge determines its physical successor. -/
theorem edge_next (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) :
    dst=physicalNext width t src := by
  by_cases hm : advance t=1
  · have h := he
    simp only [edgeB,if_pos hm,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa only [physicalNext,if_pos hm] using h.2.2.symm
  · have h := he
    simp only [edgeB,if_neg hm,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa only [physicalNext,if_neg hm] using h.2.1.symm

/-- All four complete rows are tied to the original cap and the same base. -/
theorem caps_physical_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    row50 width base (rows.getD (base+49) [])=rows.getD (base+50) [] ∧
    row51 width base (rows.getD (base+49) [])=rows.getD (base+51) [] ∧
    row52 width base (rows.getD (base+49) [])=rows.getD (base+52) [] ∧
    row53 width base (rows.getD (base+49) [])=rows.getD (base+53) [] := by
  have e49 : edgeB width (base+49) (rows.getD (base+49) [])
      (rows.getD (base+50) [])=true :=
    phase_edge width rows hc base hb 49 (by decide)
  have e50 : edgeB width (base+50) (rows.getD (base+50) [])
      (rows.getD (base+51) [])=true :=
    phase_edge width rows hc base hb 50 (by decide)
  have e51 : edgeB width (base+51) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true :=
    phase_edge width rows hc base hb 51 (by decide)
  have e52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true :=
    phase_edge width rows hc base hb 52 (by decide)
  have q50 : row50 width base (rows.getD (base+49) [])=
      rows.getD (base+50) [] :=
    (edge_next width (base+49) _ _ e49).symm
  have q51 : row51 width base (rows.getD (base+49) [])=
      rows.getD (base+51) [] := by
    change physicalNext width (base+50)
      (row50 width base (rows.getD (base+49) []))=rows.getD (base+51) []
    rw [q50]
    exact (edge_next width (base+50) _ _ e50).symm
  have q52 : row52 width base (rows.getD (base+49) [])=
      rows.getD (base+52) [] := by
    change physicalNext width (base+51)
      (row51 width base (rows.getD (base+49) []))=rows.getD (base+52) []
    rw [q51]
    exact (edge_next width (base+51) _ _ e51).symm
  have q53 : row53 width base (rows.getD (base+49) [])=
      rows.getD (base+53) [] := by
    change physicalNext width (base+52)
      (row52 width base (rows.getD (base+49) []))=rows.getD (base+53) []
    rw [q52]
    exact (edge_next width (base+52) _ _ e52).symm
  exact ⟨q50,q51,q52,q53⟩

/-- The saved physical predicate follows from four actual edges, with both
normalization exits and the same actual phase53 target. -/
theorem caps_pathB
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    pathB width base (rows.getD (base+49) [])=true := by
  obtain ⟨q50,q51,q52,q53⟩ := caps_physical_rows width rows hc base hb
  have e49 : edgeB width (base+49) (rows.getD (base+49) [])
      (rows.getD (base+50) [])=true :=
    phase_edge width rows hc base hb 49 (by decide)
  have e50 : edgeB width (base+50) (rows.getD (base+50) [])
      (rows.getD (base+51) [])=true :=
    phase_edge width rows hc base hb 50 (by decide)
  have e51 : edgeB width (base+51) (rows.getD (base+51) [])
      (rows.getD (base+52) [])=true :=
    phase_edge width rows hc base hb 51 (by decide)
  have e52 : edgeB width (base+52) (rows.getD (base+52) [])
      (rows.getD (base+53) [])=true :=
    phase_edge width rows hc base hb 52 (by decide)
  simp only [pathB,q50,q51,q52,q53,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨e49,e50⟩,e51⟩,e52⟩,entry53⟩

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

private theorem full_prefix (q p : List Nat) (n : Nat)
    (hl : q.length=n) (hpref : q.take n=p) : q=p := by
  simpa only [←hl,List.take_length] using hpref

private theorem base_index (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ b : Fin 3, base=80*b.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

/-- The two original prefixes force width at least eight. Every finite
certificate is applied to the complete actual phase49 row. -/
theorem caps_phase49_ten_eleven_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    8≤width := by
  have hw5 : 5≤width := caps_width_five width rows hc
  have h49 := (Terminal49HighTenEleven.caps_phase49_ten_eleven_rows
    width rows hc base hb entry49 entry53).1
  have hpath := caps_pathB width rows hc base hb entry53
  have ports49 := edge_ports width (base+49) _ _
    (phase_edge width rows hc base hb 49 (by decide))
  have len49 : (rows.getD (base+49) []).length=width := ports49.1
  have bound49 : ∀ x ∈ rows.getD (base+49) [], x≤18 := ports49.2.2.1
  obtain ⟨b,hb80⟩ := base_index base hb
  by_cases hw8 : 8≤width
  · exact hw8
  · have hcases : width=5 ∨ width=6 ∨ width=7 := by omega
    rcases hcases with rfl | rfl | rfl
    · have full49 := full_prefix _ _ 5 len49 h49
      have hp := hpath
      rw [full49,hb80] at hp
      have bad : (false : Bool)=true := (width_five b).symm.trans hp
      cases bad
    · obtain ⟨x,hnext⟩ := extend_prefix (rows.getD (base+49) [])
        [10,3,9,13,9] 5 (by omega) bound49 h49
      change (rows.getD (base+49) []).take 6=[10,3,9,13,9,x.val] at hnext
      have full49 := full_prefix _ _ 6 len49 hnext
      have hp := hpath
      rw [full49,hb80] at hp
      have bad : (false : Bool)=true := (width_six b x).symm.trans hp
      cases bad
    · obtain ⟨x,hnext⟩ := extend_prefix (rows.getD (base+49) [])
        [10,3,9,13,9] 5 (by omega) bound49 h49
      change (rows.getD (base+49) []).take 6=[10,3,9,13,9,x.val] at hnext
      obtain ⟨z,hlast⟩ := extend_prefix (rows.getD (base+49) [])
        [10,3,9,13,9,x.val] 6 (by omega) bound49 hnext
      change (rows.getD (base+49) []).take 7=[10,3,9,13,9,x.val,z.val] at hlast
      have full49 := full_prefix _ _ 7 len49 hlast
      have hp := hpath
      rw [full49,hb80] at hp
      have bad : (false : Bool)=true := (width_seven b x z).symm.trans hp
      cases bad

#print axioms edge_next
#print axioms caps_physical_rows
#print axioms caps_pathB
#print axioms caps_phase49_ten_eleven_width_eight
end W20ScalarT240.Terminal49HighWidthEight
