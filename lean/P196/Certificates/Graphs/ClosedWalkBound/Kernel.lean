import P196.Certificates.Graphs.ClosedWalkBound.Determinant
import P196.Certificates.Graphs.FiniteArithmetic.Finite

/-! A maximal nonzero minor gives either full rank or an explicit integer
kernel direction. In particular no dimension or nullspace assertion is assumed. -/

namespace PaperClosedWalkBound

theorem bounded_max_exists (P : Nat → Prop) (B : Nat)
    (h : ∃ n, n≤B ∧ P n) :
    ∃ n, n≤B ∧ P n ∧ ∀ m, m≤B → P m → m≤n := by
  classical
  induction B with
  | zero =>
    obtain ⟨n,hn,hp⟩ := h
    have he : n=0 := by omega
    subst n
    exact ⟨0,by omega,hp,by intro m hm _; omega⟩
  | succ B ih =>
    by_cases hp : P (B+1)
    · exact ⟨B+1,by omega,hp,by intro m hm _; exact hm⟩
    · have hh : ∃ n, n≤B ∧ P n := by
        obtain ⟨n,hn,hpn⟩ := h
        have hne : n≠B+1 := by intro he; exact hp (he ▸ hpn)
        exact ⟨n,by omega,hpn⟩
      obtain ⟨n,hn,hpn,hmax⟩ := ih hh
      refine ⟨n,by omega,hpn,?_⟩
      intro m hm hpm
      have hne : m≠B+1 := by intro he; exact hp (he ▸ hpm)
      exact hmax m (by omega) hpm

def basis (j : Nat) (c : Nat) : Int := if c=j then 1 else 0

theorem basis_expansion (cols : List Nat) (hn : cols.Nodup)
    (f : Nat → Int) (c : Nat) (hc : c∈cols) :
    sumOn cols (fun j => f j*basis j c)=f c := by
  rw [sumOn_congr _ _ (fun j => if j=c then f c else 0)]
  · rw [sumOn_single _ hn,if_pos hc]
  · intro j _
    by_cases he : j=c
    · subst j; simp [basis]
    · simp [basis,he,Ne.symm he]

def cofactors (A : Nat → Nat → Int) (rows cols : List Nat) (j : Nat) : Int :=
  detRows (basis j::rows.map A) cols

theorem cofactor_expansion (A : Nat → Nat → Int) (rows cols allCols : List Nat)
    (hn : allCols.Nodup) (hs : cols⊆allCols) (f : Nat → Int) :
    detRows (f::rows.map A) cols =
      sumOn allCols (fun j => f j*cofactors A rows cols j) := by
  have hh := detRows_congr_row [] (rows.map A) f
    (fun c => sumOn allCols (fun j => f j*basis j c)) cols
    (by intro c hc; exact (basis_expansion allCols hn f c (hs hc)).symm)
  simp only [List.nil_append] at hh
  rw [hh]
  exact detRows_sum [] (rows.map A) allCols basis f cols

theorem cofactor_head (A : Nat → Nat → Int) (rows cols : List Nat)
    (j : Nat) (hj : j∉cols) : cofactors A rows (j::cols) j=det A rows cols := by
  unfold cofactors detRows
  rw [det,contract]
  have hh : contract (basis j) (fun ts => det (fun f c => f c) (rows.map A) (j::ts)) cols=0 := by
    rw [contract_congr_coeff (basis j) (fun _ => 0) _ cols (by
      intro c hc
      have hne : c≠j := by intro he; exact hj (he ▸ hc)
      simp [basis,hne]),contract_zero_coeff]
  rw [hh]
  simpa [basis,detRows] using detRows_map A rows cols

structure Minor (A : Nat → Nat → Int) (rows cols is js : List Nat) : Prop where
  rows_nodup : is.Nodup
  cols_nodup : js.Nodup
  rows_subset : is⊆rows
  cols_subset : js⊆cols
  square : is.length=js.length
  nonzero : det A is js≠0

theorem empty_minor (A : Nat → Nat → Int) (rows cols : List Nat) :
    Minor A rows cols [] [] := by
  exact ⟨by simp,by simp,by simp,by simp,rfl,by simp [det]⟩

theorem maximal_minor (A : Nat → Nat → Int) (rows cols : List Nat) :
    ∃ is js, Minor A rows cols is js ∧
      ∀ us vs, Minor A rows cols us vs → vs.length≤js.length := by
  let P (n : Nat) := ∃ is js, Minor A rows cols is js ∧ js.length=n
  have hp : ∃ n, n≤cols.length ∧ P n :=
    ⟨0,by omega,[],[],empty_minor A rows cols,rfl⟩
  obtain ⟨n,_,⟨is,js,hm,hlen⟩,hmax⟩ := bounded_max_exists P cols.length hp
  refine ⟨is,js,hm,?_⟩
  intro us vs hv
  rw [hlen]
  exact hmax vs.length
    (PaperFiniteArithmetic.nodup_subset_length vs cols hv.cols_nodup hv.cols_subset)
    ⟨us,vs,hv,rfl⟩

theorem full_minor_or_kernel (A : Nat → Nat → Int) (rows cols : List Nat)
    (hn : cols.Nodup) :
    (∃ is js, Minor A rows cols is js ∧ cols⊆js ∧ js.length=cols.length) ∨
    (∃ v : Nat → Int, (∃ j, j∈cols ∧ v j≠0) ∧
      ∀ r, r∈rows → sumOn cols (fun c => A r c*v c)=0) := by
  classical
  obtain ⟨is,js,hm,hmax⟩ := maximal_minor A rows cols
  by_cases hcover : cols⊆js
  · left
    exact ⟨is,js,hm,hcover,Nat.le_antisymm
      (PaperFiniteArithmetic.nodup_subset_length js cols hm.cols_nodup hm.cols_subset)
      (PaperFiniteArithmetic.nodup_subset_length cols js hn hcover)⟩
  · right
    have hj : ∃ j, j∈cols ∧ j∉js := by
      apply Classical.byContradiction
      intro hh
      apply hcover
      intro j hj
      apply Classical.byContradiction
      intro hj'
      exact hh ⟨j,hj,hj'⟩
    obtain ⟨j,hjc,hjj⟩ := hj
    have hcN : (j::js).Nodup := List.nodup_cons.mpr ⟨hjj,hm.cols_nodup⟩
    have hcS : j::js⊆cols := by
      intro c hc
      rcases List.mem_cons.mp hc with he | ht
      · exact he ▸ hjc
      · exact hm.cols_subset ht
    refine ⟨cofactors A is (j::js),⟨j,hjc,?_⟩,?_⟩
    · rw [cofactor_head A is js j hjj]
      exact hm.nonzero
    · intro r hr
      have he := cofactor_expansion A is (j::js) cols hn hcS (A r)
      have hd : detRows (A r::is.map A) (j::js)=det A (r::is) (j::js) :=
        detRows_map A (r::is) (j::js)
      rw [hd] at he
      rw [←he]
      by_cases hri : r∈is
      · exact det_duplicate_insert A [] is r (j::js) (Or.inr hri)
      · apply Classical.byContradiction
        intro hne
        have hm' : Minor A rows cols (r::is) (j::js) :=
          ⟨List.nodup_cons.mpr ⟨hri,hm.rows_nodup⟩,hcN,
            (by intro k hk; rcases List.mem_cons.mp hk with he | ht
                · exact he ▸ hr
                · exact hm.rows_subset ht),hcS,
            (by simp only [List.length_cons,hm.square]),hne⟩
        have hl := hmax (r::is) (j::js) hm'
        simp only [List.length_cons] at hl
        omega

end PaperClosedWalkBound
