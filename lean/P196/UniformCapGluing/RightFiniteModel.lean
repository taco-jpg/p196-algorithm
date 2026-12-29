import P196.UniformCapGluing.RightColumnErasure

/-! A finite-model property for the actual 228-edge cap equations.
The alphabet contains the preceding coefficient and both actual cut carries.
The second bound preserves a specified mismatch between the two half-period roots.
No cap, non-114 cap, or unconditional half-period equality is asserted. -/
namespace N76RightFiniteModel
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing N76RightColumnErasure

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Nineteen coefficients and two actual carry bits at each of 228 clocks. -/
def profileBound : Nat := 76^228

private theorem right_shape (f : CapFrame) (c d v : Nat)
    (hf : Shape f) (hc : c≤1) : Shape (rightFrame f c d v) where
  lowIn := hc
  highIn := hf.highIn
  lowHead0 := hf.lowHead0
  lowHead1 := hf.lowHead1
  highLeft := rfl
  highRight := hf.highRight
  highSum := by
    simpa only [rightFrame,List.length_replicate] using hf.highSum
  targetSum := by
    simpa only [rightFrame,List.length_replicate] using hf.targetSum

private theorem carry_bound (rotation t : Nat) : sixCarry rotation t≤1 := by
  have hu := six_bound rotation t
  dsimp only [sixCarry]
  omega

/-- The familiar width-conservation argument, restricted to Shape/Accept.
This adapter supplies no new width-conservation classification. -/
private theorem accepted_length (f : CapFrame) (Q Z : List Nat)
    (hf : Shape f) (h : Accept f Q Z) : Z.length=Q.length := by
  have hh := selected_hi_length f Q hf
  have he := selected_end_length f Q hf
  have hl := selected_lo_length f Q hf
  have hs := hf.highSum
  have ht := hf.targetSum
  have eq := congrArg List.length h.2.2.1
  rw [frameWindow_operands] at eq
  simp only [List.length_zipWith,lowOperand,highOperand,List.length_append,
    List.length_reverse,digits_length] at eq
  rw [hh,he,hl] at eq
  omega

private theorem common_width (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) : ∀ t,t<228→(R t).length=(R 0).length := by
  have edge : ∀ t,t<228→(R ((t+1)%228)).length=(R t).length := by
    intro t ht
    have eq := accepted_length
      (rightFrame (tableFrame (t%76)) (sixCarry rotation t)
        (sixDigit rotation t) (sixValue rotation ((t+1)%228)))
      ([sixValue rotation t,sixValue rotation t]++R t)
      ([sixValue rotation ((t+1)%228),sixValue rotation ((t+1)%228)]++
        R ((t+1)%228))
      (right_shape _ _ _ _ (table_shape _ (Nat.mod_lt _ (by decide)))
        (carry_bound rotation t)) (h t ht)
    simp only [List.length_append,List.length_cons,List.length_nil] at eq
    omega
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have he := edge t (by omega)
    rw [Nat.mod_eq_of_lt ht] at he
    exact he.trans (ih (by omega))

private theorem row_bound (R : Nat → List Nat) (rotation t : Nat)
    (h : Right228 R rotation) (ht : t<228) :
    ∀ x∈R t,x≤18 := by
  intro x hx
  exact (h t ht).1 x (List.mem_append.mpr (Or.inr hx))

private theorem getD_bound (Q : List Nat) :
    (∀ x∈Q,x≤18)→∀ p,Q.getD p 0≤18 := by
  induction Q with
  | nil => intro _ p; simp
  | cons a Q ih =>
    intro hq p
    cases p with
    | zero => exact hq a (by simp)
    | succ p => exact ih (fun x hx => hq x (by simp [hx])) p

private theorem prefix_exit_bound (R : Nat → List Nat) (rotation p t : Nat)
    (h : Right228 R rotation) (ht : t<228) :
    exitCarry ((R t).take (p+1)) (sixCarry rotation t)≤1 :=
  exit_bound _ _ (carry_bound rotation t)
    (by
      intro x hx
      have full : x∈(R t).take (p+1)++(R t).drop (p+1) :=
        List.mem_append.mpr (Or.inl hx)
      rw [List.take_append_drop] at full
      exact row_bound R rotation t h ht x full)

private theorem suffix_exit_bound (R : Nat → List Nat) (rotation p t : Nat)
    (h : Right228 R rotation) (ht : t<228) :
    exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn≤1 :=
  exit_bound _ _ (table_shape _ (Nat.mod_lt _ (by decide))).highIn
    (by
      intro x hx
      have full : x∈(R t).take (p+1)++(R t).drop (p+1) :=
        List.mem_append.mpr (Or.inr (List.mem_reverse.mp hx))
      rw [List.take_append_drop] at full
      exact row_bound R rotation t h ht x full)

private def symbol (R : Nat → List Nat) (rotation p t : Nat) : Nat :=
  4*(R t).getD p 0 +
    2*exitCarry ((R t).take (p+1)) (sixCarry rotation t) +
    exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn

private theorem symbol_bound (R : Nat → List Nat) (rotation p t : Nat)
    (h : Right228 R rotation) (ht : t<228) : symbol R rotation p t<76 := by
  have ha := getD_bound (R t) (row_bound R rotation t h ht) p
  have hl := prefix_exit_bound R rotation p t h ht
  have hh := suffix_exit_bound R rotation p t h ht
  dsimp only [symbol]
  omega

private def encode (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n+76*encode f n

private theorem encode_bound (n : Nat) (f : Nat → Nat) :
    (∀ t,t<n→f t<76)→encode f n<76^n := by
  induction n with
  | zero => intro _; simp only [encode,Nat.pow_zero]; omega
  | succ n ih =>
    intro hf
    have he := ih (fun t ht => hf t (by omega))
    have ht := hf n (by omega)
    rw [encode,Nat.pow_succ]
    omega

private theorem encode_injective (n : Nat) (f g : Nat → Nat) :
    (∀ t,t<n→f t<76)→(∀ t,t<n→g t<76)→
      encode f n=encode g n→∀ t,t<n→f t=g t := by
  induction n with
  | zero => intro _ _ _ t ht; omega
  | succ n ih =>
    intro hf hg he
    have hfn := hf n (by omega)
    have hgn := hg n (by omega)
    have eq := he
    change f n+76*encode f n=g n+76*encode g n at eq
    have heads : f n=g n := by omega
    have tails : encode f n=encode g n := by omega
    intro t ht
    by_cases hn : t<n
    · exact ih (fun i hi => hf i (by omega))
        (fun i hi => hg i (by omega)) tails t hn
    · have htn : t=n := by omega
      subst t
      exact heads

private def code (R : Nat → List Nat) (rotation p : Nat) : Nat :=
  encode (symbol R rotation p) 228

private theorem code_bound (R : Nat → List Nat) (rotation p : Nat)
    (h : Right228 R rotation) : code R rotation p<profileBound :=
  encode_bound 228 _ (fun t ht => symbol_bound R rotation p t h ht)

private theorem code_eq_profiles (R : Nat → List Nat) (rotation p q : Nat)
    (h : Right228 R rotation) (he : code R rotation p=code R rotation q) :
    (∀ t,t<228→(R t).getD p 0=(R t).getD q 0) ∧
    (∀ t,t<228→
      exitCarry ((R t).take (p+1)) (sixCarry rotation t)=
        exitCarry ((R t).take (q+1)) (sixCarry rotation t)) ∧
    (∀ t,t<228→
      exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn=
        exitCarry ((R t).drop (q+1)).reverse (tableFrame (t%76)).highIn) := by
  have hs := encode_injective 228 _ _
    (fun t ht => symbol_bound R rotation p t h ht)
    (fun t ht => symbol_bound R rotation q t h ht) he
  have joint : ∀ t,t<228→
      (R t).getD p 0=(R t).getD q 0 ∧
      exitCarry ((R t).take (p+1)) (sixCarry rotation t)=
        exitCarry ((R t).take (q+1)) (sixCarry rotation t) ∧
      exitCarry ((R t).drop (p+1)).reverse (tableFrame (t%76)).highIn=
        exitCarry ((R t).drop (q+1)).reverse (tableFrame (t%76)).highIn := by
    intro t ht
    have eq := hs t ht
    have lp := prefix_exit_bound R rotation p t h ht
    have lq := prefix_exit_bound R rotation q t h ht
    have hp := suffix_exit_bound R rotation p t h ht
    have hq := suffix_exit_bound R rotation q t h ht
    dsimp only [symbol] at eq
    omega
  exact ⟨fun t ht => (joint t ht).1,
    fun t ht => (joint t ht).2.1,fun t ht => (joint t ht).2.2⟩

/-- Elementary finite pigeonhole bound, with no finite-set enumeration. -/
private theorem bounded_injective_length (n m : Nat) (f : Nat → Nat) :
    (∀ i,i<m→f i<n)→
      (∀ i j,i<m→j<m→f i=f j→i=j)→m≤n := by
  classical
  induction n generalizing m f with
  | zero =>
    intro hb _hi
    by_cases hm : m=0
    · omega
    · have hz := hb 0 (by omega)
      omega
  | succ n ih =>
    intro hb hi
    by_cases he : ∃ k,k<m ∧ f k=n
    · obtain ⟨k,hk,hkn⟩ := he
      let skipIndex := fun j : Nat => if j<k then j else j+1
      have index_range : ∀ j,j<m-1→skipIndex j<m := by
        intro j hj
        dsimp only [skipIndex]
        split <;> omega
      have avoids : ∀ j,skipIndex j≠k := by
        intro j
        dsimp only [skipIndex]
        split <;> omega
      have injective : ∀ i j,skipIndex i=skipIndex j→i=j := by
        intro i j hij
        dsimp only [skipIndex] at hij
        split at hij <;> split at hij <;> omega
      have smaller : m-1≤n := by
        apply ih (m-1) (fun j => f (skipIndex j))
        · intro j hj
          have hjb := hb (skipIndex j) (index_range j hj)
          have hne : f (skipIndex j)≠n := by
            intro eq
            have same := hi (skipIndex j) k (index_range j hj) hk (eq.trans hkn.symm)
            exact avoids j same
          omega
        · intro i j hi' hj' eq
          exact injective i j
            (hi (skipIndex i) (skipIndex j) (index_range i hi') (index_range j hj') eq)
      omega
    · have smaller : m≤n := by
        apply ih m f
        · intro i hi'
          have hib := hb i hi'
          have hne : f i≠n := by
            intro eq
            exact he ⟨i,hi',eq⟩
          omega
        · exact hi
      omega

/-- Every cap minimal in phase-zero width has at most 76^228 columns.
The bound counts complete actual profiles, not independent carry choices. -/
theorem right228_minimal_width_bound
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (hmin : ∀ S : Nat → List Nat,Right228 S rotation→(R 0).length≤(S 0).length) :
    ∀ t,t<228→(R t).length≤profileBound := by
  have width := common_width R rotation h
  have separated : ∀ p q,p<q→q<(R 0).length→
      code R rotation p=code R rotation q→False := by
    intro p q hpq hq he
    exact right228_minimal_profiles_distinct R rotation p q h hmin hpq
      (fun t ht => by rw [width t ht]; exact hq)
      (code_eq_profiles R rotation p q h he)
  have inj : ∀ p q,p<(R 0).length→q<(R 0).length→
      code R rotation p=code R rotation q→p=q := by
    intro p q hp hq he
    by_cases hpq : p<q
    · exact False.elim (separated p q hpq hq he)
    · by_cases hqp : q<p
      · exact False.elim (separated q p hqp hp he.symm)
      · omega
  have bound := bounded_injective_length profileBound (R 0).length
    (code R rotation) (fun p _ => code_bound R rotation p h) inj
  intro t ht
  rw [width t ht]
  exact bound

private theorem finite_minimum (P : Nat → Prop) (n : Nat) :
    (∃ k,k≤n ∧ P k)→∃ m,P m ∧ ∀ k,P k→m≤k := by
  classical
  induction n with
  | zero =>
    intro hex
    obtain ⟨k,hk,hp⟩ := hex
    have hk0 : k=0 := by omega
    subst k
    exact ⟨0,hp,fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    intro hex
    by_cases smaller : ∃ k,k≤n ∧ P k
    · exact ih smaller
    · obtain ⟨k,hk,hp⟩ := hex
      have hkn : k=n+1 := by
        by_cases hle : k≤n
        · exact False.elim (smaller ⟨k,hle,hp⟩)
        · omega
      refine ⟨k,hp,?_⟩
      intro j hj
      by_cases hjn : j≤n
      · exact False.elim (smaller ⟨j,hjn,hj⟩)
      · omega

private theorem minimal_row_witness (P : (Nat → List Nat) → Prop)
    (R : Nat → List Nat) (hR : P R) :
    ∃ S,P S ∧ ∀ T,P T→(S 0).length≤(T 0).length := by
  obtain ⟨m,hm,hmin⟩ := finite_minimum
    (fun n => ∃ S,P S ∧ (S 0).length=n) (R 0).length
    ⟨(R 0).length,Nat.le_refl _,R,hR,rfl⟩
  obtain ⟨S,hS,hs⟩ := hm
  refine ⟨S,hS,?_⟩
  intro T ht
  rw [hs]
  exact hmin (T 0).length ⟨T,ht,rfl⟩

/-- An actual cap has a no-wider actual cap within the finite profile bound.
The supplied cap remains a premise; this theorem constructs no cap from nothing. -/
theorem right228_bounded_witness
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation) :
    ∃ S,Right228 S rotation ∧
      (∀ t,t<228→(S t).length≤profileBound) ∧
      (∀ t,t<228→(S t).length≤(R t).length) := by
  obtain ⟨S,hS,hmin⟩ := minimal_row_witness (fun T => Right228 T rotation) R h
  refine ⟨S,hS,right228_minimal_width_bound S rotation hS hmin,?_⟩
  intro t ht
  rw [common_width S rotation hS t ht,common_width R rotation h t ht]
  exact hmin R h

theorem right228_exists_iff_bounded (rotation : Nat) :
    (∃ R,Right228 R rotation) ↔
      ∃ R,Right228 R rotation ∧ ∀ t,t<228→(R t).length≤profileBound := by
  constructor
  · rintro ⟨R,hR⟩
    obtain ⟨S,hS,hb,_⟩ := right228_bounded_witness R rotation hR
    exact ⟨S,hS,hb⟩
  · rintro ⟨R,hR,_⟩
    exact ⟨R,hR⟩

private theorem erase_front_cell (Q : List Nat) (p q k : Nat)
    (hp : p<Q.length) (hk : k≤p) :
    (Q.take (p+1)++Q.drop (q+1)).getD k 0=Q.getD k 0 := by
  have hlen : (Q.take (p+1)).length=p+1 :=
    List.length_take_of_le (by omega)
  have hleft : k<(Q.take (p+1)).length := by rw [hlen]; omega
  have htake : k<p+1 := by omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hleft,List.getElem?_take_of_lt htake]

private theorem erase_back_cell (Q : List Nat) (p q k : Nat)
    (hpq : p<q) (hq : q<Q.length) (hk : q<k) :
    (Q.take (p+1)++Q.drop (q+1)).getD (k-(q-p)) 0=Q.getD k 0 := by
  have hlen : (Q.take (p+1)).length=p+1 :=
    List.length_take_of_le (by omega)
  have hn : (Q.take (p+1)).length≤k-(q-p) := by rw [hlen]; omega
  have idx : q+1+(k-(q-p)-(p+1))=k := by omega
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right hn,hlen,List.getElem?_drop,idx]

/-- Erasing away from a fixed mismatch cannot turn the two roots into equal rows.
The disjunction is precisely what protects the chosen coordinate. -/
theorem erase_preserves_root_mismatch
    (R : Nat → List Nat) (p q k : Nat) (hpq : p<q)
    (hq0 : q<(R 0).length) (hq114 : q<(R 114).length)
    (hsafe : q<k ∨ k≤p)
    (hne : (R 0).getD k 0≠(R 114).getD k 0) :
    (R 0).take (p+1)++(R 0).drop (q+1) ≠
      (R 114).take (p+1)++(R 114).drop (q+1) := by
  intro eq
  rcases hsafe with hafter | hbefore
  · have cell := congrArg (fun Q : List Nat => Q.getD (k-(q-p)) 0) eq
    change ((R 0).take (p+1)++(R 0).drop (q+1)).getD (k-(q-p)) 0=
      ((R 114).take (p+1)++(R 114).drop (q+1)).getD (k-(q-p)) 0 at cell
    rw [erase_back_cell (R 0) p q k hpq hq0 hafter,
      erase_back_cell (R 114) p q k hpq hq114 hafter] at cell
    exact hne cell
  · have cell := congrArg (fun Q : List Nat => Q.getD k 0) eq
    change ((R 0).take (p+1)++(R 0).drop (q+1)).getD k 0=
      ((R 114).take (p+1)++(R 114).drop (q+1)).getD k 0 at cell
    rw [erase_front_cell (R 0) p q k (by omega) hbefore,
      erase_front_cell (R 114) p q k (by omega) hbefore] at cell
    exact hne cell

private theorem root_mismatch_coordinate (R : Nat → List Nat) (rotation : Nat)
    (h : Right228 R rotation) (hne : R 0≠R 114) :
    ∃ k,k<(R 0).length ∧ (R 0).getD k 0≠(R 114).getD k 0 := by
  classical
  apply Classical.byContradiction
  intro no
  apply hne
  apply List.ext_getElem
  · exact (common_width R rotation h 114 (by decide)).symm
  · intro k hk hj
    have eq : (R 0).getD k 0=(R 114).getD k 0 := by
      apply Classical.byContradiction
      intro different
      exact no ⟨k,hk,different⟩
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk,
      List.getElem?_eq_getElem hj,Option.getD_some] using eq

private def markedCode (R : Nat → List Nat) (rotation k p : Nat) : Nat :=
  2*code R rotation p+(if p<k then 0 else 1)

private theorem marked_bound (R : Nat → List Nat) (rotation k p : Nat)
    (h : Right228 R rotation) : markedCode R rotation k p<2*profileBound := by
  have hc := code_bound R rotation p h
  dsimp only [markedCode]
  split <;> omega

private theorem marked_eq (R : Nat → List Nat) (rotation k p q : Nat)
    (he : markedCode R rotation k p=markedCode R rotation k q) :
    code R rotation p=code R rotation q ∧ (q<k ∨ k≤p) := by
  dsimp only [markedCode] at he
  by_cases hp : p<k <;> by_cases hq : q<k <;>
    simp only [hp,hq,ite_true,ite_false] at he <;> omega

/-- A width-minimal actual cap with unequal half-period roots has at most
twice the profile bound. A marked side of a fixed mismatch prevents every
permitted erasure from destroying that mismatch. -/
theorem right228_non114_minimal_width_bound
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (hne : R 0≠R 114)
    (hmin : ∀ S : Nat → List Nat,Right228 S rotation→S 0≠S 114→
      (R 0).length≤(S 0).length) :
    ∀ t,t<228→(R t).length≤2*profileBound := by
  obtain ⟨k,_hk,hdiff⟩ := root_mismatch_coordinate R rotation h hne
  have width := common_width R rotation h
  have separated : ∀ p q,p<q→q<(R 0).length→
      markedCode R rotation k p=markedCode R rotation k q→False := by
    intro p q hpq hq he
    obtain ⟨hc,hsafe⟩ := marked_eq R rotation k p q he
    obtain ⟨hcoeff,hlow,hhigh⟩ := code_eq_profiles R rotation p q h hc
    have allwidth : ∀ t,t<228→q<(R t).length := by
      intro t ht
      rw [width t ht]
      exact hq
    obtain ⟨shorter,strict⟩ := right228_erase_equal_cut_profiles R rotation p q h
      hpq allwidth hcoeff hlow hhigh
    have remains := erase_preserves_root_mismatch R p q k hpq
      (allwidth 0 (by decide)) (allwidth 114 (by decide)) hsafe hdiff
    have minimal := hmin (fun t => (R t).take (p+1)++(R t).drop (q+1))
      shorter remains
    have smaller := strict 0 (by decide)
    change (R 0).length≤((R 0).take (p+1)++(R 0).drop (q+1)).length at minimal
    omega
  have inj : ∀ p q,p<(R 0).length→q<(R 0).length→
      markedCode R rotation k p=markedCode R rotation k q→p=q := by
    intro p q hp hq he
    by_cases hpq : p<q
    · exact False.elim (separated p q hpq hq he)
    · by_cases hqp : q<p
      · exact False.elim (separated q p hqp hp he.symm)
      · omega
  have bound := bounded_injective_length (2*profileBound) (R 0).length
    (markedCode R rotation k) (fun p _ => marked_bound R rotation k p h) inj
  intro t ht
  rw [width t ht]
  exact bound

/-- Any actual non-114 cap has a no-wider actual non-114 cap in a finite domain. -/
theorem right228_non114_bounded_witness
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (hne : R 0≠R 114) :
    ∃ S,Right228 S rotation ∧ S 0≠S 114 ∧
      (∀ t,t<228→(S t).length≤2*profileBound) ∧
      (∀ t,t<228→(S t).length≤(R t).length) := by
  obtain ⟨S,⟨hS,hneS⟩,hmin⟩ :=
    minimal_row_witness (fun T => Right228 T rotation ∧ T 0≠T 114) R ⟨h,hne⟩
  refine ⟨S,hS,hneS,right228_non114_minimal_width_bound S rotation hS hneS
    (fun T ht hn => hmin T ⟨ht,hn⟩),?_⟩
  intro t ht
  rw [common_width S rotation hS t ht,common_width R rotation h t ht]
  exact hmin R ⟨h,hne⟩

theorem right228_non114_exists_iff_bounded (rotation : Nat) :
    (∃ R,Right228 R rotation ∧ R 0≠R 114) ↔
      ∃ R,Right228 R rotation ∧ R 0≠R 114 ∧
        ∀ t,t<228→(R t).length≤2*profileBound := by
  constructor
  · rintro ⟨R,hR,hn⟩
    obtain ⟨S,hS,hne,hb,_⟩ := right228_non114_bounded_witness R rotation hR hn
    exact ⟨S,hS,hne,hb⟩
  · rintro ⟨R,hR,hn,_⟩
    exact ⟨R,hR,hn⟩

/-- A proof of root equality for every cap inside the explicit finite bound
would prove the genuine half-period conclusion for every actual cap.
No such finite-domain equality proof is supplied here. -/
theorem right228_halves_of_bounded_root_equality (rotation : Nat)
    (hsmall : ∀ S : Nat → List Nat,Right228 S rotation→
      (S 0).length≤2*profileBound→S 0=S 114)
    (R : Nat → List Nat) (h : Right228 R rotation) :
    Right114 R rotation ∧ ∀ t,t<114→R t=R (t+114) := by
  have he : R 0=R 114 := by
    apply Classical.byContradiction
    intro different
    obtain ⟨S,hS,hne,hb,_⟩ := right228_non114_bounded_witness R rotation h different
    exact hne (hsmall S hS (hb 0 (by decide)))
  exact ⟨right114_of_middle_eq R rotation h he,
    right228_halves_of_root_eq R rotation h he⟩

end N76RightFiniteModel

#print axioms N76RightFiniteModel.right228_minimal_width_bound
#print axioms N76RightFiniteModel.right228_bounded_witness
#print axioms N76RightFiniteModel.right228_exists_iff_bounded
#print axioms N76RightFiniteModel.erase_preserves_root_mismatch
#print axioms N76RightFiniteModel.right228_non114_minimal_width_bound
#print axioms N76RightFiniteModel.right228_non114_bounded_witness
#print axioms N76RightFiniteModel.right228_non114_exists_iff_bounded
#print axioms N76RightFiniteModel.right228_halves_of_bounded_root_equality
