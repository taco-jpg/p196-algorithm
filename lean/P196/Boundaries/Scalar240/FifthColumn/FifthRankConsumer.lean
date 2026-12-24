import P196.Boundaries.Scalar240.FourthColumn.FourthGraph
import P196.Boundaries.Scalar240.FifthColumn.FifthPhysical
import P196.Boundaries.Scalar240.FifthColumn.FifthRankData
import P196.Certificates.Graphs.DeletionRank

/-! UNVERIFIED DRAFT.
Actual240-row consumer of the separately checked sparse rank certificate.
Node acceptance and rank-zero membership are distinct explicit hypotheses;
neither is introduced as an axiom. No cap-word period12 is assumed. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option Elab.async false

attribute [local irreducible] fourthStages fourthDomain fifthPackedData

/-- The pending finite node certificate, over exactly the old Fourth seed. -/
def FifthNodeCertificate : Prop :=
  ∀ p : Fin 12, ∀ a : Nat, a∈fourthDomain 8 p.val →
    ∀ w : Fin 19, fifthNodeOK p.val (19*a+w.val)=true

/-- Separate literal lookup certificate for the FULL Fifth code.
Symbolic maps of this full domain need no repeated rank lookup proof. -/
def FifthRankZeroCertificate (domains : Nat → List Nat) : Prop :=
  ∀ p : Fin 12, ∀ a : Nat, a∈fourthDomain 8 p.val →
    ∀ w : Fin 19, fifthDeletionRank p.val (19*a+w.val)=0 →
      19*a+w.val∈domains p.val

def fifthRowCode (width : Nat) (rows : List (List Nat)) (t : Nat) : Nat :=
  fifthCode (fifthDigit width (rows.getD t []))
    (fourthDigit width (rows.getD t []))
    (thirdDigit width (rows.getD t [])) (penultDigit width (rows.getD t []))

private theorem fifth_code_w (w y z x : Nat) (hw : w<19) :
    fifthCode w y z x %19=w := by
  unfold fifthCode
  omega

private theorem fifth_code_y (w y z x : Nat) (hw : w<19) (hy : y<19) :
    fifthCode w y z x /19%19=y := by
  unfold fifthCode
  omega

private theorem fifth_code_z (w y z x : Nat)
    (hw : w<19) (hy : y<19) (hz : z<19) :
    fifthCode w y z x /361%19=z := by
  unfold fifthCode
  omega

private theorem fifth_code_x (w y z x : Nat)
    (hw : w<19) (hy : y<19) (hz : z<19) :
    fifthCode w y z x /6859=x := by
  unfold fifthCode
  omega

private theorem caps_fifth_row_split (width : Nat) (rows : List (List Nat))
    (hw : 5≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    ∃ w : Fin 19, fifthRowCode width rows t =
      19*fourthCode (fourthDigit width (rows.getD t []))
        (thirdDigit width (rows.getD t []))
        (penultDigit width (rows.getD t []))+w.val := by
  have hb := (caps_fifth_step width rows hw h t ht).1
  let w : Fin 19 := ⟨fifthDigit width (rows.getD t []),by omega⟩
  refine ⟨w,?_⟩
  dsimp [fifthRowCode,fifthCode,fourthCode,w]
  omega

theorem caps_fifth_node_checked (certificate : FifthNodeCertificate)
    (width : Nat) (rows : List (List Nat)) (hw : 5≤width)
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    fifthNodeOK (t%12) (fifthRowCode width rows t)=true := by
  obtain ⟨w,hcode⟩ := caps_fifth_row_split width rows hw h t ht
  rw [hcode]
  exact certificate ⟨t%12,by omega⟩ _
    (caps_fourth_domains width rows (by omega) h t ht) w

private theorem caps_fifth_successor (width : Nat) (rows : List (List Nat))
    (hw : 5≤width) (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    fifthRowCode width rows ((t+1)%240) ∈
      fifthCodeSuccessors (t%12) (fifthRowCode width rows t) := by
  let w := fifthDigit width (rows.getD t [])
  let y := fourthDigit width (rows.getD t [])
  let z := thirdDigit width (rows.getD t [])
  let x := penultDigit width (rows.getD t [])
  let ww := fifthDigit width (rows.getD ((t+1)%240) [])
  let yy := fourthDigit width (rows.getD ((t+1)%240) [])
  let zz := thirdDigit width (rows.getD ((t+1)%240) [])
  let xx := penultDigit width (rows.getD ((t+1)%240) [])
  have hs := caps_fifth_step width rows hw h t ht
  change FifthStep t w y z x ww yy zz xx at hs
  have hw' : w<19 := by have hb := hs.1; omega
  have hy' : y<19 := by have hb := hs.2.1; omega
  have hz' : z<19 := by have hb := hs.2.2.1; omega
  change fifthCode ww yy zz xx ∈ fifthCodeSuccessors (t%12) (fifthCode w y z x)
  unfold fifthCodeSuccessors
  rw [fifth_code_w _ _ _ _ hw',fifth_code_y _ _ _ _ hw' hy',
    fifth_code_z _ _ _ _ hw' hy' hz',fifth_code_x _ _ _ _ hw' hy' hz']
  exact fifthStep_mem_successors _ _ _ _ _ _ _ _ _
    (fifthStep_mod12 _ _ _ _ _ _ _ _ _ hs)

private def fifthNextTime (t : Fin 240) : Fin 240 :=
  ⟨(t.val+1)%240,Nat.mod_lt _ (by decide)⟩

private def fifthPrevTime (t : Fin 240) : Fin 240 :=
  ⟨(t.val+239)%240,Nat.mod_lt _ (by decide)⟩

private theorem fifth_time_next_prev (t : Fin 240) :
    fifthNextTime (fifthPrevTime t)=t := by
  apply Fin.ext
  have ht := t.isLt
  dsimp [fifthNextTime,fifthPrevTime]
  omega

private theorem fifth_time_clock_next (t : Fin 240) :
    (fifthNextTime t).val%12=(t.val%12+1)%12 := by
  dsimp [fifthNextTime]
  omega

/-- Every actual endpoint is present before the target-zero shortcut is used.
The rank descent follows the true240-row successor/predecessor functions. -/
theorem caps_fifth_rank_zero (certificate : FifthNodeCertificate)
    (width : Nat) (rows : List (List Nat)) (hw : 5≤width)
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    fifthDeletionRank (t%12) (fifthRowCode width rows t)=0 := by
  let r : Fin 240 → Nat := fun u =>
    fifthDeletionRank (u.val%12) (fifthRowCode width rows u.val)
  let out : Fin 240 → Bool := fun u =>
    fifthRemovedOut (u.val%12) (fifthRowCode width rows u.val)
  have hn : ∀ u : Fin 240,
      fifthNodeOK (u.val%12) (fifthRowCode width rows u.val)=true := by
    intro u
    exact caps_fifth_node_checked certificate width rows hw h u.val u.isLt
  have hp : ∀ u : Fin 240,
      0<fifthEntry (u.val%12) (fifthRowCode width rows u.val) := by
    intro u
    have hh := hn u
    simp only [fifthNodeOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1
  have he : ∀ u : Fin 240,
      (0<r u → out u=true → 0<r (fifthNextTime u) ∧ r (fifthNextTime u)<r u) ∧
      (0<r (fifthNextTime u) → out (fifthNextTime u)=false →
        0<r u ∧ r u<r (fifthNextTime u)) := by
    intro u
    have hh := hn u
    simp only [fifthNodeOK,Bool.and_eq_true,decide_eq_true_eq] at hh
    have hmem := caps_fifth_successor width rows hw h u.val u.isLt
    have hedge := (List.all_eq_true.mp hh.2)
      (fifthRowCode width rows ((u.val+1)%240)) hmem
    have htarget : 0<fifthEntry ((u.val%12+1)%12)
        (fifthRowCode width rows ((u.val+1)%240)) := by
      have hh' := hp (fifthNextTime u)
      rw [fifth_time_clock_next u] at hh'
      exact hh'
    have hnonzero : fifthEntry ((u.val%12+1)%12)
        (fifthRowCode width rows ((u.val+1)%240))≠0 := by
      intro hz
      rw [hz] at htarget
      omega
    simp only [fifthRankEdgeOK,hnonzero,↓reduceIte,decide_eq_true_eq] at hedge
    dsimp only [r,out]
    rw [fifth_time_clock_next u]
    exact hedge
  have hz := P196.DeletionRank.rank_zero_of_bidirectional_decrease
    fifthNextTime fifthPrevTime fifth_time_next_prev r out he
  exact hz ⟨t,ht⟩

/-- The full actual Fifth code lies in the separately certified rank-zero
domain. This is the only literal lookup certificate needed for projections. -/
theorem caps_fifth_rank_domain (certificate : FifthNodeCertificate)
    (domains : Nat → List Nat) (lookup : FifthRankZeroCertificate domains)
    (width : Nat) (rows : List (List Nat)) (hw : 5≤width)
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    fifthRowCode width rows t∈domains (t%12) := by
  obtain ⟨w,hcode⟩ := caps_fifth_row_split width rows hw h t ht
  have hz := caps_fifth_rank_zero certificate width rows hw h t ht
  rw [hcode] at hz ⊢
  exact lookup ⟨t%12,by omega⟩ _
    (caps_fourth_domains width rows (by omega) h t ht) w hz

/-- Apply an arbitrary map only after full-code membership is established.
Identity, division by19, and division by361 reuse the same finite lookup. -/
theorem caps_fifth_rank_projected (certificate : FifthNodeCertificate)
    (domains : Nat → List Nat) (lookup : FifthRankZeroCertificate domains)
    (project : Nat → Nat)
    (width : Nat) (rows : List (List Nat)) (hw : 5≤width)
    (h : capsB width rows=true) (t : Nat) (ht : t<240) :
    project (fifthRowCode width rows t)∈(domains (t%12)).map project := by
  apply List.mem_map.mpr
  exact ⟨fifthRowCode width rows t,
    caps_fifth_rank_domain certificate domains lookup width rows hw h t ht,rfl⟩

#print axioms caps_fifth_node_checked
#print axioms caps_fifth_rank_zero
#print axioms caps_fifth_rank_domain
#print axioms caps_fifth_rank_projected
end W20ScalarT240
