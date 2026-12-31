import Lean
import P196.Actual196FirstGrowingFifteenEThreeNinthScalar
import P196.Actual196FirstGrowingFifteenEThreePortsCoupling
import P196.Actual196FirstGrowingFifteenHeadEighteenNextPorts

/-!
Ninth-column consequences on the SAME r -> q -> j -> I history.
The prior E3 frame and the entire head18 frame are retained. Source width
nine is explicit here and is derived from the original actual widths by
the separate caller. No incoming mode or actual entrance is introduced.
-/
namespace Actual196FirstGrowingFifteenEThreeNinthCoupling

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeNinthScalar
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenHeadEighteenNextPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "eThreeNinthFolded%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FirstGrowingFifteenETwoCoupling
    (`Actual196FirstGrowingFifteenETwoCoupling ++ n.getId)))

private theorem ninth_indices (R K S L : Nat)
    (hR : 9≤R) (hRK : R+1=K) (hKS : K+1=S) (hSL : S+1=L) :
    7<R ∧ 8<R ∧ 8<K ∧ 8<S ∧ 8<L := by omega

private theorem selected_bases (i : Nat) (hi : i=10 ∨ i=11) :
    (1≤i-7 ∧ i-7≤8 ∧ 4+(i-7)=i-3) ∧
    (1≤i-9 ∧ i-9≤8 ∧ 6+(i-9)=i-3) ∧
    (1≤i-5 ∧ i-5≤8 ∧ 2+(i-5)=i-3) := by omega

private theorem selected_zero_cases (i : Nat) (hi : i=10 ∨ i=11) :
    (i-7=1 → False) ∧ (i-5=1 → False) ∧ (i-9=1 → i=10) := by omega

private theorem fifteen_carry_one (z : Nat) (hz : z<2) :
    SevenColumn.carry 15 z=1 := by
  change (15+z)/10=1
  omega

private theorem selected_reverse_fields (i r : Nat)
    (hc : (i=10 ∧ r=1) ∨ (i=11 ∧ r=0)) :
    (i=10 → r=1) ∧ (i=11 → r=0) := by omega

private theorem selected_source_positive (q i : Nat)
    (hi : i=11) (hzero : q=0 → i=10) : 1≤q := by
  by_cases hq : q=0
  · have he := hzero hq
    omega
  · omega

def EThreeHeadNinthCases
    (c d i : Nat) (r q : Nat → Nat) (z : Nat) : Prop :=
  (c=0 ∧ d=0 ∧ r 7=i-7+9*z ∧ DecimalDigits.carry r 8=z ∧ i-8≤q 8) ∨
  (c=0 ∧ d=1 ∧ r 7=i-9+9*z ∧ DecimalDigits.carry r 8=z ∧ i-10≤q 8) ∨
  (c=1 ∧ d=0 ∧ r 7=i-5+9*z ∧ DecimalDigits.carry r 8=z ∧ i-6≤q 8)

private theorem head_ninth_fields
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (hp : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (ht : FifteenHeadEighteenNextFrame R K S L r q j I
      a b c d e f g h x y z v0 w n)
    (hR : 9≤R) :
    EThreeHeadNinthCases c d (I 7) r q (DecimalDigits.carry r (R-7)) ∧
    (q 8=0 → I 7=10 ∧ c=0 ∧ d=1 ∧
      DecimalDigits.carry r (R-7)=1 ∧ r 7=10 ∧ r 8=9 ∧
      DecimalDigits.carry r (R-8)=0 ∧ DecimalDigits.carry r (R-9)=0) := by
  have ancestor := ht.previous_ancestor
  have incoming := hp.previous_incoming
  obtain ⟨h7R,h8R,h8K,_h8S,_h8L⟩ := ninth_indices R K S L hR
    ancestor.width_step incoming.width_qj incoming.width_ji
  have hiCases : I 7=10 ∨ I 7=11 :=
    hp.target_reverse_cases.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have hbases := selected_bases (I 7) hiCases
  have hzeros := selected_zero_cases (I 7) hiCases
  have hbit7 := (eThreeNinthFolded% port_bit) r R 7 ancestor.source_admissible
  have hbit8 := (eThreeNinthFolded% port_bit) r R 8 ancestor.source_admissible
  have hr7bound := ancestor.source_admissible.2.2.1 7 h7R
  have hr8bound := ancestor.source_admissible.2.2.1 8 h8R
  have hreverse6 := (eThreeNinthFolded% reverse_frame) r R 6
    ancestor.source_admissible (Nat.lt_trans (by decide : 6<7) h7R)
  change SevenColumn.carry (r 6) (DecimalDigits.carry r (R-7))=
    DecimalDigits.carry r (R-6) at hreverse6
  rw [ancestor.reverse_six] at hreverse6
  have hreverse7 := (eThreeNinthFolded% reverse_frame) r R 7
    ancestor.source_admissible h7R
  have hreverse8 := (eThreeNinthFolded% reverse_frame) r R 8
    ancestor.source_admissible h8R
  simp only [Nat.reduceAdd] at hreverse7 hreverse8
  have hem7 := (eThreeNinthFolded% growing_emission) r R 7
    ancestor.source_admissible h7R (by decide) ancestor.growing
  change nextColumns r R 7=SevenColumn.lowDigit (r 7) (DecimalDigits.carry r 7)+
    SevenColumn.lowDigit (r 6) (DecimalDigits.carry r (R-7)) at hem7
  rw [ancestor.columns 7 (Nat.lt_trans (by decide : 7<8) h8K),hp.source_seven] at hem7
  have hem8 := (eThreeNinthFolded% growing_emission) r R 8
    ancestor.source_admissible h8R (by decide) ancestor.growing
  change nextColumns r R 8=SevenColumn.lowDigit (r 8) (DecimalDigits.carry r 8)+
    SevenColumn.lowDigit (r 7) (DecimalDigits.carry r (R-8)) at hem8
  rw [ancestor.columns 8 h8K] at hem8
  rcases ht.ancestor_alternatives with h00 | h01 | h10
  · obtain ⟨hc0,hd0,hr6,hl7⟩ := h00
    have hprevious : SevenColumn.carry (4+9*n) (DecimalDigits.carry r (R-7))=n := by
      simpa only [hr6] using hreverse6
    have hbalance : 4+(I 7-7)=
        SevenColumn.lowDigit (r 7) n+
        SevenColumn.lowDigit (4+9*n) (DecimalDigits.carry r (R-7)) := by
      simpa only [hbases.1.2.2,hr6,hl7] using hem7
    have hnext := hem8
    change q 8=SevenColumn.lowDigit (r 8)
      (SevenColumn.carry (r 7) (DecimalDigits.carry r 7))+
      SevenColumn.lowDigit (r 7) (DecimalDigits.carry r (R-8)) at hnext
    rw [hl7] at hnext
    obtain ⟨hshape,hl,hbound,hzero⟩ := e_three_head_ninth_fields
      4 (I 7-7) n (r 7) (DecimalDigits.carry r (R-7))
      (DecimalDigits.carry r (R-8)) (r 8) (DecimalDigits.carry r (R-9)) (q 8)
      hbases.1.1 hbases.1.2.1 ancestor.n_bit (Nat.lt_succ_of_le hr7bound)
      hbit7 hbit8 hr8bound hprevious hbalance hreverse7 hnext hreverse8
    have hlower : DecimalDigits.carry r 8=DecimalDigits.carry r (R-7) := by
      change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=_
      rw [hl7]
      exact hl
    refine ⟨Or.inl ⟨hc0,hd0,hshape,hlower,?_⟩,?_⟩
    · simpa only [Nat.sub_sub] using hbound
    · intro hq0
      exact False.elim (hzeros.1 (hzero hq0).1)
  · obtain ⟨hc0,hd1,hr6,hl7⟩ := h01
    have hprevious := fifteen_carry_one (DecimalDigits.carry r (R-7)) hbit7
    have hbalance : 6+(I 7-9)=
        SevenColumn.lowDigit (r 7) 1+
        SevenColumn.lowDigit 15 (DecimalDigits.carry r (R-7)) := by
      simpa only [hbases.2.1.2.2,hr6,hl7] using hem7
    have hbalance' : 6+(I 7-9)=
        SevenColumn.lowDigit (r 7) 1+
        SevenColumn.lowDigit (6+9*1) (DecimalDigits.carry r (R-7)) := hbalance
    have hnext := hem8
    change q 8=SevenColumn.lowDigit (r 8)
      (SevenColumn.carry (r 7) (DecimalDigits.carry r 7))+
      SevenColumn.lowDigit (r 7) (DecimalDigits.carry r (R-8)) at hnext
    rw [hl7] at hnext
    obtain ⟨hshape,hl,hbound,hzero⟩ := e_three_head_ninth_fields
      6 (I 7-9) 1 (r 7) (DecimalDigits.carry r (R-7))
      (DecimalDigits.carry r (R-8)) (r 8) (DecimalDigits.carry r (R-9)) (q 8)
      hbases.2.1.1 hbases.2.1.2.1 (by decide) (Nat.lt_succ_of_le hr7bound)
      hbit7 hbit8 hr8bound hprevious hbalance' hreverse7 hnext hreverse8
    have hlower : DecimalDigits.carry r 8=DecimalDigits.carry r (R-7) := by
      change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=_
      rw [hl7]
      exact hl
    refine ⟨Or.inr (Or.inl ⟨hc0,hd1,hshape,hlower,?_⟩),?_⟩
    · simpa only [Nat.sub_sub] using hbound
    · intro hq0
      obtain ⟨hB1,hz1,hx10,hy9,hr0,hn0⟩ := hzero hq0
      exact ⟨hzeros.2.2 hB1,hc0,hd1,hz1,hx10,hy9,hr0,hn0⟩
  · obtain ⟨hc1,hd0,hr6,hl7⟩ := h10
    have hprevious : SevenColumn.carry (2+9*n) (DecimalDigits.carry r (R-7))=n := by
      simpa only [hr6] using hreverse6
    have hbalance : 2+(I 7-5)=
        SevenColumn.lowDigit (r 7) n+
        SevenColumn.lowDigit (2+9*n) (DecimalDigits.carry r (R-7)) := by
      simpa only [hbases.2.2.2.2,hr6,hl7] using hem7
    have hnext := hem8
    change q 8=SevenColumn.lowDigit (r 8)
      (SevenColumn.carry (r 7) (DecimalDigits.carry r 7))+
      SevenColumn.lowDigit (r 7) (DecimalDigits.carry r (R-8)) at hnext
    rw [hl7] at hnext
    obtain ⟨hshape,hl,hbound,hzero⟩ := e_three_head_ninth_fields
      2 (I 7-5) n (r 7) (DecimalDigits.carry r (R-7))
      (DecimalDigits.carry r (R-8)) (r 8) (DecimalDigits.carry r (R-9)) (q 8)
      hbases.2.2.1 hbases.2.2.2.1 ancestor.n_bit (Nat.lt_succ_of_le hr7bound)
      hbit7 hbit8 hr8bound hprevious hbalance hreverse7 hnext hreverse8
    have hlower : DecimalDigits.carry r 8=DecimalDigits.carry r (R-7) := by
      change SevenColumn.carry (r 7) (DecimalDigits.carry r 7)=_
      rw [hl7]
      exact hl
    refine ⟨Or.inr (Or.inr ⟨hc1,hd0,hshape,hlower,?_⟩),?_⟩
    · simpa only [Nat.sub_sub] using hbound
    · intro hq0
      exact False.elim (hzeros.2.1 (hzero hq0).1)

structure FifteenEThreeNinthFrame
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat) : Prop where
  previous_ports : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
    a b c d e f g h
  previous_head : FifteenHeadEighteenNextFrame R K S L r q j I
    a b c d e f g h x y z v0 w n
  ancestor_width : 9≤R
  ancestor_seventh_cases :
    EThreeHeadNinthCases c d (I 7) r q (DecimalDigits.carry r (R-7))
  zero_source_case : q 8=0 → I 7=10 ∧ c=0 ∧ d=1 ∧
    DecimalDigits.carry r (R-7)=1 ∧ r 7=10 ∧ r 8=9 ∧
    DecimalDigits.carry r (R-8)=0 ∧ DecimalDigits.carry r (R-9)=0
  ten_ninth : I 7=10 →
    9≤I 8 ∧ I 8≤11 ∧
      ((j 8=I 8-3 ∧ DecimalDigits.carry j (S-8)=0 ∧ 7≤j 8 ∧ j 8≤8) ∨
       (j 8=I 8+6 ∧ DecimalDigits.carry j (S-8)=1 ∧ 15≤j 8 ∧ j 8≤17))
  ten_nongrowing : I 7=10 →
    H 8≤4 ∧ G 8≤9 ∧
      ((I 8=9 ∧ DecimalDigits.carry I (L-9)=1 ∧ H 8=0) ∨
       (I 8=10 ∧ H 8=1+DecimalDigits.carry I (L-9)) ∨
       (I 8=11 ∧ H 8=3+DecimalDigits.carry I (L-9))) ∧
      (DecimalDigits.carry G (L-8)=1 →
        I 8=11 ∧ DecimalDigits.carry I (L-9)=1 ∧ H 8=4 ∧
        DecimalDigits.carry H (L-9)=1 ∧ G 8=9 ∧ DecimalDigits.carry G (L-9)=1)
  eleven_ninth : I 7=11 →
    1≤q 8 ∧ 9≤j 8 ∧ j 8≤14 ∧
      q 8=j 8-8+9*DecimalDigits.carry q (K-8) ∧ 3≤I 8 ∧ I 8≤9 ∧
      ((j 8=9 ∧ I 8=3+DecimalDigits.carry j (S-8)) ∨
       (10≤j 8 ∧ DecimalDigits.carry j (S-8)=1 ∧ I 8=j 8-5))

theorem refine_fifteen_e_three_ninth_ports
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (hp : FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C
      a b c d e f g h)
    (ht : FifteenHeadEighteenNextFrame R K S L r q j I
      a b c d e f g h x y z v0 w n)
    (hR : 9≤R) :
    FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n := by
  obtain ⟨hhead,hzero⟩ := head_ninth_fields R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n hp ht hR
  have incoming := hp.previous_incoming
  have base := hp.previous_remaining.previous.previous.1
  obtain ⟨_h7R,_h8R,h8K,h8S,h8L⟩ := ninth_indices R K S L hR
    ht.previous_ancestor.width_step incoming.width_qj incoming.width_ji
  have hselected := selected_reverse_fields (I 7) (DecimalDigits.carry I (L-8))
    hp.target_reverse_cases
  have hQJ := (eThreeNinthFolded% growing_emission) q K 8
    incoming.q_admissible h8K (by decide) incoming.grow_q
  change nextColumns q K 8=SevenColumn.lowDigit (q 8) (DecimalDigits.carry q 8)+
    SevenColumn.lowDigit (q 7) (DecimalDigits.carry q (K-8)) at hQJ
  rw [incoming.map_qj 8 h8S,hp.source_lower_eight] at hQJ
  have hJI := (eThreeNinthFolded% growing_emission) j S 8
    incoming.j_admissible h8S (by decide) incoming.grow_j
  change nextColumns j S 8=SevenColumn.lowDigit (j 8) (DecimalDigits.carry j 8)+
    SevenColumn.lowDigit (j 7) (DecimalDigits.carry j (S-8)) at hJI
  rw [incoming.map_ji 8 h8L,hp.middle_lower_eight] at hJI
  have hQr := (eThreeNinthFolded% reverse_frame) q K 8 incoming.q_admissible h8K
  have hJr := (eThreeNinthFolded% reverse_frame) j S 8 incoming.j_admissible h8S
  have hIr := (eThreeNinthFolded% reverse_frame) I L 8 base.admissible_I h8L
  simp only [Nat.reduceAdd] at hQr hJr hIr
  have hten : I 7=10 →
      9≤I 8 ∧ I 8≤11 ∧
        ((j 8=I 8-3 ∧ DecimalDigits.carry j (S-8)=0 ∧ 7≤j 8 ∧ j 8≤8) ∨
         (j 8=I 8+6 ∧ DecimalDigits.carry j (S-8)=1 ∧ 15≤j 8 ∧ j 8≤17)) := by
    intro hi10
    have hq7 : q 7=7 := by simpa only [hi10] using hp.source_seven
    have hj7 : j 7=12 := by simpa only [hi10] using hp.middle_seven
    exact e_three_ten_ninth_fields (q 8) (j 8) (I 8)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry j (S-8))
      (DecimalDigits.carry j (S-9)) (DecimalDigits.carry I (L-9))
      ((eThreeNinthFolded% port_bit) q K 8 incoming.q_admissible)
      ((eThreeNinthFolded% port_bit) j S 8 incoming.j_admissible)
      ((eThreeNinthFolded% port_bit) j S 9 incoming.j_admissible)
      ((eThreeNinthFolded% port_bit) I L 9 base.admissible_I)
      (by simpa only [hq7] using hQJ) (by simpa only [hj7] using hJI)
      hJr (hIr.trans (hselected.1 hi10))
  have htenNG : I 7=10 →
      H 8≤4 ∧ G 8≤9 ∧
        ((I 8=9 ∧ DecimalDigits.carry I (L-9)=1 ∧ H 8=0) ∨
         (I 8=10 ∧ H 8=1+DecimalDigits.carry I (L-9)) ∨
         (I 8=11 ∧ H 8=3+DecimalDigits.carry I (L-9))) ∧
        (DecimalDigits.carry G (L-8)=1 →
          I 8=11 ∧ DecimalDigits.carry I (L-9)=1 ∧ H 8=4 ∧
          DecimalDigits.carry H (L-9)=1 ∧ G 8=9 ∧ DecimalDigits.carry G (L-9)=1) := by
    intro hi10
    have hiBounds := hten hi10
    have hlI : DecimalDigits.carry I 8=1 := by
      change SevenColumn.carry (I 7) (DecimalDigits.carry I 7)=1
      rw [hi10,hp.previous_remaining.previous.sixth.i_lower_seven]
      rfl
    have hh7 := (hp.ten_tail hi10).1
    have hlH : DecimalDigits.carry H 8=0 := by
      change SevenColumn.carry (H 7) (DecimalDigits.carry H 7)=0
      rw [hh7,hp.previous_remaining.previous.sixth.h_lower_seven]
      rfl
    have hIH := (eThreeNinthFolded% nongrowing_emission) I L 8
      base.admissible_I h8L base.mode_I
    have hHG := (eThreeNinthFolded% nongrowing_emission) H L 8
      base.admissible_H h8L base.mode_H
    have hGr := (eThreeNinthFolded% reverse_frame) G L 8 base.admissible_G h8L
    simp only [Nat.reduceAdd] at hIH hHG hGr
    rw [base.map_IH 8 h8L,hlI] at hIH
    rw [base.map_HG 8 h8L,hlH] at hHG
    exact e_three_ten_nongrowing_ninth_fields (I 8) (H 8) (G 8)
      (DecimalDigits.carry I (L-9)) (DecimalDigits.carry H (L-9))
      (DecimalDigits.carry G (L-9)) (DecimalDigits.carry G (L-8))
      hiBounds.1 hiBounds.2.1
      ((eThreeNinthFolded% port_bit) I L 9 base.admissible_I)
      ((eThreeNinthFolded% port_bit) H L 9 base.admissible_H)
      ((eThreeNinthFolded% port_bit) G L 9 base.admissible_G)
      (hIr.trans (hselected.1 hi10)) hIH hHG hGr
  have heleven : I 7=11 →
      1≤q 8 ∧ 9≤j 8 ∧ j 8≤14 ∧
        q 8=j 8-8+9*DecimalDigits.carry q (K-8) ∧ 3≤I 8 ∧ I 8≤9 ∧
        ((j 8=9 ∧ I 8=3+DecimalDigits.carry j (S-8)) ∨
         (10≤j 8 ∧ DecimalDigits.carry j (S-8)=1 ∧ I 8=j 8-5)) := by
    intro hi11
    have hqpos := selected_source_positive (q 8) (I 7) hi11 (fun hz => (hzero hz).1)
    have hq7 : q 7=8 := by simpa only [hi11] using hp.source_seven
    have hj7 : j 7=13 := by simpa only [hi11] using hp.middle_seven
    have hf := e_three_eleven_ninth_fields (q 8) (j 8) (I 8)
      (DecimalDigits.carry q (K-8)) (DecimalDigits.carry q (K-9))
      (DecimalDigits.carry j (S-8)) (DecimalDigits.carry j (S-9))
      (DecimalDigits.carry I (L-9))
      hqpos (incoming.q_admissible.2.2.1 8 h8K)
      ((eThreeNinthFolded% port_bit) q K 8 incoming.q_admissible)
      ((eThreeNinthFolded% port_bit) q K 9 incoming.q_admissible)
      ((eThreeNinthFolded% port_bit) j S 8 incoming.j_admissible)
      ((eThreeNinthFolded% port_bit) j S 9 incoming.j_admissible)
      hQr (by simpa only [hq7] using hQJ) (by simpa only [hj7] using hJI)
      hJr (hIr.trans (hselected.2 hi11))
    exact ⟨hqpos,hf⟩
  exact ⟨hp,ht,hR,hhead,hzero,hten,htenNG,heleven⟩

theorem fifteen_e_three_ninth_preserves
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeNinthFrame R K S L N M V v r q j I H G F E A P C
      a b c d e f g h x y z v0 w n) :
    FifteenEThreePortsFrame K S L N M V v q j I H G F E A P C a b c d e f g h ∧
    FifteenHeadEighteenNextFrame R K S L r q j I a b c d e f g h x y z v0 w n :=
  ⟨history.previous_ports,history.previous_head⟩

#print axioms refine_fifteen_e_three_ninth_ports
#print axioms fifteen_e_three_ninth_preserves

end Actual196FirstGrowingFifteenEThreeNinthCoupling
