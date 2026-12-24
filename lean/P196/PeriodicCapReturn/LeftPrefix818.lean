import P196.N228RootPrefix818.Exclusion
import P196.PeriodicCapReturn.Width
import P196.N228SpatialThreeBulk.Caps

/-! Consumer of d64b's already checked original 23-edge prefix818 certificate.
Only the physical LEFT-frame transport and resetting-tile/684-row adapters are
new. The existing finite tables, phase checks and same-word refresh are reused.
The neutral LEFT20 consumer retains its separate source and original scope. -/
namespace PeriodicCapReturn.LeftPrefix818
open N76LiteralBridge PeriodicCapGluing
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N228RootPrefix818

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem left_geometry (f : Frame) (cR lowB highB vFirst : Nat)
    (g : Geometry f) : Geometry (leftFrame f cR lowB highB vFirst) := by
  rcases g with ⟨_,_,h00,_,h10,_,ht⟩
  simp only [Geometry,leftFrame,List.length_cons,List.length_nil,
    List.length_replicate]
  exact ⟨True.intro,True.intro,h00,h00,h10,h10,ht⟩

private theorem transfer_existing (f : Frame) (cR lowB highB vFirst : Nat)
    (S D : List (List Nat)) (Q Z : List Nat)
    (geom : Geometry f) (hc : cR≤1)
    (lens : S.all (fun U => decide (f.targetLeft.length≤U.length))=true)
    (cert : stepCheck f S D=true) (hp : HasPrefix S Q)
    (h : Accept (leftFrame f cR lowB highB vFirst) Q Z) :
    HasPrefix D Z := by
  apply transfer (leftFrame f cR lowB highB vFirst) S D Q Z
    (left_geometry f cR lowB highB vFirst geom) hc lens ?_ hp h
  exact cert

/-- The reused finite certificate is consumed through complete synthetic LEFT
acceptance. Both refresh coefficients belong to their actual source words. -/
private theorem no_twenty_three
    (Q : Nat → List Nat) (C L H V : Nat → Nat) (T : List Nat)
    (hroot : Q 0=[8,18]++T) (hw0 : 4≤(Q 0).length)
    (hC : ∀ t, t<23 → C t≤1)
    (hE : ∀ t, t<23 →
      Accept (leftFrame (tableFrame t) (C t) (L t) (H t) (V t))
        (Q t) (Q (t+1))) : False := by
  have hg : ∀ t, t<23 → Geometry (tableFrame t) := by
    intro t ht
    have hf := N76UniformCapGluing.table_shape t (by omega)
    refine ⟨hf.lowHead0,hf.lowHead1,hf.highSum,?_,?_,?_,hf.targetSum⟩ <;>
      simpa only [hf.highLeft,hf.highRight] using hf.highSum
  have hw : ∀ t, t≤23 → (Q t).length=(Q 0).length := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have he := accepted_length
        (leftFrame (tableFrame t) (C t) (L t) (H t) (V t))
        (Q t) (Q (t+1))
        (left_geometry _ _ _ _ _ (hg t (by omega))) (hE t (by omega))
      exact he.trans (ih (by omega))
  have hw7 : 4≤(Q 7).length := by rw [hw 7 (by decide)]; exact hw0
  have hw15 : 4≤(Q 15).length := by rw [hw 15 (by decide)]; exact hw0
  have h0 : HasPrefix prefixes0 (Q 0) := by
    cases T with
    | nil => simp [hroot] at hw0
    | cons a T =>
      have ha : a≤18 := (hE 0 (by decide)).1 a (by rw [hroot]; simp)
      exact ⟨[8,18,a],initial_mem ⟨a,by omega⟩,T,by simpa using hroot⟩
  have h1 := transfer_existing (tableFrame 0) (C 0) (L 0) (H 0) (V 0)
    prefixes0 prefixes1 (Q 0) (Q 1)
    (hg 0 (by decide)) (hC 0 (by decide)) (by decide) check0 h0 (hE 0 (by decide))
  have h2 := transfer_existing (tableFrame 1) (C 1) (L 1) (H 1) (V 1)
    prefixes1 prefixes2 (Q 1) (Q 2)
    (hg 1 (by decide)) (hC 1 (by decide)) (by decide) check1 h1 (hE 1 (by decide))
  have h3 := transfer_existing (tableFrame 2) (C 2) (L 2) (H 2) (V 2)
    prefixes2 prefixes3 (Q 2) (Q 3)
    (hg 2 (by decide)) (hC 2 (by decide)) (by decide) check2 h2 (hE 2 (by decide))
  have h4 := transfer_existing (tableFrame 3) (C 3) (L 3) (H 3) (V 3)
    prefixes3 prefixes4 (Q 3) (Q 4)
    (hg 3 (by decide)) (hC 3 (by decide)) (by decide) check3 h3 (hE 3 (by decide))
  have h5 := transfer_existing (tableFrame 4) (C 4) (L 4) (H 4) (V 4)
    prefixes4 prefixes5 (Q 4) (Q 5)
    (hg 4 (by decide)) (hC 4 (by decide)) (by decide) check4 h4 (hE 4 (by decide))
  have h6 := transfer_existing (tableFrame 5) (C 5) (L 5) (H 5) (V 5)
    prefixes5 prefixes6 (Q 5) (Q 6)
    (hg 5 (by decide)) (hC 5 (by decide)) (by decide) check5 h5 (hE 5 (by decide))
  have h7 := transfer_existing (tableFrame 6) (C 6) (L 6) (H 6) (V 6)
    prefixes6 prefixes7 (Q 6) (Q 7)
    (hg 6 (by decide)) (hC 6 (by decide)) (by decide) check6 h6 (hE 6 (by decide))
  have h8 := transfer_existing (tableFrame 7) (C 7) (L 7) (H 7) (V 7)
    (N228RootPrefix1817.extendOne prefixes7) prefixes8 (Q 7) (Q 8)
    (hg 7 (by decide)) (hC 7 (by decide)) (by decide) check7 
    (N228RootPrefix1817.refresh prefixes7 (Q 7) 4 h7 (by decide)
      hw7 (hE 7 (by decide)).1) (hE 7 (by decide))
  have h9 := transfer_existing (tableFrame 8) (C 8) (L 8) (H 8) (V 8)
    prefixes8 prefixes9 (Q 8) (Q 9)
    (hg 8 (by decide)) (hC 8 (by decide)) (by decide) check8 h8 (hE 8 (by decide))
  have h10 := transfer_existing (tableFrame 9) (C 9) (L 9) (H 9) (V 9)
    prefixes9 prefixes10 (Q 9) (Q 10)
    (hg 9 (by decide)) (hC 9 (by decide)) (by decide) check9 h9 (hE 9 (by decide))
  have h11 := transfer_existing (tableFrame 10) (C 10) (L 10) (H 10) (V 10)
    prefixes10 prefixes11 (Q 10) (Q 11)
    (hg 10 (by decide)) (hC 10 (by decide)) (by decide) check10 h10 (hE 10 (by decide))
  have h12 := transfer_existing (tableFrame 11) (C 11) (L 11) (H 11) (V 11)
    prefixes11 prefixes12 (Q 11) (Q 12)
    (hg 11 (by decide)) (hC 11 (by decide)) (by decide) check11 h11 (hE 11 (by decide))
  have h13 := transfer_existing (tableFrame 12) (C 12) (L 12) (H 12) (V 12)
    prefixes12 prefixes13 (Q 12) (Q 13)
    (hg 12 (by decide)) (hC 12 (by decide)) (by decide) check12 h12 (hE 12 (by decide))
  have h14 := transfer_existing (tableFrame 13) (C 13) (L 13) (H 13) (V 13)
    prefixes13 prefixes14 (Q 13) (Q 14)
    (hg 13 (by decide)) (hC 13 (by decide)) (by decide) check13 h13 (hE 13 (by decide))
  have h15 := transfer_existing (tableFrame 14) (C 14) (L 14) (H 14) (V 14)
    prefixes14 prefixes15 (Q 14) (Q 15)
    (hg 14 (by decide)) (hC 14 (by decide)) (by decide) check14 h14 (hE 14 (by decide))
  have h16 := transfer_existing (tableFrame 15) (C 15) (L 15) (H 15) (V 15)
    (N228RootPrefix1817.extendOne prefixes15) prefixes16 (Q 15) (Q 16)
    (hg 15 (by decide)) (hC 15 (by decide)) (by decide) check15 
    (N228RootPrefix1817.refresh prefixes15 (Q 15) 4 h15 (by decide)
      hw15 (hE 15 (by decide)).1) (hE 15 (by decide))
  have h17 := transfer_existing (tableFrame 16) (C 16) (L 16) (H 16) (V 16)
    prefixes16 prefixes17 (Q 16) (Q 17)
    (hg 16 (by decide)) (hC 16 (by decide)) (by decide) check16 h16 (hE 16 (by decide))
  have h18 := transfer_existing (tableFrame 17) (C 17) (L 17) (H 17) (V 17)
    prefixes17 prefixes18 (Q 17) (Q 18)
    (hg 17 (by decide)) (hC 17 (by decide)) (by decide) check17 h17 (hE 17 (by decide))
  have h19 := transfer_existing (tableFrame 18) (C 18) (L 18) (H 18) (V 18)
    prefixes18 prefixes19 (Q 18) (Q 19)
    (hg 18 (by decide)) (hC 18 (by decide)) (by decide) check18 h18 (hE 18 (by decide))
  have h20 := transfer_existing (tableFrame 19) (C 19) (L 19) (H 19) (V 19)
    prefixes19 prefixes20 (Q 19) (Q 20)
    (hg 19 (by decide)) (hC 19 (by decide)) (by decide) check19 h19 (hE 19 (by decide))
  have h21 := transfer_existing (tableFrame 20) (C 20) (L 20) (H 20) (V 20)
    prefixes20 prefixes21 (Q 20) (Q 21)
    (hg 20 (by decide)) (hC 20 (by decide)) (by decide) check20 h20 (hE 20 (by decide))
  have h22 := transfer_existing (tableFrame 21) (C 21) (L 21) (H 21) (V 21)
    prefixes21 prefixes22 (Q 21) (Q 22)
    (hg 21 (by decide)) (hC 21 (by decide)) (by decide) check21 h21 (hE 21 (by decide))
  have h23 := transfer_existing (tableFrame 22) (C 22) (L 22) (H 22) (V 22)
    prefixes22 prefixes23 (Q 22) (Q 23)
    (hg 22 (by decide)) (hC 22 (by decide)) (by decide) check22 h22 (hE 22 (by decide))
  obtain ⟨S,hS,_,_⟩ := h23
  exact List.not_mem_nil hS

/-- Every complete resetting-tile LEFT cap avoids818 at any actual lap root
whose next23 physical edges lie inside the return interval. No constant free
width, prescribed tile period, RIGHT cap or equality between roots is assumed. -/
theorem returning_left_lap_no_prefix818
    (period : Nat) (W : Nat → ResetTile) (P : Nat → List Nat)
    (h : LeftCaps period W P) (r : Nat) (hr : 76*r+23<period)
    (T : List Nat) : P (76*r)≠[8,18]++T := by
  intro hroot
  let Q : Nat → List Nat := fun t => P (76*r+t)++(W (76*r+t)).word
  let C : Nat → Nat := fun t => (W (76*r+t)).highPort
  let L : Nat → Nat := fun t => (W (76*r+t)).lowDigit
  let H : Nat → Nat := fun t => (W (76*r+t)).highDigit
  let V : Nat → Nat := fun t => (W (76*r+t+1)).first
  apply no_twenty_three Q C L H V (T++(W (76*r)).word)
  · simpa only [Q,Nat.add_zero,List.append_assoc] using
      congrArg (fun X : List Nat => X++(W (76*r)).word) hroot
  · have htile : 2≤(W (76*r)).word.length := by
      rw [(W (76*r)).head_form]
      simp only [List.length_cons]
      omega
    simp only [Q,Nat.add_zero,hroot,List.length_append,
      List.length_cons,List.length_nil]
    omega
  · intro t ht
    have hs := (Dynamics.left_shape W (76*r+t)).highIn
    change (W (76*r+t)).highPort≤1 at hs
    exact hs
  · intro t ht
    have hi : 76*r+t<period := by omega
    have hm : (76*r+t)%76=t := by omega
    have hn : (76*r+(t+1))%period=76*r+(t+1) := Nat.mod_eq_of_lt (by omega)
    have he := h (76*r+t) hi
    simpa only [Q,C,L,H,V,ResetTiles.leftFrameAt,hm,hn,Nat.add_assoc] using he

theorem returning_left_lap_take2_ne818
    (period : Nat) (W : Nat → ResetTile) (P : Nat → List Nat)
    (h : LeftCaps period W P) (r : Nat) (hr : 76*r+23<period) :
    (P (76*r)).take 2≠[8,18] := by
  intro he
  apply returning_left_lap_no_prefix818 period W P h r hr
    ((P (76*r)).drop 2)
  simpa only [he] using (List.take_append_drop 2 (P (76*r))).symm

/-- Nine independently indexed roots of the original684 physical LEFT cap.
The complete premise still contains the actual683-to0 edge. -/
theorem spatial_left_lap_no_prefix818684
    (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t => N228SpatialThreeBulk.tile t s) P)
    (r : Fin 9) (T : List Nat) : P (76*r.val)≠[8,18]++T :=
  returning_left_lap_no_prefix818 684 _ P h r.val (by
    have := r.isLt
    omega) T

theorem spatial_left_lap_take2_ne818684
    (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t => N228SpatialThreeBulk.tile t s) P)
    (r : Fin 9) : (P (76*r.val)).take 2≠[8,18] :=
  returning_left_lap_take2_ne818 684 _ P h r.val (by
    have := r.isLt
    omega)

#print axioms returning_left_lap_no_prefix818
#print axioms returning_left_lap_take2_ne818
#print axioms spatial_left_lap_no_prefix818684
#print axioms spatial_left_lap_take2_ne818684
end PeriodicCapReturn.LeftPrefix818
