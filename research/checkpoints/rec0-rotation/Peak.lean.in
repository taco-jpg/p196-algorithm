import Rotation

/-! A necessary early regeneration at a suitable phase of any complete
rec0 cycle. The primitive centre is chosen once, for every future cut. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump P8ReturnReachability

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

/-- Moving the cut past the seam keeps the same centre and adds K tiles. -/
theorem across {C : List Nat} {N K : Nat} (h : Bounded C)
    (hr : cut N C = frame K C) (i : Nat) :
    cut (N + i) C = frame K (cut i C) := by
  rw [cut_add N i h, hr, cut_frame i K h]

theorem rotated {C D : List Nat} {N K i a : Nat} (h : Bounded C)
    (hr : cut N C = frame K C) (hi : cut i C = frame a D) :
    cut N D = frame K D := by
  have hD := frame_inner hi (cut_bounded i h)
  have he := across h hr i
  rw [Nat.add_comm N i, cut_add i N h, hi, cut_frame N a hD,
    ← frame_add, Nat.add_comm K a, frame_add] at he
  exact frame_cancel a he

/-- After rotation, each residual length is at most the initial length.
The bound on k follows from the exact number of physical additions. -/
def Peak (N : Nat) (D : List Nat) : Prop :=
  ∀ j, j ≤ N → ∃ k E, cut j D = frame k E ∧ Primitive E ∧
    E.length ≤ D.length ∧ 81 * j ≤ 10 * k

theorem rotate_to_peak {C : List Nat} {N K : Nat} (h : Bounded C)
    (hN : 0 < N) (hr : cut N C = frame K C) :
    ∃ i a D, i < N ∧ cut i C = frame a D ∧ Bounded D ∧
      Primitive D ∧ cut N D = frame K D ∧ Peak N D := by
  obtain ⟨i, a, D, hi, ha, hp, hm⟩ := longest C N hN
  have hD := frame_inner ha (cut_bounded i h)
  refine ⟨i, a, D, hi, ha, hD, hp, rotated h hr ha, ?_⟩
  intro j hj
  have hfold : ∃ r s, r < N ∧ cut (i + j) C = frame s (cut r C) := by
    by_cases hlt : i + j < N
    · exact ⟨i + j, 0, hlt, (frame_zero _).symm⟩
    · refine ⟨i + j - N, K, by omega, ?_⟩
      have he := across h hr (i + j - N)
      rwa [show N + (i + j - N) = i + j by omega] at he
  obtain ⟨r, s, hrN, hs⟩ := hfold
  obtain ⟨b, E, he, pe⟩ := primitive_factor (cut r C)
  have hle := hm r hrN b E he pe
  rw [cut_add i j h, ha, cut_frame j a hD, he, ← frame_add] at hs
  have hl := congrArg List.length hs
  rw [frame_length, frame_length, cut_length] at hl
  refine ⟨s + b - a, E, ?_, pe, hle, by omega⟩
  apply frame_cancel a
  rw [← frame_add, show a + (s + b - a) = s + b by omega]
  exact hs

/-- A single eight-step test using eight actual input tiles. The residual
centre is shorter by at least 36 coefficients regardless of the period. -/
theorem first_eight {D : List Nat} {N : Nat} (h : Bounded D)
    (hN : 0 < N) (hp : Peak N D) :
    ∃ E, Bounded E ∧ E.length + 36 = D.length ∧
      wordIter 8 (template 0 8 D) = template 0 9 E := by
  obtain ⟨k, F, hf, _, _, hk⟩ := hp 1 hN
  have h9 : 9 ≤ k := by omega
  have he : cut 1 D = frame 9 (frame (k - 9) F) := by
    rw [← frame_add, show 9 + (k - 9) = k by omega, hf]
  have hl := congrArg List.length he
  rw [cut_length, frame_length] at hl
  refine ⟨_, frame_inner he (cut_bounded 1 h), by omega, ?_⟩
  have ht := cut_template 1 0 h
  rw [he] at ht
  exact ht.trans (template_add_core 0 0 9 _).symm

/-- A return at any conservative reference width has a length-independent
primitive search representative with all early prefix constraints. -/
theorem complete_return_rotation {C : List Nat} {N q e : Nat}
    (hN : 0 < N) (hq : 8 * N ≤ q)
    (hr : wordIter (8 * N) (template 0 q C) = template 0 (q + e) C) :
    ∃ i a D, i < N ∧ cut i C = frame a D ∧ Bounded D ∧ Primitive D ∧
      wordIter (8 * N) (template 0 q D) = template 0 (q + e) D ∧
      Peak N D ∧ ∃ E, Bounded E ∧ E.length + 36 = D.length ∧
        wordIter 8 (template 0 8 D) = template 0 9 E := by
  have h := raw_return_centre_bounded _ _ _ C (by omega) hr
  have ph := phaseIter_period (0 : Fin 8) (8 * N) ⟨N, rfl⟩
  have hcore : cut N C = frame (8 * N + e) C :=
    reference_core_return 0 _ q e C h ph hq hr
  obtain ⟨i,a,D,hi,ha,hD,hp,hd,hpeak⟩ := rotate_to_peak h hN hcore
  exact ⟨i,a,D,hi,ha,hD,hp,core_return_all_widths 0 _ e D hD ph hd q hq,
    hpeak,first_eight hD hN hpeak⟩

/-- Restricting the q240 search to one maximal primitive rotation is lossless.
No equality of intermediate centres is asserted. -/
theorem t240_peak_iff :
    (∃ C, wordIter 240 (template 0 240 C) = template 0 243 C) ↔
    ∃ D, Bounded D ∧ D.reverse = D ∧ Primitive D ∧ Peak 30 D ∧
      wordIter 240 (template 0 240 D) = template 0 243 D ∧
      ∃ E, Bounded E ∧ E.length + 36 = D.length ∧
        wordIter 8 (template 0 8 D) = template 0 9 E := by
  constructor
  · rintro ⟨C,hc⟩
    obtain ⟨_,_,D,_,_,hD,hp,hd,hpeak,he⟩ :=
      complete_return_rotation (C := C) (N := 30) (q := 240) (e := 3)
        (by decide) (by decide) hc
    exact ⟨D,hD,raw_return_centre_symmetric _ _ _ D (by decide) hd,
      hp,hpeak,hd,he⟩
  · rintro ⟨D,_,_,_,_,hd,_⟩
    exact ⟨D,hd⟩

end Rec0Rotation
