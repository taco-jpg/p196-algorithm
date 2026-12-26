import P196.Certificates.Returns.UniformTemplates.Oracle
import P196.DigitCarry.Flux.Physical101.Rooted
import P196.Dynamics.ProtectedFamilies.DigitSplit.Compatibility
import P196.Certificates.Returns.CertificateToLychrel.SymbolicGrowth

/-! Canonical positive ordinary realizations of every admissible template,
and the exact interpretation of safety as nonpalindromicity of the next
ordinary integer. No condition on the initial representative is imposed. -/

namespace PaperUniformTemplates

theorem literalHalf_head {r : Nat} (B : Fin r → List Nat) (a x y : Fin r → Nat)
    (tail : List Nat) (hx : ∀ i,0<x i) (hy : ∀ i,0<y i) :
    (literalHalf r B a x tail).headD 0=(literalHalf r B a y tail).headD 0 := by
  cases r with
  | zero => rfl
  | succ r =>
    cases hB : B 0 with
    | nil =>
      have hxp:=hx 0
      have hyp:=hy 0
      obtain ⟨nx,hx0⟩ : ∃ n,x 0=n+1 := ⟨x 0-1,by omega⟩
      obtain ⟨ny,hy0⟩ : ∃ n,y 0=n+1 := ⟨y 0-1,by omega⟩
      simp [literalHalf,hB,hx0,hy0,List.replicate_succ]
    | cons b bs => simp [literalHalf,hB]

namespace Template

theorem half_nonempty {r : Nat} (hr : 0<r) (v : Template r)
    (x : Fin r → Nat) (hx : ∀ i,0<x i) : v.half x≠[] := by
  intro he
  have hh:=congrArg List.length he
  simp only [half,literalHalf_length,List.length_nil] at hh
  cases r with
  | zero => omega
  | succ r =>
    have h0:=hx 0
    simp only [sumN] at hh
    omega

theorem word_nonempty {r : Nat} (hr : 0<r) (v : Template r)
    (x : Fin r → Nat) (hx : ∀ i,0<x i) : v.word x≠[] := by
  intro he
  have hh:=List.append_eq_nil_iff.mp he
  exact half_nonempty hr v x hx (List.append_eq_nil_iff.mp hh.1).1

theorem center_mirr {r : Nat} (v : Template r) (hv : v.CenterGood) :
    Agent109.Cert.Mirr v.center := by
  have he:=PaperPhysical101.palindrome_center_decomposition v.center hv.1
  rw [he]
  apply Agent109.Cert.mirr_wrap
  unfold PaperPhysical101.centerMid
  by_cases hl : v.center.length%2=0
  · simp only [hl,if_true,Option.toList]
    exact Agent109.Cert.Mirr.nil
  · simp only [hl,if_false,Option.toList]
    exact Agent109.Cert.Mirr.single _ (hv.2.resolve_left hl)

theorem word_mirr {r : Nat} (v : Template r) (hv : v.CenterGood) (x : Fin r → Nat) :
    Agent109.Cert.Mirr (v.word x) :=
  Agent109.Cert.mirr_wrap _ _ (center_mirr v hv)

theorem word_lastPos {r : Nat} (hr : 0<r) (v : Template r) (hv : v.Exterior)
    (x : Fin r → Nat) (hx : ∀ i,0<x i) : Agent109.LastPos (v.word x) := by
  have hh : (v.half x).headD 0=(v.half (fun _=>1)).headD 0 :=
    literalHalf_head _ _ _ _ _ hx (fun _=>by decide)
  have hp : 0<(v.half x).headD 0 := by rw [hh]; exact hv
  cases he : v.half x with
  | nil => exact False.elim (half_nonempty hr v x hx he)
  | cons a tail =>
    have ha : 0<a := by simpa only [he,List.headD_cons] using hp
    intro z hz
    simp only [word,he,List.reverse_cons,List.append_assoc,List.getLast?_append] at hz
    simp only [List.getLast?_singleton,Option.or_some] at hz
    have hz' : a=z := Option.some.inj hz
    omega

theorem digit_realization {r : Nat} (hr : 0<r) (B H : Nat) (hH : 0<H)
    (v : Template r) (hv : v.Valid B) (x : Fin r → Nat) (hx : Lower H x) :
    ∃ ds : List Nat, Agent109.Canon ds ∧ ds≠[] ∧ Agent109.pair ds=v.word x := by
  have hxp : ∀ i,0<x i := fun i=>by have hh:=hx i; omega
  have hb : Agent109.Bounded (v.word x) := v.word_bounded B hv.1 x
  obtain ⟨ds,he,hd,hl⟩:=Agent109.Cert.realize _ (v.word_mirr hv.2.1 x) hb
  have hcan:= (Agent109.canon_iff ds).mpr ⟨hd,hl (word_lastPos hr v hv.2.2 x hxp)⟩
  refine ⟨ds,hcan,?_,he⟩
  intro hd0
  rw [hd0] at he
  exact word_nonempty hr v x hxp he.symm

theorem ordinary_realization {r : Nat} (hr : 0<r) (B H : Nat) (hH : 0<H)
    (v : Template r) (hv : v.Valid B) (x : Fin r → Nat) (hx : Lower H x) :
    ∃ n,0<n ∧ Agent109.pairWord n=v.word x := by
  obtain ⟨ds,hcan,hne,he⟩:=digit_realization hr B H hH v hv x hx
  refine ⟨Agent109.evalL ds,?_,?_⟩
  · cases ds with
    | nil => contradiction
    | cons a tail => exact Agent109.evalL_pos_of_canon a tail hcan
  · rw [Agent109.pairWord,Agent109.digits_evalL ds hcan,he]

theorem word_value_positive {r : Nat} (hr : 0<r) (B H : Nat) (hH : 0<H)
    (v : Template r) (hv : v.Valid B) (x : Fin r → Nat) (hx : Lower H x) :
    0<Agent109.evalL (v.word x) := by
  obtain ⟨n,hn,he⟩:=ordinary_realization hr B H hH v hv x hx
  rw [←he,←Agent109.step_eq_evalL_pair]
  simp only [Agent109.step]
  omega

theorem safe_ordinary {r : Nat} (H : Nat) (v : Template r) (hs : v.Safe H)
    (x : Fin r → Nat) (hx : Lower H x) (n : Nat)
    (he : Agent109.pairWord n=v.word x) : ¬Lychrel196.Palindrome (Lychrel196.step n) := by
  rw [Agent109.Compat.palindrome_eq,Agent109.Compat.step_eq,Agent109.step_palindrome_iff,
    he,←Agent109.Compat.normalize_eq]
  exact fun hp=>hs x hx hp.symm

theorem uniform_ordinary {r : Nat} (H : Nat) (v w : Template r) (δ : Fin r → Int)
    (hu : Uniform H v w δ) (x y : Fin r → Nat) (hx : Lower H x) (hy : Lower H y)
    (hxy : ∀ i,(y i:Int)=(x i:Int)+δ i) (n : Nat)
    (he : Agent109.pairWord n=v.word x) : Agent109.pairWord (Lychrel196.step n)=w.word y := by
  rw [Agent109.Compat.pairWord_step,he]
  exact uniform_actual H v w δ hu x y hx hy hxy

end Template
end PaperUniformTemplates
