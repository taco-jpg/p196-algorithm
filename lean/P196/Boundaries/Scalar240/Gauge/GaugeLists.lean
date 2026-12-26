import P196.Boundaries.Scalar240.Gauge.GaugeDraft
import P196.DigitCarry.Normalization.CarryCentralizer.Words

/-! List adapters used by the physical gauge proof. Normalization complement
is imported from the established carry-centralizer theorem, not reproved. -/
namespace W20ScalarGauge
open W20ScalarT240
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem norm_eq_repository (P : List Nat) (c : Nat) :
    norm P c = Agent120.Neutral.norm 10 P c := by
  induction P generalizing c with
  | nil => rfl
  | cons p P ih => simp only [norm, Agent120.Neutral.norm_cons, ih]

theorem norm_length (P : List Nat) (c : Nat) : (norm P c).1.length=P.length := by
  rw [norm_eq_repository]
  exact Agent120.Neutral.norm_length 10 P c

theorem norm_append (P Q : List Nat) (c : Nat) :
    norm (P++Q) c =
      ((norm P c).1++(norm Q (norm P c).2).1,(norm Q (norm P c).2).2) := by
  simp only [norm_eq_repository]
  exact Agent120.Neutral.norm_append 10 P Q c

def digitComplement (P : List Nat) : List Nat := P.map (9-·)

theorem norm_complement (P : List Nat) (c : Nat)
    (hP : ∀p∈P,p≤18) (hc : c≤1) :
    norm (complement P) (1-c) =
      (digitComplement (norm P c).1,1-(norm P c).2) := by
  simp only [norm_eq_repository,complement,digitComplement]
  exact P196.PaperCarryCentralizer.norm_complement (b:=10) (by omega) P c hP hc

theorem norm_digit_bound (P : List Nat) (c : Nat) :
    ∀d∈(norm P c).1,d≤9 := by
  intro d hd
  rw [norm_eq_repository] at hd
  have := Agent120.Neutral.norm_digit_lt 10 (by omega) P c d hd
  omega

theorem list_eq_of_getD (A B : List Nat) (hl : A.length=B.length)
    (h : ∀i,i<A.length → A.getD i 0=B.getD i 0) : A=B := by
  apply List.ext_getElem hl
  intro i ha hb
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb,Option.getD_some] using h i ha

theorem getD_zip_add (A B : List Nat) (i : Nat)
    (ha : i<A.length) (hb : i<B.length) :
    (List.zipWith (·+·) A B).getD i 0=A.getD i 0+B.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_zipWith,
    List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,Option.getD_some]

def window (g y z : Nat) (U H : List Nat) : List Nat :=
  List.zipWith (·+·) (U++[z]) (if g=0 then H++[z] else y::H)

theorem rawR_length (r width t : Nat) (src : List Nat) :
    (rawR r width t src).length=width+1 := by simp [rawR]

theorem rawR_window (r width t : Nat) (src : List Nat)
    (hw : 0<width) (hlen : src.length=width) :
    rawR r width t src=
      window (clock t) (leftHighDigit t (cut t+19)) (digitR r t)
        (norm src (leftLow t (cut t))).1
        (norm src.reverse (carryR r t)).1.reverse := by
  let U := (norm src (leftLow t (cut t))).1
  let H := (norm src.reverse (carryR r t)).1.reverse
  have hU : U.length=width := by simp only [U,norm_length,hlen]
  have hH : H.length=width := by simp only [H,List.length_reverse,norm_length,hlen]
  change rawR r width t src=window (clock t) _ _ U H
  apply list_eq_of_getD
  · rw [rawR_length]
    unfold window
    split <;> simp only [List.length_zipWith,List.length_append,List.length_singleton,
      List.length_cons,List.length_nil,Nat.zero_add,hU,hH,Nat.min_self]
  · intro i hi
    rw [rawR_length] at hi
    unfold window
    by_cases hg : clock t=0
    · simp only [hg,↓reduceIte]
      rw [getD_zip_add _ _ i (by simp only [List.length_append,List.length_singleton,hU];omega)
        (by simp only [List.length_append,List.length_singleton,hH];omega)]
      by_cases hiw : i<width
      · simp [rawR,hg,List.getElem?_append_left,hiw,U,H,hU,hH]
      · have hie : i=width := by omega
        subst i
        simp [rawR,hg,List.getElem?_append_right,U,H,norm_length,hlen]
    · simp only [hg,↓reduceIte]
      rw [getD_zip_add _ _ i (by simp only [List.length_append,List.length_singleton,hU];omega)
        (by simp only [List.length_cons,hH];omega)]
      by_cases hiw : i<width
      · by_cases hi0 : i=0 <;>
          simp [rawR,hg,List.getElem?_append_left,List.getElem_append_left,
            hiw,U,H,hU,hH,List.getElem?_cons,hi0,hw,norm_length,hlen]
      · have hie : i=width := by omega
        subst i
        cases width with
        | zero => omega
        | succ w =>
          simp [rawR,hg,List.getElem?_append_right,U,H,norm_length,hlen]

theorem complement_zip (U H : List Nat)
    (hU : ∀x∈U,x≤9) (hH : ∀x∈H,x≤9) :
    List.zipWith (·+·) (digitComplement U) (digitComplement H)=
      complement (List.zipWith (·+·) U H) := by
  induction U generalizing H with
  | nil => simp [digitComplement,complement]
  | cons u U ih =>
    cases H with
    | nil => simp [digitComplement,complement]
    | cons h H =>
      have hu := hU u (by simp)
      have hh := hH h (by simp)
      have htU : ∀x∈U,x≤9 := fun x hx => hU x (by simp [hx])
      have htH : ∀x∈H,x≤9 := fun x hx => hH x (by simp [hx])
      have he : 9-u+(9-h)=18-(u+h) := by omega
      simp only [digitComplement,List.map_cons,List.zipWith_cons_cons,complement,he]
      exact congrArg (List.cons (18-(u+h))) (ih H htU htH)

theorem window_prefix (g y z yn l h : Nat) (U H : List Nat)
    (hU : ∀x∈U,x≤9) (hH : ∀x∈H,x≤9) (hy : y≤9) (hz : z≤9)
    (hh : g≠0 → h=9-y) :
    window g yn (9-z) (l::digitComplement U) (h::digitComplement H)=
      (l+(if g=0 then h else yn))::complement (window g y z U H) := by
  have hUz : ∀x∈U++[z],x≤9 := by
    simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro hU hz
  by_cases hg : g=0
  · have hHz : ∀x∈H++[z],x≤9 := by
      simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro hH hz
    simpa only [window,hg,↓reduceIte,List.cons_append,List.zipWith_cons_cons,
      digitComplement,List.map_append,List.map_cons,List.map_nil] using
      congrArg (List.cons (l+h)) (complement_zip (U++[z]) (H++[z]) hUz hHz)
  · have hHy : ∀x∈y::H,x≤9 := by simpa using And.intro hy hH
    simpa only [window,hg,↓reduceIte,List.cons_append,List.zipWith_cons_cons,
      hh hg,digitComplement,List.map_append,List.map_cons,List.map_nil] using
      congrArg (List.cons (l+yn)) (complement_zip (U++[z]) (y::H) hUz hHy)

theorem window_suffix (g y z : Nat) (U H : List Nat)
    (hLen : U.length=H.length)
    (hU : ∀x∈U,x≤9) (hH : ∀x∈H,x≤9) (hy : y≤9) (hz : z≤9) :
    window g (9-y) (9-z) (digitComplement U++[9-z]) (digitComplement H++[9-z])=
      complement (window g y z U H)++[2*(9-z)] := by
  have hUz : ∀x∈U++[z],x≤9 := by
    simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro hU hz
  have hlen : (digitComplement U++[9-z]).length=(digitComplement H++[9-z]).length := by
    simp only [List.length_append,List.length_singleton,digitComplement,List.length_map,hLen]
  by_cases hg : g=0
  · have hHz : ∀x∈H++[z],x≤9 := by
      simpa only [List.forall_mem_append,List.forall_mem_singleton] using And.intro hH hz
    simp only [window,hg,↓reduceIte]
    rw [List.zipWith_append hlen]
    have hzip := complement_zip (U++[z]) (H++[z]) hUz hHz
    simp only [digitComplement,List.map_append,List.map_cons,List.map_nil] at hzip ⊢
    rw [hzip]
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.two_mul]
  · have hHy : ∀x∈y::H,x≤9 := by simpa using And.intro hy hH
    simp only [window,hg,↓reduceIte,←List.cons_append]
    rw [List.zipWith_append (by simpa [digitComplement] using hLen)]
    have hzip := complement_zip (U++[z]) (y::H) hUz hHy
    simp only [digitComplement,List.map_append,List.map_cons,List.map_nil] at hzip ⊢
    rw [hzip]
    simp only [List.zipWith_cons_cons,List.zipWith_nil_left,Nat.two_mul]

theorem edge_raw_eq (r width t : Nat) (src dst : List Nat)
    (he : edgeR r width t src dst=true) :
    rawR r width t src=
      if advance t=1 then (leftRow ((t+1)%240)).getD (cut t%20) 0::dst
      else dst++[scalarR r ((t+1)%240)] := by
  simp only [edgeR,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨hw,hs⟩,hd⟩,hb⟩,hbd⟩,hl⟩,hh⟩,hout⟩
  split at hout
  · rename_i ha
    simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout ⊢
    have hne : rawR r width t src≠[] := by
      intro heq
      have hlen := rawR_length r width t src
      rw [heq] at hlen
      simp at hlen
    cases hraw : rawR r width t src with
    | nil => exact False.elim (hne hraw)
    | cons x xs =>
      rw [hraw] at hout
      simp only [List.getD_cons_zero,List.drop_succ_cons,List.drop_zero] at hout
      rw [hout.1,hout.2]
  · rename_i ha
    simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout ⊢
    have hwraw : width<(rawR r width t src).length := by rw [rawR_length];omega
    have htake := List.take_succ_eq_append_getElem hwraw
    have hlast : (rawR r width t src)[width]=scalarR r ((t+1)%240) := by
      simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hwraw,Option.getD_some] using hout.2
    rw [hlast,hout.1,List.take_of_length_le (by rw [rawR_length];omega)] at htake
    exact htake

end W20ScalarGauge
