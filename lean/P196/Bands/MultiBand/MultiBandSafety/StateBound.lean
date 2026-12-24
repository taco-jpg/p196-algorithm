import P196.Bands.MultiBand.MultiBandSafety.Relength
import P196.Bands.Interfaces.InterfaceDictionary.Enumeration

/-! Explicit finite state cover of size18^r*(sum_{j<=H}19^j)^(r+1).
Run lengths are excluded from the encoded interface state; canonicality
and center symmetry only restrict this cover further. -/

namespace PaperMultiBandSafety

open Agent109 PaperMultiBand PaperInterfaceDictionary P196.Agent9.Ensemble

def non9Labels : List Nat := (List.range 19).filter (fun s=>decide (s≠9))

theorem non9Labels_length : non9Labels.length=18 := by decide
theorem non9Labels_nodup : non9Labels.Nodup := by decide
theorem mem_non9Labels (s : Nat) : s∈non9Labels ↔ s≤18 ∧ s≠9 := by
  simp only [non9Labels,List.mem_filter,List.mem_range,decide_eq_true_eq]
  omega

abbrev Encoding := List Nat × List Word
def encode (S : Config) : Encoding :=
  ((S.first::S.rest).map Layer.symbol,(S.first::S.rest).map Layer.block++[S.center])

def Capped (S : Config) (H : Nat) : Prop :=
  (∀ l, l∈S.first::S.rest → l.block.length≤H) ∧ S.center.length≤H

def stateCover (H r : Nat) : List Encoding :=
  (wordChoices non9Labels r).flatMap (fun ss=>
    (wordChoices (boundedWords H) (r+1)).map (fun bs=>(ss,bs)))

theorem stateCover_length (H r : Nat) :
    (stateCover H r).length=18^r*(coreCount H)^(r+1) := by
  rw [stateCover,length_flatMap_map,length_wordChoices,length_wordChoices,
    non9Labels_length,boundedWords_length]

theorem stateCover_nodup (H r : Nat) : (stateCover H r).Nodup := by
  exact nodup_flatMap_map _ _ (fun ss bs=>(ss,bs))
    (wordChoices_nodup non9Labels non9Labels_nodup r)
    (wordChoices_nodup (boundedWords H) (boundedWords_nodup H) (r+1))
    (fun _ _ _ _ _ _ _ _ h=>Prod.mk.inj h)

theorem bounded_state_in_cover (S : Config) (H r : Nat) (hv : S.Valid)
    (hcap : Capped S H) (hr : dimension S=r) : encode S∈stateCover H r := by
  apply List.mem_flatMap.mpr
  refine ⟨(S.first::S.rest).map Layer.symbol,?_,?_⟩
  · apply (mem_wordChoices _ _ _).mpr
    refine ⟨by simpa [dimension] using hr,?_⟩
    intro a ha
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp ha
    exact (mem_non9Labels l.symbol).mpr (hv.1 l hl).2
  · apply List.mem_map.mpr
    refine ⟨(S.first::S.rest).map Layer.block++[S.center],?_,rfl⟩
    apply (mem_wordChoices _ _ _).mpr
    refine ⟨?_,?_⟩
    · simp only [List.length_append,List.length_map,List.length_cons,List.length_nil]
      dsimp [dimension] at hr
      omega
    · intro W hW
      simp only [List.mem_append,List.mem_singleton] at hW
      rcases hW with hW | rfl
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hW
        exact (mem_boundedWords_iff H l.block).mpr ⟨hcap.1 l hl,(hv.1 l hl).1⟩
      · exact (mem_boundedWords_iff H S.center).mpr ⟨hcap.2,hv.2⟩

theorem shorten_of_maps (ls ts : List Layer)
    (hs : ls.map Layer.symbol=ts.map Layer.symbol)
    (hb : ls.map Layer.block=ts.map Layer.block) : shorten ls=shorten ts := by
  induction ls generalizing ts with
  | nil =>
    cases ts with
    | nil => rfl
    | cons t ts => simp at hs
  | cons l ls ih =>
    cases ts with
    | nil => simp at hs
    | cons t ts =>
      have hsym := List.cons.inj hs
      have hblk := List.cons.inj hb
      change shortLayer l::shorten ls=shortLayer t::shorten ts
      rw [ih ts hsym.2 hblk.2]
      have he : shortLayer l=shortLayer t := by
        cases l with
        | mk lb ls le => cases t with
          | mk tb ts te =>
            have hbe : lb=tb := hblk.1
            have hse : ls=ts := hsym.1
            simp only [shortLayer,hbe,hse]
      rw [he]

theorem encoding_injective_on_shapes (S T : Config) (h : encode S=encode T) : short S=short T := by
  have hh := Prod.mk.inj h
  have hlen : (S.first::S.rest).length=(T.first::T.rest).length := by
    have he := congrArg List.length hh.1
    simpa only [List.length_map] using he
  have hb := List.append_inj hh.2 (by simpa only [List.length_map] using hlen)
  have hl := shorten_of_maps _ _ hh.1 hb.1
  have hc : S.center=T.center := (List.cons.inj hb.2).1
  have hl' := List.cons.inj hl
  cases S
  cases T
  dsimp only [short] at hl' hc ⊢
  change Config.mk _ _ _=Config.mk _ _ _
  change shortLayer _=shortLayer _ ∧ shorten _=shorten _ at hl'
  rw [hl'.1,hl'.2,hc]

theorem finite_state_cover (H r : Nat) :
    ∃ states : List Encoding, states.Nodup ∧ states.length=18^r*(coreCount H)^(r+1) ∧
      (∀ S, S.Valid → Capped S H → dimension S=r → encode S∈states) ∧
      (∀ S T, encode S=encode T → short S=short T) :=
  ⟨stateCover H r,stateCover_nodup H r,stateCover_length H r,
    fun S hv hcap hr=>bounded_state_in_cover S H r hv hcap hr,encoding_injective_on_shapes⟩

end PaperMultiBandSafety
