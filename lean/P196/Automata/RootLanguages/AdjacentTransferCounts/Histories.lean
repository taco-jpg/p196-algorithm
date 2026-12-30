import P196.Automata.RootLanguages.AdjacentTransferCounts.Walks

/-! A complete block/history correspondence transfers finite multigraph
counts to literal histories, using exact head/tail recovery for injectivity. -/
namespace P196.PaperAdjacentTransferCounts

structure HistoryModel {V E : Type} (G : FiniteGraph V E) (H : Type) where
  Run : Nat → V → V → H → Prop
  BlockValid : E → Prop
  empty : V → H
  glue : E → H → H
  first : H → V
  head : H → E
  tail : H → H
  rank : V → Nat
  rank_value : Nat
  zero_eq : ∀ s t h, Run 0 s t h → t=s ∧ h=empty s
  empty_run : ∀ s, s ∈ G.vertices → Run 0 s s (empty s)
  first_run : ∀ k s t h, Run k s t h → first h=s
  glue_run : ∀ e k t h, BlockValid e → Run k (G.target e) t h →
    Run (k+1) (G.source e) t (glue e h)
  split_run : ∀ k s t h, Run (k+1) s t h → ∃ e tail,
    BlockValid e ∧ G.source e=s ∧ Run k (G.target e) t tail ∧ h=glue e tail
  block_mem : ∀ e, e ∈ G.edges ↔ BlockValid e ∧ G.source e ∈ G.vertices ∧ G.target e ∈ G.vertices
  block_rank : ∀ e, BlockValid e → rank (G.target e) ≤ rank (G.source e) ∧
    (rank (G.target e)=rank (G.source e) → G.source e ∈ G.vertices ∧ G.target e ∈ G.vertices)
  vertex_rank : ∀ s, s ∈ G.vertices → rank s=rank_value
  head_glue : ∀ e k t h, BlockValid e → Run k (G.target e) t h → head (glue e h)=e
  tail_glue : ∀ e k t h, BlockValid e → Run k (G.target e) t h → tail (glue e h)=h

namespace HistoryModel

variable {V E H : Type} {G : FiniteGraph V E} (M : HistoryModel G H)

theorem run_rank (k : Nat) (s t : V) (h : H) (hh : M.Run k s t h) : M.rank t ≤ M.rank s := by
  induction k generalizing s h with
  | zero => rw [(M.zero_eq s t h hh).1]; exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨e,tail,he,hs,ht,_⟩ := M.split_run k s t h hh
    have h1 := (M.block_rank e he).1
    have h2 := ih _ tail ht
    rw [hs] at h1
    omega

theorem closed_active (k : Nat) (hk : 0 < k) (s : V) (h : H)
    (hh : M.Run k s s h) : s ∈ G.vertices := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨e,tail,he,hs,ht,_⟩ := M.split_run k s s h hh
    have h1 := M.block_rank e he
    have h2 := M.run_rank k _ s tail ht
    have heq : M.rank (G.target e)=M.rank (G.source e) := by rw [← hs] at h2; omega
    simpa only [hs] using (h1.2 heq).1

theorem recurrent_split (k : Nat) (s t : V) (h : H)
    (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) (hh : M.Run (k+1) s t h) :
    ∃ e tail, e ∈ G.edges ∧ G.source e=s ∧ M.Run k (G.target e) t tail ∧ h=M.glue e tail := by
  obtain ⟨e,tail,he,hsource,htail,heq⟩ := M.split_run k s t h hh
  have h1 := M.block_rank e he
  have h2 := M.run_rank k _ t tail htail
  have h3 := M.vertex_rank s hs
  have h4 := M.vertex_rank t ht
  have hsame : M.rank (G.target e)=M.rank (G.source e) := by rw [hsource] at *; omega
  refine ⟨e,tail,(M.block_mem e).mpr ⟨he,(h1.2 hsame).1,(h1.2 hsame).2⟩,
    hsource,htail,heq⟩

def encode (M : HistoryModel G H) (s : V) : List E → H
  | [] => M.empty s
  | e::es => M.glue e (encode M (G.target e) es)

def decode (M : HistoryModel G H) : Nat → H → List E
  | 0,_ => []
  | k+1,h => M.head h :: decode M k (M.tail h)

theorem encode_run (es : List E) (s t : V) (hs : s ∈ G.vertices)
    (hc : G.Chain s t es) : M.Run es.length s t (M.encode s es) := by
  induction es generalizing s with
  | nil =>
    change s=t at hc
    subst t
    exact M.empty_run s hs
  | cons e es ih =>
    obtain ⟨he,heq,hc⟩ := hc
    have ht := ih _ (G.edge_vertices e he).2 hc
    have hh := M.glue_run e es.length t _ ((M.block_mem e).mp he).1 ht
    simpa only [heq,List.length_cons,encode] using hh

theorem decode_encode (es : List E) (s t : V) (hs : s ∈ G.vertices)
    (hc : G.Chain s t es) : M.decode es.length (M.encode s es)=es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨he,heq,hc⟩ := hc
    have ht := M.encode_run es _ t (G.edge_vertices e he).2 hc
    have hb := ((M.block_mem e).mp he).1
    simp only [List.length_cons,encode,decode,M.head_glue e _ _ _ hb ht,M.tail_glue e _ _ _ hb ht]
    rw [ih _ (G.edge_vertices e he).2 hc]

theorem run_encoding (k : Nat) (s t : V) (h : H) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices) :
    M.Run k s t h ↔ ∃ es, es.length=k ∧ G.Chain s t es ∧ h=M.encode s es := by
  induction k generalizing s h with
  | zero =>
    constructor
    · intro hh
      obtain ⟨he,hh⟩ := M.zero_eq s t h hh
      exact ⟨[],rfl,he.symm,hh⟩
    · rintro ⟨es,hlen,hc,rfl⟩
      have he : es=[] := List.length_eq_zero_iff.mp hlen
      subst es
      exact M.encode_run [] s t hs hc
  | succ k ih =>
    constructor
    · intro hh
      obtain ⟨e,tail,he,hsource,htail,heq⟩ := M.recurrent_split k s t h hs ht hh
      obtain ⟨es,hlen,hc,hencode⟩ := (ih _ tail (G.edge_vertices e he).2).mp htail
      exact ⟨e::es,by simp [hlen],⟨he,hsource,hc⟩,by simpa only [encode,hencode] using heq⟩
    · rintro ⟨es,hlen,hc,rfl⟩
      have hr := M.encode_run es s t hs hc
      rwa [hlen] at hr

variable [DecidableEq V]

def histories (k : Nat) : List H := (G.closedWalks k).map (fun p => M.encode p.1 p.2)

theorem mem_histories (k : Nat) (hk : 0 < k) (h : H) :
    h ∈ M.histories k ↔ M.Run k (M.first h) (M.first h) h := by
  constructor
  · intro hm
    obtain ⟨⟨s,es⟩,hp,he⟩ := List.mem_map.mp hm
    obtain ⟨hs,hlen,hc⟩ := (G.mem_closedWalks k s es).mp hp
    have hr := M.encode_run es s s hs hc
    rw [hlen,he] at hr
    have hstart := M.first_run k s s h hr
    simpa only [hstart] using hr
  · intro hh
    have hs := M.closed_active k hk _ h hh
    obtain ⟨es,hlen,hc,he⟩ := (M.run_encoding k _ _ h hs hs).mp hh
    exact List.mem_map.mpr ⟨(M.first h,es),(G.mem_closedWalks k _ es).mpr ⟨hs,hlen,hc⟩,he.symm⟩

theorem encode_injective (k : Nat) {a b : V × List E}
    (ha : a ∈ G.closedWalks k) (hb : b ∈ G.closedWalks k)
    (he : M.encode a.1 a.2=M.encode b.1 b.2) : a=b := by
  obtain ⟨as,al,ac⟩ := (G.mem_closedWalks k a.1 a.2).mp ha
  obtain ⟨bs,bl,bc⟩ := (G.mem_closedWalks k b.1 b.2).mp hb
  have hsa := M.first_run _ _ _ _ (M.encode_run a.2 a.1 a.1 as ac)
  have hsb := M.first_run _ _ _ _ (M.encode_run b.2 b.1 b.1 bs bc)
  have he1 : a.1=b.1 := by rw [← hsa,← hsb,he]
  have hea := M.decode_encode a.2 a.1 a.1 as ac
  have heb := M.decode_encode b.2 b.1 b.1 bs bc
  rw [al] at hea
  rw [bl] at heb
  have he2 : a.2=b.2 := by rw [← hea,← heb,he]
  exact Prod.ext he1 he2

theorem histories_nodup (k : Nat) : (M.histories k).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem ?_ (G.closedWalks_nodup k)
  intro a b ha hb hab he
  exact hab (M.encode_injective k ha hb he)

theorem histories_length (k : Nat) :
    (M.histories k).length=matrixTrace G.vertices (matPower G.vertices G.weight k) := by
  rw [histories,List.length_map,G.closedWalks_length]

/-- Complete raw-history enumeration with no duplicates and the exact
trace count. The source model supplies genuine block splitting and recovery. -/
theorem exact_trace_count (k : Nat) (hk : 0 < k) :
    (M.histories k).Nodup ∧
      (∀ h, h ∈ M.histories k ↔ M.Run k (M.first h) (M.first h) h) ∧
      (M.histories k).length=matrixTrace G.vertices (matPower G.vertices G.weight k) :=
  ⟨M.histories_nodup k,M.mem_histories k hk,M.histories_length k⟩

end HistoryModel
end P196.PaperAdjacentTransferCounts
