import P196.UniformSixRelaxationProbe.OriginalSeedQuery12History.Certificate

/-! Exact origin histories for every saved Query12 parent. The first2911
histories reuse the accepted original certificate. Only the46 additional
parent IDs are new finite obligations. Their original five-history IDs are
copied from the already-returned tuple-transcription result037f6ba5.
No graph, monitor, support search, or source formatter is rerun. -/
namespace UniformSixRelaxationProbe.Query12ParentSuccessor
open SavedFiveHistorySeedCoverage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev ParentId := SavedQuery13ProductCoverage.ParentId
abbrev OriginalId := OriginalSeedQuery12History.OriginalId

private def extraOriginData : Array OriginalId := #[
  ⟨792,by decide⟩, ⟨1302,by decide⟩, ⟨2097,by decide⟩,
  ⟨2379,by decide⟩, ⟨2069,by decide⟩, ⟨2235,by decide⟩,
  ⟨2738,by decide⟩, ⟨2,by decide⟩, ⟨756,by decide⟩,
  ⟨1177,by decide⟩, ⟨2097,by decide⟩, ⟨2097,by decide⟩,
  ⟨2117,by decide⟩, ⟨2379,by decide⟩, ⟨2380,by decide⟩,
  ⟨2379,by decide⟩, ⟨2409,by decide⟩, ⟨2410,by decide⟩,
  ⟨756,by decide⟩, ⟨756,by decide⟩, ⟨1177,by decide⟩,
  ⟨1177,by decide⟩, ⟨2097,by decide⟩, ⟨2097,by decide⟩,
  ⟨2117,by decide⟩, ⟨2379,by decide⟩, ⟨2380,by decide⟩,
  ⟨2379,by decide⟩, ⟨2409,by decide⟩, ⟨2410,by decide⟩,
  ⟨2737,by decide⟩, ⟨2743,by decide⟩, ⟨930,by decide⟩,
  ⟨1778,by decide⟩, ⟨1779,by decide⟩, ⟨792,by decide⟩,
  ⟨930,by decide⟩, ⟨792,by decide⟩, ⟨930,by decide⟩,
  ⟨1302,by decide⟩, ⟨1303,by decide⟩, ⟨1778,by decide⟩,
  ⟨1779,by decide⟩, ⟨1302,by decide⟩, ⟨1778,by decide⟩,
  ⟨1779,by decide⟩]

private theorem extra_origin_shape : extraOriginData.size=46 := by decide

def origin (p : ParentId) : OriginalId :=
  if h : p.val<2911 then ⟨p.val,h⟩
  else extraOriginData.getD (p.val-2911) ⟨0,by decide⟩

theorem origin_of_original (u : OriginalId) :
    origin (OriginalSeedQuery12History.parent u)=u := by
  apply Fin.ext
  simp only [origin,OriginalSeedQuery12History.parent,dif_pos u.isLt]

def HistoryRow (p : ParentId) : Prop :=
  OriginalSeedQuery12History.parentFive p=(SavedFourHistoryTables.D.seed (origin p)).word

instance (p : ParentId) : Decidable (HistoryRow p) := by
  unfold HistoryRow
  infer_instance

def TailAt (n : Nat) : Prop :=
  if h : n<46 then HistoryRow ⟨2911+n,by omega⟩ else True

instance (n : Nat) : Decidable (TailAt n) := by
  unfold TailAt
  split <;> infer_instance

def TailBlock (b : Nat) : Prop := ∀ i : Fin 16, TailAt (16*b+i.val)

instance (b : Nat) : Decidable (TailBlock b) := by
  unfold TailBlock
  infer_instance

private theorem tail_block_0 : TailBlock 0 := by decide +kernel
private theorem tail_block_1 : TailBlock 1 := by decide +kernel
private theorem tail_block_2 : TailBlock 2 := by decide +kernel

private theorem tail_blocks : ∀ b : Fin 3, TailBlock b.val := by
  exact Fin.cases tail_block_0 (Fin.cases tail_block_1
    (Fin.cases tail_block_2 (fun i : Fin 0 => Fin.elim0 i)))

private theorem tail_history (i : Fin 46) : HistoryRow ⟨2911+i.val,by omega⟩ := by
  have hi : i.val<46 := i.isLt
  have hb : i.val/16<3 := by omega
  have hr : i.val%16<16 := Nat.mod_lt _ (by decide)
  have h := tail_blocks ⟨i.val/16,hb⟩ ⟨i.val%16,hr⟩
  have he : 16*(i.val/16)+i.val%16=i.val := by omega
  change TailAt (16*(i.val/16)+i.val%16) at h
  rw [he] at h
  unfold TailAt at h
  rw [dif_pos hi] at h
  exact h

/-- Every Query12 parent retains its exact original saved five-row history. -/
theorem history_row (p : ParentId) : HistoryRow p := by
  by_cases hp : p.val<2911
  · let u : OriginalId := ⟨p.val,hp⟩
    have he : p=OriginalSeedQuery12History.parent u := by
      apply Fin.ext
      rfl
    rw [he]
    unfold HistoryRow
    rw [origin_of_original]
    exact OriginalSeedQuery12History.history_row u
  · have hbound : p.val-2911<46 := by
      have hparent : p.val<2957 := p.isLt
      omega
    let i : Fin 46 := ⟨p.val-2911,hbound⟩
    have he : (⟨2911+i.val,by omega⟩ : ParentId)=p := by
      apply Fin.ext
      dsimp [i]
      omega
    rw [← he]
    exact tail_history i

theorem history_binding (p : ParentId) :
    SavedQuery13ProductCoverage.parentHistory p=
      (SavedFourHistoryTables.D.seed (origin p)).word.at := by
  exact (OriginalSeedQuery12History.parentFive_at p).symm.trans
    (congrArg Five.at (history_row p))

#print axioms origin_of_original
#print axioms history_row
#print axioms history_binding
end UniformSixRelaxationProbe.Query12ParentSuccessor
