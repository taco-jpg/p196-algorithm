import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Count

/-! An ordered interval partition of the original word. Marked intervals
have period at most two; unmarked lengths count the other columns. -/

namespace PaperPeriodTwoBound

open Agent109 PaperIsolatedInterfaces PaperThreeRun

abbrev Part := Nat × Bool

def span : List Part → Nat
  | []=>0
  | (n,_)::ps=>n+span ps

def bands : List Part → Nat
  | []=>0
  | (_,b)::ps=>bands ps+if b then 1 else 0

def defects : List Part → Nat
  | []=>0
  | (n,b)::ps=>defects ps+if b then 0 else n

def PeriodicParts (q : Row) (start : Nat) : List Part → Prop
  | []=>True
  | (n,b)::ps=>(b=true → PeriodicOn q start (start+n)) ∧ PeriodicParts q (start+n) ps

def CoreParts (W : Word) (p start : Nat) : List Part → Prop
  | []=>True
  | (n,b)::ps=>(b=true → ConstantOn (extend W) (start+p) (start+n-p)) ∧
      CoreParts W p (start+n) ps

def HasPartition (W : Word) (r B : Nat) : Prop :=
  ∃ ps,span ps=W.length ∧ bands ps≤r ∧ defects ps≤B ∧ PeriodicParts (extend W) 0 ps

theorem periodic_parts_run (W : Word) (m : Nat) (h : ValidWord W)
    (ho : true∈wordItinerary W m) (ps : List Part) (start : Nat)
    (hp : PeriodicParts (extend W) start ps) : CoreParts (wordIter W m) (2*m) start ps := by
  induction ps generalizing start with
  | nil => trivial
  | cons a ps ih =>
      rcases a with ⟨n,b⟩
      refine ⟨?_,ih (start+n) hp.2⟩
      intro hb
      have hh:=word_constant_core W m h start (start+n) (hp.1 hb) ho
      simpa only [Int.natCast_add,Int.natCast_mul] using hh

theorem extend_slice (W : Word) (start n i : Nat) (hi : i<n) :
    extend ((W.drop start).take n) (i:Int)=extend W ((start+i:Nat):Int) := by
  rw [extend_take _ n i hi,extend_drop]

theorem slice_core_runs (W : Word) (start n p : Nat) (hl : start+n≤W.length)
    (hc : ConstantOn (extend W) (start+p) (start+n-p)) :
    runCount ((W.drop start).take n)≤2*p+1 := by
  have hlen : ((W.drop start).take n).length=n := by simp; omega
  apply core_runs
  rw [hlen]
  obtain ⟨s,hs⟩:=hc
  refine ⟨s,?_⟩
  intro i hi hj
  have hn : 0≤i := by omega
  have hn' : i.toNat<n := by omega
  have he:=extend_slice W start n i.toNat hn'
  have hi' : (i.toNat:Int)=i := by omega
  rw [hi'] at he
  rw [he]
  apply hs <;> omega

theorem slice_split (W : Word) (start a b : Nat) :
    (W.drop start).take (a+b)=(W.drop start).take a++(W.drop (start+a)).take b := by
  rw [List.take_add,List.drop_drop]

theorem cores_count (W : Word) (p start : Nat) (ps : List Part)
    (hl : start+span ps≤W.length) (hc : CoreParts W p start ps) :
    runCount ((W.drop start).take (span ps))≤defects ps+(2*p+1)*bands ps := by
  induction ps generalizing start with
  | nil => simp [span,defects,bands,runCount]
  | cons a ps ih =>
      rcases a with ⟨n,b⟩
      have ht:=ih (start+n) (by simp only [span] at hl; omega) hc.2
      have hr:=runs_append_le ((W.drop start).take n) ((W.drop (start+n)).take (span ps))
      rw [span,slice_split]
      cases b with
      | false =>
          have hp:=runs_le_length ((W.drop start).take n)
          simp only [List.length_take,List.length_drop] at hp
          simp only [defects,bands,Bool.false_eq_true,if_false,Nat.add_zero]
          omega
      | true =>
          have hp:=slice_core_runs W start n p (by simp only [span] at hl; omega) (hc.1 rfl)
          simp only [defects,bands,if_true,Nat.add_zero,Nat.mul_add,Nat.mul_one]
          omega

theorem cores_whole_count (W : Word) (p : Nat) (ps : List Part)
    (hl : span ps≤W.length) (hc : CoreParts W p 0 ps) :
    runCount W≤defects ps+(2*p+1)*bands ps+(W.length-span ps) := by
  have hh:=cores_count W p 0 ps (by omega) hc
  simp only [List.drop_zero] at hh
  have hr:=runs_append_le (W.take (span ps)) (W.drop (span ps))
  rw [List.take_append_drop] at hr
  have ht:=runs_le_length (W.drop (span ps))
  simp only [List.length_drop] at ht
  omega

theorem finite_word_bound_exact (W : Word) (m : Nat) (h : ValidWord W)
    (ho : true∈wordItinerary W m) (ps : List Part)
    (hs : span ps=W.length) (hp : PeriodicParts (extend W) 0 ps) :
    runCount (wordIter W m)≤defects ps+(4*m+1)*bands ps+m := by
  have hw:=word_width_bounds W m h
  have hc:=periodic_parts_run W m h ho ps 0 hp
  have hh:=cores_whole_count (wordIter W m) (2*m) ps (by omega) hc
  rw [hs] at hh
  have he : 2*(2*m)+1=4*m+1 := by omega
  rw [he] at hh
  omega

/-- REPORT_204 Theorem4 for the supplied initial interval partition. -/
theorem finite_word_bound (W : Word) (r B m : Nat) (h : ValidWord W)
    (hp : HasPartition W r B) (ho : true∈wordItinerary W m) :
    runCount (wordIter W m)≤B+(4*m+1)*r+m := by
  obtain ⟨ps,hs,hb,hd,hp⟩:=hp
  have hh:=finite_word_bound_exact W m h ho ps hs hp
  have hm:=Nat.mul_le_mul_left (4*m+1) hb
  omega

theorem finite_word_constant_pieces (W : Word) (r B m : Nat) (h : ValidWord W)
    (hp : HasPartition W r B) (ho : true∈wordItinerary W m) :
    ∃ rs,Reduced rs ∧ expand rs=wordIter W m ∧ rs.length≤B+(4*m+1)*r+m := by
  obtain ⟨rs,hr,he⟩:=reduced_exists (wordIter W m)
  have hb:=finite_word_bound W r B m h hp ho
  rw [←he,runCount_expand rs hr] at hb
  exact ⟨rs,hr,he,hb⟩

end PaperPeriodTwoBound
