import P196.Certificates.Returns.UniformTemplates.Repeat

/-! The all-positive mode is exactly growth to infinity of every band.
The converse uses a simultaneous increasing subsequence, then the finite
control theorem; it does not infer this stronger mode from total growth. -/

namespace PaperUniformTemplates

def Diverges {r : Nat} (x : Nat → Fin r → Nat) : Prop :=
  ∀ M,∃ N,∀ t,N≤t → ∀ i,M≤x t i

theorem coordinate_le_sumN {r : Nat} (x : Fin r → Nat) (i : Fin r) : x i≤sumN x := by
  induction r with
  | zero => exact Fin.elim0 i
  | succ r ih =>
    refine Fin.cases (by simp only [sumN]; omega) (fun j=>?_) i
    have hh:=ih (fun k=>x k.succ) j
    simp only [sumN]
    omega

noncomputable def divergenceTime {r : Nat} (x : Nat → Fin r → Nat)
    (h : Diverges x) (M : Nat) : Nat := Classical.choose (h M)

theorem divergenceTime_spec {r : Nat} (x : Nat → Fin r → Nat)
    (h : Diverges x) (M t : Nat) (ht : divergenceTime x h M≤t) (i : Fin r) : M≤x t i :=
  Classical.choose_spec (h M) t ht i

noncomputable def risingTimes {r : Nat} (x : Nat → Fin r → Nat)
    (h : Diverges x) : Nat → Nat
  | 0 => 0
  | n+1 => max (risingTimes x h n+1) (divergenceTime x h (sumN (x (risingTimes x h n))+1))

theorem risingTimes_step {r : Nat} (x : Nat → Fin r → Nat) (h : Diverges x) (n : Nat) :
    risingTimes x h n<risingTimes x h (n+1) := by
  have hh:=Nat.le_max_left (risingTimes x h n+1)
    (divergenceTime x h (sumN (x (risingTimes x h n))+1))
  exact hh

theorem risingCounters_step {r : Nat} (x : Nat → Fin r → Nat) (h : Diverges x)
    (n : Nat) (i : Fin r) : x (risingTimes x h n) i<x (risingTimes x h (n+1)) i := by
  have hh:=divergenceTime_spec x h (sumN (x (risingTimes x h n))+1)
    (risingTimes x h (n+1)) (Nat.le_max_right _ _) i
  have hc:=coordinate_le_sumN (x (risingTimes x h n)) i
  omega

theorem nat_strict_of_steps (f : Nat → Nat) (h : ∀ n,f n<f (n+1))
    (i j : Nat) (hij : i<j) : f i<f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i=j
    · subst i; exact h j
    · exact Nat.lt_trans (ih (by omega)) (h j)

theorem Trace.all_growing_return {r B H D : Nat} (T : Trace r B H D)
    (hd : Diverges T.counter) :
    ∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D true s es := by
  let times:=risingTimes T.counter hd
  obtain ⟨i,j,hij,hctrl,_⟩:=finite_control_increasing_pair (vertices r B H)
    (fun k=>T.control (times k)) (fun k=>T.vertex (times k)) 0
    (fun _=>Fin.elim0)
  have hij' : times i<times j :=
    nat_strict_of_steps times (risingTimes_step T.counter hd) i j hij
  have hcoords : ∀ c,T.counter (times i) c<T.counter (times j) c := by
    intro c
    exact nat_strict_of_steps (fun k=>T.counter (times k) c)
      (fun k=>risingCounters_step T.counter hd k c) i j hij
  have he : times i+(times j-times i)=times j := by omega
  have hc:=T.segment_chain (times i) (times j-times i)
  rw [he,←hctrl] at hc
  have hp : ∀ c,0<displacement (T.segment (times i) (times j-times i)) c := by
    intro c
    rw [T.segment_displacement,he]
    have h:=hcoords c
    omega
  refine ⟨T.control (times i),T.segment (times i) (times j-times i),hc,?_,?_,hp⟩
  · intro hn
    have hl:=T.segment_length (times i) (times j-times i)
    rw [hn,List.length_nil] at hl
    omega
  · intro c
    exact Int.le_of_lt (hp c)

theorem positive_repeat_diverges {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hg : ∀ i,0<displacement es i) : Diverges (cycleCounter H D es) := by
  intro M
  refine ⟨M*es.length,?_⟩
  intro t ht i
  have hq : M≤t/es.length := (Nat.le_div_iff_mul_le hp).mpr ht
  have hpref:=prefixDelta_bounds B H D hH s es hc (t%es.length)
    (Nat.le_of_lt (Nat.mod_lt t hp)) i
  have hcst:=cycleCounter_cast B H D hH s es hc hp (fun i=>Int.le_of_lt (hg i)) t i
  have hgi : (1:Int)≤displacement es i := by have hh:=hg i; omega
  have hm:=Int.mul_le_mul_of_nonneg_left hgi (Int.ofNat_zero_le (t/es.length))
  simp only [Int.mul_one] at hm
  simp only [cycleValue,Int.natCast_add,Int.natCast_mul] at hcst hpref
  omega

def AllOrdinaryWithin (r B H D : Nat) : Prop :=
  ∃ (n : Nat) (T : Trace r B H D),0<n ∧ T.Realizes n ∧ Diverges T.counter

theorem all_ordinary_iff_return {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H) :
    AllOrdinaryWithin r B H D ↔
      ∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D true s es := by
  constructor
  · rintro ⟨_,T,_,_,hd⟩
    exact T.all_growing_return hd
  · rintro ⟨s,es,hg⟩
    have hp:=List.length_pos_iff.mpr hg.2.1
    let T:=repeatTrace B H D hH s es hg.1 hp hg.2.2.1
    obtain ⟨n,hn,he,_⟩:=T.ordinary_realization hr hH
    exact ⟨n,T,hn,he,positive_repeat_diverges B H D hH s es hg.1 hp hg.2.2.2⟩

theorem decision_all_ordinary_iff {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H) :
    decideGrowing r B H D true=true ↔ AllOrdinaryWithin r B H D := by
  rw [decideGrowing_iff B H D hH,all_ordinary_iff_return B H D hr hH]

end PaperUniformTemplates
