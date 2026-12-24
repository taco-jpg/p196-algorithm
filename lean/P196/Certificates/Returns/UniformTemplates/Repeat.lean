import P196.Certificates.Returns.UniformTemplates.Trace
import P196.Certificates.Returns.TemplateDecision.Thresholds

/-! Explicit repetition of every nonnegative closed translation walk.
Initial counters H+D*period protect every prefix; subsequent laps add the
actual total vector, with no unproved whole-orbit update premise. -/

namespace PaperUniformTemplates

open PaperClosedWalkBound Agent110.Accounting P196.PaperAdjacentTransferCounts

def defaultTemplate (r : Nat) : Template r := ⟨fun _=>0,fun _=>[],[],[]⟩
def defaultEdge (r : Nat) : Edge r := (defaultTemplate r,defaultTemplate r,fun _=>0)

def cycleEdge {r : Nat} (es : List (Edge r)) (t : Nat) : Edge r :=
  es.getD (t%es.length) (defaultEdge r)
def cycleControl {r : Nat} (es : List (Edge r)) (t : Nat) : Template r := (cycleEdge es t).1
def prefixDelta {r : Nat} (es : List (Edge r)) (n : Nat) (i : Fin r) : Int :=
  sumPrefix (fun j=>(es.getD j (defaultEdge r)).2.2 i) n

theorem prefixDelta_total {r : Nat} (es : List (Edge r)) (i : Fin r) :
    prefixDelta es es.length i=displacement es i := by
  rw [prefixDelta,PaperTemplateDecision.sumPrefix_eq_sumOn_range]
  exact sumOn_index es (defaultEdge r) (fun e=>e.2.2 i)

theorem prefixDelta_bounds {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es)
    (n : Nat) (hn : n≤es.length) (i : Fin r) :
    -((D*es.length:Nat):Int)≤prefixDelta es n i ∧
      prefixDelta es n i≤((D*es.length:Nat):Int) := by
  have hh:=PaperTemplateDecision.prefix_bounds
    (fun j=>(es.getD j (defaultEdge r)).2.2 i) D n (by
      intro j hj
      have he:=(PaperTemplateDecision.chain_getD (graph r B H D) s s es
        (defaultEdge r) hc j (by omega)).1
      have hb:=weight_bound B H D hH i.val _ he
      rwa [weight_coordinate i] at hb)
  have hm:=Nat.mul_le_mul_left D hn
  exact ⟨by change -((D*es.length:Nat):Int)≤_ ; dsimp [prefixDelta]; omega,
    by change _≤((D*es.length:Nat):Int); dsimp [prefixDelta]; omega⟩

theorem divmod_step (t m : Nat) (hm : 0<m) :
    (t%m+1<m ∧ (t+1)/m=t/m ∧ (t+1)%m=t%m+1) ∨
      (t%m+1=m ∧ (t+1)/m=t/m+1 ∧ (t+1)%m=0) := by
  have hd : t+1=m*(t/m)+(t%m+1) := by have h:=Nat.div_add_mod t m; omega
  have hq : (t+1)/m=t/m+(t%m+1)/m := by rw [hd,Nat.mul_add_div hm]
  have hr : (t+1)%m=(t%m+1)%m := by rw [hd,Nat.mul_add_mod]
  by_cases hl : t%m+1<m
  · exact Or.inl ⟨hl,by rw [hq,Nat.div_eq_of_lt hl,Nat.add_zero],by rw [hr,Nat.mod_eq_of_lt hl]⟩
  · have he : t%m+1=m := by have h:=Nat.mod_lt t hm; omega
    exact Or.inr ⟨he,by rw [hq,he,Nat.div_self hm],by rw [hr,he,Nat.mod_self]⟩

def cycleValue {r : Nat} (H D : Nat) (es : List (Edge r)) (t : Nat) (i : Fin r) : Int :=
  ((H+D*es.length:Nat):Int)+((t/es.length:Nat):Int)*displacement es i+prefixDelta es (t%es.length) i

def cycleCounter {r : Nat} (H D : Nat) (es : List (Edge r)) (t : Nat) (i : Fin r) : Nat :=
  (cycleValue H D es t i).toNat

theorem cycleValue_step {r : Nat} (H D : Nat) (es : List (Edge r))
    (hp : 0<es.length) (t : Nat) (i : Fin r) :
    cycleValue H D es (t+1) i=cycleValue H D es t i+(cycleEdge es t).2.2 i := by
  obtain ⟨hl,hq,hm⟩|⟨he,hq,hm⟩:=divmod_step t es.length hp
  · simp only [cycleValue,hq,hm,prefixDelta,sumPrefix,cycleEdge]
    omega
  · have ht : displacement es i=prefixDelta es (t%es.length) i+(cycleEdge es t).2.2 i := by
      calc
        _=prefixDelta es es.length i := (prefixDelta_total es i).symm
        _=prefixDelta es (t%es.length+1) i := congrArg (fun n=>prefixDelta es n i) he.symm
        _=_ := rfl
    simp only [cycleValue,hq,hm,prefixDelta,sumPrefix,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul,Int.add_zero]
    dsimp [prefixDelta] at ht
    omega

theorem cycleValue_lower {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hg : ∀ i,0≤displacement es i) (t : Nat) (i : Fin r) :
    (H:Int)≤cycleValue H D es t i := by
  have hb:=prefixDelta_bounds B H D hH s es hc (t%es.length)
    (Nat.le_of_lt (Nat.mod_lt t hp)) i
  have hm:=Int.mul_nonneg (Int.ofNat_zero_le (t/es.length)) (hg i)
  simp only [cycleValue,Int.natCast_add,Int.natCast_mul] at *
  omega

theorem cycleCounter_cast {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hg : ∀ i,0≤displacement es i) (t : Nat) (i : Fin r) :
    (cycleCounter H D es t i:Int)=cycleValue H D es t i := by
  apply Int.toNat_of_nonneg
  have h:=cycleValue_lower B H D hH s es hc hp hg t i
  omega

theorem cycleCounter_lower {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hg : ∀ i,0≤displacement es i) (t : Nat) : Lower H (cycleCounter H D es t) := by
  intro i
  have h:=cycleValue_lower B H D hH s es hc hp hg t i
  have he:=cycleCounter_cast B H D hH s es hc hp hg t i
  omega

theorem cycleCounter_step {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hg : ∀ i,0≤displacement es i) (t : Nat) (i : Fin r) :
    (cycleCounter H D es (t+1) i:Int)=(cycleCounter H D es t i:Int)+(cycleEdge es t).2.2 i := by
  rw [cycleCounter_cast B H D hH s es hc hp hg (t+1) i,
    cycleCounter_cast B H D hH s es hc hp hg t i]
  exact cycleValue_step H D es hp t i

theorem cycleEdge_member_next {r : Nat} (B H D : Nat) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length) (t : Nat) :
    cycleEdge es t∈(graph r B H D).edges ∧ (cycleEdge es t).2.1=cycleControl es (t+1) := by
  have hh:=PaperTemplateDecision.closed_getD_next (graph r B H D) s es (defaultEdge r)
    hc (t%es.length) (Nat.mod_lt t hp)
  have hm : (t%es.length+1)%es.length=(t+1)%es.length := by
    simp only [Nat.add_mod,Nat.mod_mod]
  refine ⟨hh.1,?_⟩
  change (es.getD (t%es.length) (defaultEdge r)).2.1=
    (es.getD ((t+1)%es.length) (defaultEdge r)).1
  simpa only [graph,hm] using hh.2

theorem cycleCounter_edge {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hg : ∀ i,0≤displacement es i) (t : Nat) :
    counterEdge (cycleControl es) (cycleCounter H D es) t=cycleEdge es t := by
  have hn:=(cycleEdge_member_next B H D s es hc hp t).2
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact hn.symm
    · funext i
      have hh:=cycleCounter_step B H D hH s es hc hp hg t i
      change (cycleCounter H D es (t+1) i:Int)-(cycleCounter H D es t i:Int)=(cycleEdge es t).2.2 i
      omega

def repeatTrace {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hg : ∀ i,0≤displacement es i) : Trace r B H D where
  control:=cycleControl es
  counter:=cycleCounter H D es
  lower:=cycleCounter_lower B H D hH s es hc hp hg
  edge:=by
    intro t
    rw [cycleCounter_edge B H D hH s es hc hp hg t]
    exact (cycleEdge_member_next B H D s es hc hp t).1

theorem cycleCounter_initial {r : Nat} (H D : Nat) (es : List (Edge r)) (i : Fin r) :
    cycleCounter H D es 0 i=H+D*es.length := by
  simp only [cycleCounter,cycleValue,Nat.zero_div,Nat.zero_mod,prefixDelta,sumPrefix,
    Int.natCast_zero,Int.zero_mul,Int.add_zero]
  omega

theorem cycleControl_initial {r : Nat} (B H D : Nat) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length) :
    cycleControl es 0=s := by
  exact (PaperTemplateDecision.chain_getD (graph r B H D) s s es (defaultEdge r) hc 0 hp).2.1 rfl

theorem cycleCounter_laps {r : Nat} (B H D : Nat) (hH : 0<H) (s : Template r)
    (es : List (Edge r)) (hc : (graph r B H D).Chain s s es) (hp : 0<es.length)
    (hg : ∀ i,0≤displacement es i) (k : Nat) (i : Fin r) :
    (cycleCounter H D es (k*es.length) i:Int)=(H+D*es.length:Int)+(k:Int)*displacement es i := by
  rw [cycleCounter_cast B H D hH s es hc hp hg]
  simp only [cycleValue,Nat.mul_div_cancel k hp,Nat.mul_mod_left,prefixDelta,sumPrefix,Int.add_zero,
    Int.natCast_add,Int.natCast_mul]

theorem growing_walk_ordinary {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H)
    (all : Bool) (s : Template r) (es : List (Edge r)) (h : GrowingWalk B H D all s es) :
    ∃ (n : Nat) (T : Trace r B H D),0<n ∧ T.Realizes n ∧
      (∀ i,T.counter 0 i=H+D*es.length) ∧ Lychrel196.IsLychrel (Lychrel196.step n) := by
  let T:=repeatTrace B H D hH s es h.1 (List.length_pos_iff.mpr h.2.1) h.2.2.1
  obtain ⟨n,hn,he,hs⟩:=T.ordinary_realization hr hH
  exact ⟨n,T,hn,he,cycleCounter_initial H D es,hs⟩

theorem ordinary_within_iff_return {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H) :
    OrdinaryWithin r B H D ↔
      ∃ (s : Template r) (es : List (Edge r)),GrowingWalk B H D false s es := by
  constructor
  · exact ordinary_within_growing_return B H D hr hH
  · rintro ⟨s,es,hg⟩
    obtain ⟨n,T,hn,he,_,_⟩:=growing_walk_ordinary B H D hr hH false s es hg
    exact ⟨n,T,hn,he⟩

theorem decision_ordinary_iff {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H) :
    decideGrowing r B H D false=true ↔ OrdinaryWithin r B H D := by
  rw [decideGrowing_iff B H D hH,ordinary_within_iff_return B H D hr hH]

theorem decision_lychrel_seed {r : Nat} (B H D : Nat) (hr : 0<r) (hH : 0<H)
    (hd : decideGrowing r B H D false=true) :
    ∃ n,0<n ∧ Lychrel196.IsLychrel (Lychrel196.step n) := by
  obtain ⟨s,es,hg⟩:=(decideGrowing_iff B H D hH false).mp hd
  obtain ⟨n,_,hn,_,_,hs⟩:=growing_walk_ordinary B H D hr hH false s es hg
  exact ⟨n,hn,hs⟩

end PaperUniformTemplates
