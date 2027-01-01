import InternalNeutralSharpHeadAlias
import NeutralSwitchNumeric
namespace Fusion196.AntiTwinLift
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.NestedZeroGluing
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def twin (s:State):State:=⟨s.overflow,1-s.low,1-s.high,
    if s.overflow=0 then -1 else 9-s.delay,true⟩
def good (s:State):Prop:=s.overflow≤1 ∧ s.low≤1 ∧ s.high≤1 ∧
    (s.overflow=0→s.delay= -1) ∧ (s.overflow=1→0≤s.delay∧s.delay≤9)
def comp (P:List Nat):List Nat:=P.map (fun q=>18-q)
theorem initial_good (g:Nat)(hg:g≤1):good (initial g):=by
  have h:g=0∨g=1:=by omega
  rcases h with rfl|rfl <;> simp [good,initial]
theorem next_good {s t:State}{q:Nat}(hs:good s)(h:Transition s q t):good t:=by
  obtain ⟨hg,hl,_,_,_⟩:=hs
  obtain ⟨hq,_,hb,_,ht⟩:=h
  rw [ht]
  simp only [good,nextState]
  refine ⟨hg,by omega,hb,?_,?_⟩
  · intro h;rw [h];rfl
  · intro h;rw [h];simp;omega
theorem comp_transition {s t:State}{q:Nat}(hs:good s)(h:Transition s q t):
    Transition (twin s) (18-q) (twin t)∧
    emit (twin s) (18-q) (twin t).high=18-emit s q t.high:=by
  obtain ⟨hg,hl,hh,hd0,hd1⟩:=hs
  obtain ⟨hq,_,hb,he,ht⟩:=h
  have hL:(18-q+(1-s.low))/10=1-(q+s.low)/10:=by omega
  have hH:(18-q+(1-t.high))/10=1-s.high:=by omega
  have hLm:(18-q+(1-s.low))%10=9-(q+s.low)%10:=by omega
  have hHm:(18-q+(1-t.high))%10=9-(q+t.high)%10:=by omega
  have hC:(twin (nextState s q t.high))=
      nextState (twin s) (18-q) (1-t.high):=by
    unfold twin nextState
    simp only [hL]
    split
    · simp
    · rw [hHm]
      simp only [Int.ofNat_eq_coe,Int.ofNat_sub (by omega : (q+t.high)%10≤9)]
      rfl
  refine ⟨?_,?_⟩
  · refine ⟨by omega,by simp [twin],by simp [twin],hH,?_⟩
    exact (congrArg twin ht).trans hC
  · unfold emit twin
    simp only [hLm,hHm]
    by_cases h0:s.overflow=0
    · simp [h0]
      omega
    · have h1:s.overflow=1:=by omega
      obtain ⟨hda,hdb⟩:=hd1 h1
      have hd:(9-s.delay).toNat=9-s.delay.toNat:=by omega
      simp [h0,hd]
      omega
theorem comp_walk {s t:State}{xs ys:List Nat}(hs:good s)(h:Walk s t xs ys):
    Walk (twin s) (twin t) (comp xs) (comp ys):=by
  induction h with
  |nil _=>exact Walk.nil _
  |cons he hw ih=>
    obtain ⟨hT,hE⟩:=comp_transition hs he
    have hW:=Walk.cons hT (ih (next_good hs he))
    simpa only [comp,List.map_cons,hE] using hW

def antiExact (g:Nat):State:=twin (initial g)
def antiAlias:State:=⟨1,0,0,9,true⟩

theorem anti_alias_transition {x:Nat}{t:State}(hx:x≤8)(h:Transition (antiExact 1) x t):
    Transition antiAlias x t ∧ emit antiAlias x t.high=emit (antiExact 1) x t.high:=by
  obtain ⟨hq,_,hb,he,ht⟩:=h
  have h0:x/10=0:=by omega
  have h1:(x+1)/10=0:=by omega
  refine ⟨⟨hq,by simp [antiAlias],hb,he,?_⟩,?_⟩
  · rw [ht]
    simp [antiExact,twin,initial,antiAlias,nextState,h0,h1]
  · simp [antiExact,twin,initial,antiAlias,emit]
    omega

theorem anti_alias_walk {x:Nat}{xs ys:List Nat}{s:State}(hx:x≤8)
    (h:Walk (antiExact 1) s (x::xs) ys):Walk antiAlias s (x::xs) ys:=by
  cases h with
  |cons he hw=>
    obtain ⟨hT,hE⟩:=anti_alias_transition hx he
    simpa only [hE] using Walk.cons hT hw

def seam (g:Nat)(P:List Nat)(s:State):Prop:=
  s=antiExact g∨(g=1∧s=antiAlias∧∃x xs,P=x::xs∧10≤x)

theorem twin_initial (g:Nat)(hg:g≤1):twin (antiExact g)=started (initial g):=by
  have h:g=0∨g=1:=by omega
  rcases h with rfl|rfl <;> decide

theorem twin_alias:twin antiAlias=Fusion196.InternalNeutralSharpHeadAlias.matchedG:=by decide

theorem clone_walk {g:Nat}{P Q:List Nat}{s:State}(hg:g≤1)
    (h:Walk (initial g) s P Q)(hS:seam g P s):
    Walk (initial g) (twin s) (P++comp P) (Q++comp Q):=by
  have hW:=comp_walk (initial_good g hg) h
  rcases hS with he|⟨he,hs,x,xs,hP,hx⟩
  · change Walk (antiExact g) (twin s) (comp P) (comp Q) at hW
    rw [←he] at hW
    have hw:Walk s (twin s) (comp P) (comp Q):=hW
    exact appendWalk h hw
  · subst g
    have hx18:x≤18:=by
      have h':Walk (initial 1) s (x::xs) Q:=by simpa only [hP] using h
      cases h' with
      |cons he _=>exact he.1
    have hw':Walk (antiExact 1) (twin s) ((18-x)::comp xs) (comp Q):=by
      simpa only [hP,comp,List.map_cons,antiExact] using hW
    have kk:=anti_alias_walk (x:=18-x) (by omega) hw'
    exact appendWalk h (by simpa only [hP,comp,List.map_cons,hs] using kk)

theorem charge_transition {s t:State}{q:Nat}(hs:good s)(h:Transition s q t):
    (emit s q t.high+t.low+s.high+t.delay.toNat)%9=
      (2*q+s.low+t.high+s.delay.toNat)%9:=by
  obtain ⟨hg,hl,hh,hd0,hd1⟩:=hs
  obtain ⟨hq,_,hb,he,ht⟩:=h
  have hL:t.low=(q+s.low)/10:=by rw [ht];rfl
  by_cases h0:s.overflow=0
  · have hsd:s.delay.toNat=0:=by rw [hd0 h0];rfl
    have htd:t.delay.toNat=0:=by rw [ht];simp [nextState,h0]
    simp only [emit,h0,if_true,hL,←he,hsd,htd]
    omega
  · have h1:s.overflow=1:=by omega
    have htd:t.delay.toNat=(q+t.high)%10:=by rw [ht];simp only [nextState,h0,if_false,Int.ofNat_eq_coe,Int.toNat_ofNat]
    simp only [emit,h0,if_false,hL,←he,htd]
    omega

theorem charge_walk {s t:State}{P Q:List Nat}(hs:good s)(h:Walk s t P Q):
    (Q.sum+t.low+s.high+t.delay.toNat)%9=(2*P.sum+s.low+t.high+s.delay.toNat)%9:=by
  induction h with
  |nil _=>simp
  |cons he hw ih=>
    have e1:=charge_transition hs he
    have e2:=ih (next_good hs he)
    simp only [List.sum_cons]
    omega

theorem seam_charge {g:Nat}{s:State}{P Q:List Nat}(hg:g≤1)
    (h:Walk (initial g) s P Q)(hS:seam g P s):Q.sum%9=(2*P.sum)%9:=by
  have hq:=charge_walk (initial_good g hg) h
  rcases hS with hs|⟨hr,hs,_,_,_,_⟩
  · have h0:g=0∨g=1:=by omega
    rcases h0 with rfl|rfl
    · simp [hs,antiExact,twin,initial] at hq
      omega
    · simp [hs,antiExact,twin,initial] at hq
      omega
  · subst g
    simp [hs,antiAlias,initial] at hq
    omega

theorem seam_nonzero {g:Nat}{s:State}{P Q:List Nat}(hg:g≤1)
    (h:Walk (initial g) s P Q)(hS:seam g P s)(h0:P.sum%9≠0):Q.sum%9≠0:=by
  rw [seam_charge hg h hS]
  omega

def wrap (P:List Nat)(a:Word):Word:=⟨P++comp P++a.pairs,a.center⟩

/-- Prefix this genuine inner orbit by its own arbitrary finite prefix
and the complementary copy. Exact twin port or the delay-compensated
alias guarantees identical inner state and untouched true terminal. -/
theorem wrap_step {g:Nat}{P Q rest:List Nat}{s:State}{a b:Word}(hg:g≤1)
    (h:Walk (initial g) s P Q)(hS:seam g P s)
    (ha:a.pairs=P++rest)(hinner:ClockStep g a b):ClockStep g (wrap P a) (wrap Q b):=by
  have hclone:=clone_walk hg h hS
  obtain ⟨t,ys,hW,hT,hY,hC⟩:=hinner
  have hW':Walk (twin s) (started t) a.pairs ys:=by
    rcases hS with hs|⟨he,hs,x,xs,hP,hx⟩
    · rw [hs,twin_initial g hg]
      exact started_walk hW
    · subst g
      rw [hs,twin_alias]
      have w':Walk (initial 1) t (x::(xs++rest)) ys:=by
        simpa only [ha,hP,List.cons_append] using hW
      have hh:=Fusion196.InternalNeutralSharpHeadAlias.matched_head_walk hx w'
      have hh':Walk (Fusion196.InternalNeutralSharpHeadAlias.matchedG) t a.pairs ys:=by
        simpa only [ha,hP,List.cons_append] using hh
      have hS0:=started_walk hh'
      simpa only [started,Fusion196.InternalNeutralSharpHeadAlias.matchedG] using hS0
  refine ⟨started t,Q++comp Q++ys,appendWalk hclone hW',started_terminal hT,?_,?_⟩
  · change (Q++comp Q++ys)++(terminalExtra (started t) a.center).toList=Q++comp Q++b.pairs
    simp only [List.append_assoc,started,terminalExtra] at *
    simpa only [started,terminalExtra,List.append_assoc] using congrArg (fun z=>Q++(comp Q++z)) hY
  · simpa only [wrap,started,terminalCenter] using hC

theorem walk_bound {s t:State}{P Q:List Nat}(h:Walk s t P Q):∀x∈P,x≤18:=by
  induction h with
  |nil _=>simp
  |cons he hw ih=>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact he.1
    · exact ih x hx

theorem nonnine {P:List Nat}(h:P.sum%9≠0):∃x∈P,x≠9:=by
  apply Classical.byContradiction
  intro hn
  apply h
  have h9:∀x∈P,x=9:=by
    intro x hx
    apply Classical.byContradiction
    intro he
    exact hn ⟨x,hx,he⟩
  have hs:∀L:List Nat,(∀x∈L,x=9)→L.sum=9*L.length:=by
    intro L hh
    induction L with
    |nil=>rfl
    |cons x xs ih=>
      rw [List.sum_cons,hh x (by simp),ih (fun z hz=>hh z (by simp [hz]))]
      simp [Nat.mul_succ,Nat.add_comm]
  rw [hs P h9,Nat.mul_mod_right]

theorem nine_walk_high {s t:State}{P Q:List Nat}(h:Walk s t P Q)
    (h9:∀x∈P,x=9):s.high=t.high:=by
  induction h with
  |nil _=>rfl
  |@cons s v t x xs ys he hw ih=>
    have hx:=h9 x (by simp)
    have hv:=ih (fun z hz=>h9 z (by simp [hz]))
    have hb:=he.2.2.1
    have e:=he.2.2.2.1
    rw [hx] at e
    omega

/-- The complementary head seam itself forces a nonnine coefficient,
so the charge premise is useful for provenance but unnecessary for
the existence lift. -/
theorem seam_nonnine {g:Nat}{s:State}{P Q:List Nat}(hg:g≤1)
    (h:Walk (initial g) s P Q)(hS:seam g P s):∃x∈P,x≠9:=by
  apply Classical.byContradiction
  intro hn
  have h9:∀x∈P,x=9:=by
    intro x hx
    apply Classical.byContradiction
    intro he
    exact hn ⟨x,hx,he⟩
  have he:=nine_walk_high h h9
  rcases hS with hs|⟨hr,hs,_,_,_,_⟩
  · simp [hs,antiExact,twin,initial] at he
    omega
  · simp [hs,hr,initial,antiAlias] at he

def robustSafe (w:Word):Prop:=
    (∃x∈w.pairs,9<x)∧(∃x∈w.pairs,x≠0∧x≠11)

theorem wrapped_safe (P:List Nat)(a:Word)(h:∃x∈P,x≠9)(hb:∀x∈P,x≤18):
    robustSafe (wrap P a):=by
  obtain ⟨x,hx,hne⟩:=h
  have h18:=hb x hx
  have hC:18-x∈comp P:=List.mem_map.mpr ⟨x,hx,rfl⟩
  have hX:x∈(wrap P a).pairs:=List.mem_append_left _ (List.mem_append_left _ hx)
  have hY:18-x∈(wrap P a).pairs:=List.mem_append_left _ (List.mem_append_right _ hC)
  constructor
  · by_cases hhi:9<x
    · exact ⟨x,hX,hhi⟩
    · exact ⟨18-x,hY,by omega⟩
  · by_cases he:x=0∨x=11
    · exact ⟨18-x,hY,by omega,by omega⟩
    · exact ⟨x,hX,by omega,by omega⟩

open DecimalDigits FoldedDecimal
theorem real_robust_safe (n:Nat)(w:Word)(h:Realizes n w)(hs:robustSafe w):
    ¬Lychrel196.Palindrome (Lychrel196.step n):=by
  obtain ⟨L,d,hcan,hfold⟩:=h
  obtain ⟨⟨x,hx,hxH⟩,⟨y,hy,hy0,hy11⟩⟩:=hs
  have hP:=congrArg Word.pairs hfold
  rw [←hP] at hx hy
  change x∈List.ofFn (fun i:Fin (L/2)=>columnSum d L i.val) at hx
  change y∈List.ofFn (fun i:Fin (L/2)=>columnSum d L i.val) at hy
  obtain ⟨i,hi⟩:=List.mem_ofFn.mp hx
  obtain ⟨j,hj⟩:=List.mem_ofFn.mp hy
  have hLi:i.val<L:=by have e:=i.isLt;omega
  have hLj:j.val<L:=by have e:=j.isLt;omega
  intro hp
  rw [←hcan.2.2.2] at hp
  rcases (step_palindrome_iff d L hcan.1 hcan.2.1 hcan.2.2.1).mp hp with hlo|hex
  · have e:=hlo i.val hLi
    omega
  · have e:=hex.2 j.val hLj
    omega

theorem complete_of_clock {g:Nat}{a b:Word}(hg:g≤1)(h:ClockStep g a b):CompleteStep a b:=by
  obtain ⟨s,ys,hW,hT,hY,hC⟩:=h
  exact ⟨g,s,ys,hg,hW,hT,hY,hC⟩

/-- The inner physical history need NOT be nonpalindromic. A fixed
ordinary prefix that continuously exits at the complementary head port
(or the exact growth alias), is enough
to produce a finite decimal Lychrel via two extra copies. -/
structure InnerSeamHistory (A:Nat→Word)(P:Nat→List Nat)(g:Nat→Nat)(s:Nat→State) : Prop where
  clock:∀t,ClockStep (g t) (A t) (A (t+1))
  bound:∀t,g t≤1
  pref:∀t,∃rest,(A t).pairs=P t++rest
  walk:∀t,Walk (initial (g t)) (s t) (P t) (P (t+1))
  port:∀t,seam (g t) (P t) (s t)

theorem history_lift {A:Nat→Word}{P:Nat→List Nat}{g:Nat→Nat}{s:Nat→State}
    (h:InnerSeamHistory A P g s):Lychrel196.DecimalLychrelExistence:=by
  let W:Nat→Word:=fun t=>wrap (P t) (A t)
  have stepW:∀t,CompleteStep (W t) (W (t+1)):=by
    intro t
    obtain ⟨rest,hp⟩:=h.pref t
    exact complete_of_clock (h.bound t) (wrap_step (h.bound t) (h.walk t) (h.port t) hp (h.clock t))
  obtain ⟨n,hn,hR⟩:=complete_numeric_realization (stepW 0)
  have real:∀t,Realizes (Lychrel196.orbit n t) (W t):=by
    intro t
    induction t with
    |zero=>exact hR
    |succ t ih=>exact complete_numeric_step (stepW t) _ ih
  have nonpal:∀t,¬Lychrel196.Palindrome (Lychrel196.step (Lychrel196.orbit n t)):=by
    intro t
    exact real_robust_safe _ _ (real t) (wrapped_safe _ _ (seam_nonnine (h.bound t) (h.walk t) (h.port t)) (walk_bound (h.walk t)))
  refine ⟨Lychrel196.step n,?_⟩
  intro t
  have he: Lychrel196.orbit (Lychrel196.step n) t=
      Lychrel196.step (Lychrel196.orbit n t):=by
    induction t with
    |zero=>rfl
    |succ t ih=>simp only [Lychrel196.orbit];rw [ih]
  rw [he]
  exact nonpal t

#print axioms clone_walk
#print axioms seam_nonzero
#print axioms wrap_step
#print axioms seam_nonnine
#print axioms history_lift
end Fusion196.AntiTwinLift
