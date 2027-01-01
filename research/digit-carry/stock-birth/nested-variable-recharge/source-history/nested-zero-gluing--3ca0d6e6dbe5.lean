import BlockCutMacro
namespace Fusion196.NestedZeroGluing
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true

def hiPort (g:Nat):State:=⟨g,1,1,if g=0 then -1 else 9,true⟩
def zeroPort (g:Nat):State:=⟨g,0,0,if g=0 then -1 else 0,true⟩
def started (s:State):State:={s with started:=true}

theorem started_transition {s t:State}{q:Nat}(h:Transition s q t):
    Transition (started s) q (started t):=by
  obtain ⟨hq,_,hh,he,ht⟩:=h
  refine ⟨hq,?_,hh,he,?_⟩
  · simp [started]
  · rw [ht]
    rfl

theorem started_walk {s t:State}{xs ys:List Nat}(h:Walk s t xs ys):
    Walk (started s) (started t) xs ys:=by
  induction h with
  |nil s=>exact Walk.nil (started s)
  | @cons s t u x xs ys he hw ih =>
    exact Walk.cons (s:=started s) (t:=started t) (u:=started u) (started_transition he) ih

theorem started_terminal {s:State}{c:Option Nat}(h:Terminal s c):
    Terminal (started s) c:=by
  unfold Terminal at *
  exact ⟨Or.inl rfl,h.2⟩

def rightCarry (b:Nat):List Nat→Nat
  |[]=>b
  |x::xs=>(x+rightCarry b xs)/10

theorem rightCarry_bit (b:Nat)(xs:List Nat)(hb:b≤1)(hx:∀x∈xs,x≤18):
    rightCarry b xs≤1:=by
  induction xs with
  |nil=>exact hb
  |cons x xs ih=>
    have h0:=hx x (by simp)
    have h1:=ih (fun z hz=>hx z (by simp [hz]))
    simp only [rightCarry]
    omega

theorem local_to_zero (g l:Nat)(d:Int)(C:List Nat)
    (hl:l≤1)(hd:d.toNat≤9)(hC:∀x∈C,x≤18):
    ∃Y,Walk (⟨g,l,rightCarry 0 (C++[0]),d,true⟩:State) (zeroPort g)
      (C++[0]) Y ∧ (∀y∈Y,y≤18):=by
  induction C generalizing l d with
  |nil=>
    have hT:Transition (⟨g,l,0,d,true⟩:State) 0 (zeroPort g):=by
      unfold Transition
      refine ⟨by decide,by simp,by simp [zeroPort],by simp [zeroPort],?_⟩
      unfold nextState zeroPort
      have hq:l/10=0:=by omega
      simp [hq]
    refine ⟨[emit (⟨g,l,0,d,true⟩:State) 0 0],?_,?_⟩
    · exact Walk.cons hT (Walk.nil (zeroPort g))
    · intro y hy
      simp only [List.mem_singleton] at hy
      subst y
      unfold emit
      split <;> simp [Nat.mod_eq_of_lt (show l<10 by omega),hd] <;> omega
  |cons x xs ih=>
    have hx:=hC x (by simp)
    have hxs:∀z∈xs,z≤18:=fun z hz=>hC z (by simp [hz])
    have hb:rightCarry 0 (xs++[0])≤1:=rightCarry_bit 0 _ (by decide) (by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hxs z hz
      · simp at hz;omega)
    let b:=rightCarry 0 (xs++[0])
    let s:State:=⟨g,l,(x+b)/10,d,true⟩
    let t:=nextState s x b
    have ht:Transition s x t:=by
      exact ⟨hx,by simp [s],hb,rfl,rfl⟩
    have htl:t.low≤1:=by simp [t,nextState,s]; omega
    have htd:t.delay.toNat≤9:=by
      simp [t,nextState,s]
      split
      · simp
      · have hmod:=Int.emod_lt_of_pos (Int.ofNat x+Int.ofNat b) (by decide:0<(10:Int))
        omega
    obtain ⟨Y,hY,hYY⟩:=ih t.low t.delay htl htd hxs
    have hh:Walk t (zeroPort g) (xs++[0]) Y:=by
      simpa [t,nextState,s,b] using hY
    refine ⟨emit s x b::Y,Walk.cons ht hh,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with hz|hz
    · subst z
      unfold emit
      simp only [s]
      split <;> omega
    · exact hYY z hz

theorem wall_walk (g:Nat)(C:List Nat)(hC:∀x∈C,x≤18):
    ∃Y,Walk (hiPort g) (zeroPort g) ([18]++C++[0]) Y ∧ ∀y∈Y,y≤18:=by
  have H:∀x∈18::C,x≤18:=by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · decide
    · exact hC x hx
  have hb:=rightCarry_bit 0 (C++[0]) (by decide) (by
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hC x hx
    · simp at hx;omega)
  obtain ⟨Y,hY,hYY⟩:=local_to_zero g 1 (if g=0 then -1 else 9) (18::C)
    (by decide) (by split <;> decide) H
  refine ⟨Y,?_,hYY⟩
  have he:(18+rightCarry 0 (C++[0]))/10=1:=by omega
  simpa [hiPort,rightCarry,he] using hY

theorem hi_loop (g:Nat)(hg:g≤1):Walk (hiPort g) (hiPort g) [18] [18]:=by
  have hg':g=0∨g=1:=by omega
  rcases hg' with rfl|rfl
  · exact Walk.cons (by decide) (Walk.nil _)
  · exact Walk.cons (by decide) (Walk.nil _)

theorem zero_loop (g:Nat)(hg:g≤1):Walk (zeroPort g) (zeroPort g) [0] [0]:=by
  have hg':g=0∨g=1:=by omega
  rcases hg' with rfl|rfl
  · exact Walk.cons (by decide) (Walk.nil _)
  · exact Walk.cons (by decide) (Walk.nil _)

theorem zero_bridge (g:Nat)(hg:g≤1):Walk (zeroPort g) (started (initial g)) [0] [0]:=by
  have hg':g=0∨g=1:=by omega
  rcases hg' with rfl|rfl
  · exact Walk.cons (by decide) (Walk.nil _)
  · exact Walk.cons (by decide) (Walk.nil _)

theorem copies_one (x n:Nat):copies [x] n=List.replicate n x:=by
  induction n with
  |zero=>rfl
  |succ n ih=>simp [copies,ih,List.replicate_succ]

theorem hi_repeat (g n:Nat)(hg:g≤1):Walk (hiPort g) (hiPort g) (List.replicate n 18) (List.replicate n 18):=by
  simpa only [copies_one] using repeatWalk (hi_loop g hg) n

theorem zero_repeat (g n:Nat)(hg:g≤1):Walk (zeroPort g) (zeroPort g) (List.replicate n 0) (List.replicate n 0):=by
  simpa only [copies_one] using repeatWalk (zero_loop g hg) n

def ClockStep (g:Nat)(a b:Word):Prop:=
  ∃ s ys, Walk (initial g) s a.pairs ys ∧ Terminal s a.center ∧
    ys++(terminalExtra s a.center).toList=b.pairs ∧ terminalCenter s a.center=b.center

def joinWord (H C:List Nat)(r n:Nat)(a:Word):Word:=
  ⟨H++List.replicate r 18++C++List.replicate n 0++a.pairs,a.center⟩

theorem nested_step (g r n:Nat)(hg:g≤1)(H H' C:List Nat)(hC:∀x∈C,x≤18)
    (hH:Walk (initial g) (hiPort g) H H') {a b:Word}(h:ClockStep g a b):
    ∃C', (∀x∈C',x≤18) ∧
    ClockStep g (joinWord H C (r+1) (n+2) a) (joinWord H' C' r (n+1) b):=by
  obtain ⟨C',hW,hBound⟩:=wall_walk g C hC
  obtain ⟨s,ys,hI,hT,hOut,hCenter⟩:=h
  have hAll:=appendWalk (appendWalk (appendWalk (appendWalk
    (appendWalk hH (hi_repeat g r hg)) hW) (zero_repeat g n hg)) (zero_bridge g hg)) (started_walk hI)
  have hR:List.replicate (r+1) 18=List.replicate r 18++[18]:=by
    change List.replicate (r+1) 18=List.replicate r 18++List.replicate 1 18
    rw [List.replicate_append_replicate]
  have hN:List.replicate (n+2) 0=[0]++List.replicate n 0++[0]:=by
    change List.replicate (n+2) 0=List.replicate 1 0++List.replicate n 0++List.replicate 1 0
    rw [List.replicate_append_replicate,List.replicate_append_replicate]
    congr 1
    omega
  have hN1:List.replicate (n+1) 0=List.replicate n 0++[0]:=by
    change List.replicate (n+1) 0=List.replicate n 0++List.replicate 1 0
    rw [List.replicate_append_replicate]
  refine ⟨C',hBound,started s,H'++List.replicate r 18++C'++List.replicate n 0++[0]++ys,?_,started_terminal hT,?_,hCenter⟩
  · simpa only [joinWord,hR,hN,List.append_assoc] using hAll
  · change (H'++List.replicate r 18++C'++List.replicate n 0++[0]++ys)++
        (terminalExtra s a.center).toList = H'++List.replicate r 18++C'++List.replicate (n+1) 0++b.pairs
    rw [hN1]
    simp only [List.append_assoc,hOut]

#print axioms nested_step

def SafeWord (w:Word):Prop:=∃x∈w.pairs,9<x∧x≠11

inductive HeadPath:List Nat→List Nat→List Nat→Prop
  |nil (H:List Nat):HeadPath [] H H
  |cons {g:Nat}{gs H J K:List Nat}(hg:g≤1)
    (h:Walk (initial g) (hiPort g) H J)(tail:HeadPath gs J K):
    HeadPath (g::gs) H K

inductive SafeClockPath:List Nat→Word→Word→Prop
  |nil (a:Word)(h:SafeWord a):SafeClockPath [] a a
  |cons {g:Nat}{gs:List Nat}{a b c:Word}(hg:g≤1)
    (safe:SafeWord a)(h:ClockStep g a b)(tail:SafeClockPath gs b c):
    SafeClockPath (g::gs) a c

theorem join_safe (H C:List Nat)(r n:Nat){a:Word}(h:SafeWord a):
    SafeWord (joinWord H C r n a):=by
  obtain ⟨x,hx,hh,hn⟩:=h
  exact ⟨x,List.mem_append_right _ hx,hh,hn⟩

theorem nested_path {gs:List Nat}{H K:List Nat}(hH:HeadPath gs H K)
    {a b:Word}(h:SafeClockPath gs a b)(C:List Nat)(hC:∀x∈C,x≤18)(r n:Nat):
    ∃D,(∀x∈D,x≤18) ∧
      SafeClockPath gs
      (joinWord H C (r+gs.length) (n+gs.length+1) a)
      (joinWord K D r (n+1) b):=by
  induction hH generalizing a b C with
  |nil H=>
    cases h with
    |nil a hs=>
      refine ⟨C,hC,?_⟩
      simp only [List.length_nil,Nat.add_zero]
      exact SafeClockPath.nil _ (join_safe H C r (n+1) hs)
  |@cons g gs H J K hg hw hTail ih=>
    cases h with
    |@cons _ _ a x b _ hs hstep hrest=>
      obtain ⟨C',hC',hstep'⟩:=nested_step g (r+gs.length) (n+gs.length) hg H J C hC hw hstep
      obtain ⟨D,hD,ht⟩:=ih hrest C' hC'
      refine ⟨D,hD,?_⟩
      simp only [List.length_cons]
      have e:n+(gs.length+1)+1=n+gs.length+2:=by omega
      rw [e]
      exact SafeClockPath.cons hg (join_safe H C _ _ hs) hstep' ht

theorem clock_of_valid (p q:Fusion196.MultiwallRecharge.Phase)(cs:List Nat)(n:Nat→Nat)
    (h:Fusion196.MultiwallCutMacro.Valid p q cs):
    ClockStep p.g (Fusion196.MultiwallCutMacro.word p n cs)
      (Fusion196.MultiwallCutMacro.word q n cs):=by
  obtain ⟨_,hK,hT,hC⟩:=h
  obtain ⟨hW,hOut⟩:=Fusion196.MultiwallCutMacro.cut_walk p q 0 (initial p.g) n cs hK
  exact ⟨Fusion196.MultiwallCutMacro.endState p,_,hW,hT,hOut,hC⟩

theorem block_clock_of_valid (p q:Fusion196.MultiwallRecharge.Phase)(cs:List (Nat×Nat))(n:Nat→Nat)
    (h:Fusion196.BlockCutMacro.Valid p q cs):
    ClockStep p.g (Fusion196.BlockCutMacro.word p n cs)
      (Fusion196.BlockCutMacro.word q n cs):=by
  obtain ⟨_,hK,hT,hC⟩:=h
  obtain ⟨hW,hOut⟩:=Fusion196.BlockCutMacro.cut_walk p q 0 (initial p.g) n cs hK
  exact ⟨Fusion196.MultiwallCutMacro.endState p,_,hW,hT,hOut,hC⟩

theorem safe_append {gs hs:List Nat}{a b c:Word}
    (h:SafeClockPath gs a b)(k:SafeClockPath hs b c):
    SafeClockPath (gs++hs) a c:=by
  induction h with
  |nil _ _=>exact k
  |cons hg hs hstep hrest ih=>exact SafeClockPath.cons hg hs hstep (ih k)

theorem head_append {gs hs:List Nat}{A B C:List Nat}
    (h:HeadPath gs A B)(k:HeadPath hs B C):
    HeadPath (gs++hs) A C:=by
  induction h with
  |nil _=>exact k
  |cons hg hw hrest ih=>exact HeadPath.cons hg hw (ih k)

def calendar (g:Nat→Nat)(t:Nat):Nat→List Nat
  |0=>[]
  |k+1=>g t::calendar g (t+1) k

theorem calendar_add (g:Nat→Nat)(t n m:Nat):
    calendar g t (n+m)=calendar g t n++calendar g (t+n) m:=by
  induction n generalizing t with
  |zero=>simp [calendar]
  |succ n ih=>
    rw [Nat.succ_add,calendar,calendar,ih]
    simp only [List.cons_append,List.cons.injEq,true_and]
    congr 2
    omega

theorem safe_of_rows (g:Nat→Nat)(W:Nat→Word)(s n:Nat)
    (hStep:∀i,s≤i→i<s+n→ClockStep (g i) (W i) (W (i+1)))
    (hSafe:∀i,s≤i→i≤s+n→SafeWord (W i))
    (hg:∀i,s≤i→i<s+n→g i≤1):
    SafeClockPath (calendar g s n) (W s) (W (s+n)):=by
  induction n generalizing s with
  |zero=>
    simp only [calendar,Nat.add_zero]
    exact SafeClockPath.nil _ (hSafe s (by omega) (by omega))
  |succ n ih=>
    have ht:=ih (s+1)
      (fun i h1 h2=>hStep i (by omega) (by omega))
      (fun i h1 h2=>hSafe i (by omega) (by omega))
      (fun i h1 h2=>hg i (by omega) (by omega))
    rw [show s+1+n=s+(n+1) by omega] at ht
    exact SafeClockPath.cons (hg s (by omega) (by omega))
      (hSafe s (by omega) (by omega)) (hStep s (by omega) (by omega)) ht

theorem head_of_rows (g:Nat→Nat)(H:Nat→List Nat)(s n:Nat)
    (hStep:∀i,s≤i→i<s+n→Walk (initial (g i)) (hiPort (g i)) (H i) (H (i+1)))
    (hg:∀i,s≤i→i<s+n→g i≤1):
    HeadPath (calendar g s n) (H s) (H (s+n)):=by
  induction n generalizing s with
  |zero=>simp only [calendar,Nat.add_zero];exact HeadPath.nil _
  |succ n ih=>
    have ht:=ih (s+1) (fun i h1 h2=>hStep i (by omega) (by omega))
      (fun i h1 h2=>hg i (by omega) (by omega))
    rw [show s+1+n=s+(n+1) by omega] at ht
    exact HeadPath.cons (hg s (by omega) (by omega))
      (hStep s (by omega) (by omega)) ht

#print axioms nested_path
#print axioms safe_of_rows
#print axioms head_of_rows

end Fusion196.NestedZeroGluing
