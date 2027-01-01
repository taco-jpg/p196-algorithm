import NeutralSwitchOriginal31
namespace Fusion196.P3SplitRootless
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def back (s:State) : List Nat → List (List Nat)
  | [] => [[]]
  | y::ys => (List.range 19).flatMap (fun q =>
    [0,1].flatMap (fun b =>
      let t := nextState s q b
      if Transition s q t ∧ emit s q b = y then
        (back t ys).map (fun xs => q::xs)
      else []))

def pre (ys:List Nat):List (List Nat):=
  back (initial 0) ys ++ back (initial 1) ys

theorem back_complete {s t:State}{xs ys:List Nat}(h:Walk s t xs ys):
    xs∈back s ys:=by
  induction h with
  |nil=>simp [back]
  |@cons s t u x xs ys he hw ih=>
    have hx:x∈List.range 19:=by have hh:=he.1; simp;omega
    have hb:t.high∈[0,1]:=by have hh:=he.2.2.1;simp;omega
    have ht:t=nextState s x t.high:=he.2.2.2.2
    rw [back]
    apply List.mem_flatMap.mpr
    refine ⟨x,hx,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨t.high,hb,?_⟩
    dsimp only
    rw [←ht,if_pos ⟨he,rfl⟩]
    exact List.mem_map.mpr ⟨xs,ih,rfl⟩

theorem pre_complete {g:Nat}{t:State}{xs ys:List Nat}(hg:g≤1)
    (h:Walk (initial g) t xs ys):xs∈pre ys:=by
  have hh:=back_complete h
  have hG:g=0∨g=1:=by omega
  rcases hG with rfl|rfl
  · exact List.mem_append_left _ hh
  · exact List.mem_append_right _ hh

def p0:List Nat:=[15,11,10,8,9,10]
def p1:List Nat:=[7,15,14,13,14,4]
def p2:List Nat:=[3,17,16,16,6,12]
def p3:List Nat:=[1,18,17,17,12,15]

theorem gate0:(pre p0).all (·==p1)=true:=by decide +kernel
theorem gate1:(pre p1).all (·==p2)=true:=by decide +kernel
theorem gate2:(pre p2).all (·==p3)=true:=by decide +kernel
theorem gate3:pre p3=[]:=by decide +kernel

theorem take_walk {s t:State} {xs ys:List Nat} (h:Walk s t xs ys) (n:Nat):
    ∃u,Walk s u (xs.take n) (ys.take n):=by
  induction h generalizing n with
  |nil s=>exact ⟨s,by simp;exact Walk.nil s⟩
  |@cons s t u x xs ys hT hW ih=>
    cases n with
    |zero=>exact ⟨s,by simp;exact Walk.nil s⟩
    |succ n=>
      obtain ⟨v,hv⟩:=ih n
      exact ⟨v,by simpa using Walk.cons hT hv⟩

theorem walk_len {s t:State} {xs ys:List Nat} (h:Walk s t xs ys):xs.length=ys.length:=by
  induction h with
  |nil=>rfl
  |cons _ _ ih=>simp [ih]

theorem step_len {a b:Word}(h:CompleteStep a b):b.pairs.length≤a.pairs.length+1:=by
  obtain ⟨g,s,ys,hg,hw,ht,he,hc⟩:=h
  have hl:=walk_len hw
  rw [←he,List.length_append,hl]
  cases terminalExtra s a.center <;> simp

theorem step_prefix {a b:Word}(h:CompleteStep a b)(hn:6≤a.pairs.length):
    a.pairs.take 6∈pre (b.pairs.take 6):=by
  obtain ⟨g,s,ys,hg,hw,ht,he,hc⟩:=h
  have hl:=walk_len hw
  have hh:6≤ys.length:=by omega
  obtain ⟨t,hw'⟩:=take_walk hw 6
  have hE:(b.pairs.take 6)=ys.take 6:=by
    rw [←he,List.take_append_of_le_length hh]
  rw [hE]
  exact pre_complete hg hw'

theorem no_four_steps {a b c d e:Word}
    (h0:CompleteStep a b)(h1:CompleteStep b c)(h2:CompleteStep c d)
    (h3:CompleteStep d e)(hw:10≤e.pairs.length)(hp:e.pairs.take 6=p0):False:=by
  have l0:=step_len h0
  have l1:=step_len h1
  have l2:=step_len h2
  have l3:=step_len h3
  have z3:=step_prefix h3 (by omega)
  rw [hp] at z3
  have hD:d.pairs.take 6=p1:=by
    exact beq_iff_eq.mp (List.all_eq_true.mp gate0 _ z3)
  have z2:=step_prefix h2 (by omega)
  rw [hD] at z2
  have hC:c.pairs.take 6=p2:=beq_iff_eq.mp (List.all_eq_true.mp gate1 _ z2)
  have z1:=step_prefix h1 (by omega)
  rw [hC] at z1
  have hB:b.pairs.take 6=p3:=beq_iff_eq.mp (List.all_eq_true.mp gate2 _ z1)
  have z0:=step_prefix h0 (by omega)
  rw [hB,gate3] at z0
  exact List.not_mem_nil z0

#print axioms gate0
#print axioms gate1
#print axioms gate2
#print axioms gate3
#print axioms no_four_steps
end Fusion196.P3SplitRootless
