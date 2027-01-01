import NestedZeroGluing
namespace Fusion196.CausalPrefix
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily Fusion196.NestedZeroGluing
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem walk_length {s t:State}{xs ys:List Nat}(h:Walk s t xs ys):ys.length=xs.length:=by
  induction h with
  |nil _=>rfl
  |cons _ _ ih=>simp [ih]

theorem split_walk {xs us ys:List Nat}{s t:State}(h:Walk s t (xs++us) ys):
    ∃r ps qs,Walk s r xs ps ∧ Walk r t us qs ∧ ys=ps++qs:=by
  induction xs generalizing s ys with
  |nil=>exact ⟨s,[],ys,Walk.nil s,h,rfl⟩
  |cons x xs ih=>
    cases h with
    |@cons s v t x rest out he hw=>
      obtain ⟨r,ps,qs,hP,hQ,hY⟩:=ih hw
      exact ⟨r,emit s x v.high::ps,qs,Walk.cons he hP,hQ,by simp [hY]⟩

theorem walk_high {xs ys zs:List Nat}{s t s' t':State}
    (h:Walk s t xs ys)(k:Walk s' t' xs zs)(ht:t.high=t'.high):s.high=s'.high:=by
  induction h generalizing s' t' zs with
  |nil _=>cases k;exact ht
  |@cons s v t x xs ys he hw ih=>
    cases k with
    |@cons s' v' t' x xs zs ke kw=>
      have hh:=ih kw ht
      rw [←he.2.2.2.1,←ke.2.2.2.1,hh]

theorem walk_unique_prefix {xs ys zs:List Nat}{s t t':State}
    (h:Walk s t xs ys)(k:Walk s t' xs zs)(ht:t.high=t'.high):
    ys=zs ∧ t=t':=by
  induction h generalizing t' zs with
  |nil _=>cases k;exact ⟨rfl,rfl⟩
  |@cons s v t x xs ys he hw ih=>
    cases k with
    |@cons _ v' t' x xs zs ke kw=>
      have hh:=walk_high hw kw ht
      have hv:v=v':=by rw [he.2.2.2.2,ke.2.2.2.2,hh]
      subst v'
      obtain ⟨hy,hT⟩:=ih kw ht
      exact ⟨by rw [hy],hT⟩

theorem strict_high_unique {s t s' t':State}{x:Nat}
    (he:Transition s x t)(ke:Transition s' x t')(hx:x≠9):
    s.high=s'.high:=by
  have h1:=he.1
  have h2:=he.2.2.1
  have h3:=ke.2.2.1
  have h4:=he.2.2.2.1
  have h5:=ke.2.2.2.1
  omega

theorem walk_overflow {xs ys:List Nat}{s t:State}(h:Walk s t xs ys):t.overflow=s.overflow:=by
  induction h with
  |nil _=>rfl
  |cons he _ ih=>rw [ih,he.2.2.2.2];rfl

theorem take_append_of_length (a b:List Nat)(n:Nat)(h:a.length=n):
    (a++b).take n=a:=by rw [←h];simp

/-- A common strict anchor fixes the high carry through the entire earlier
prefix. At growth its own output is also fixed because the emitted high
digit is the preceding delayed digit. No assumption on either true center
or the suffix is made. -/
theorem anchor_walk {g g':Nat}{xs ra rb ys zs:List Nat}{ta tb:State}{x:Nat}
    (h:Walk (initial g) ta (xs++x::ra) ys)
    (k:Walk (initial g') tb (xs++x::rb) zs)(hx:x≠9):
    g=g'∧ys.take xs.length=zs.take xs.length∧
      (g=1→ys.take (xs.length+1)=zs.take (xs.length+1)):=by
  obtain ⟨sa,pa,qa,hP,hQ,hY⟩:=split_walk h
  obtain ⟨sb,pb,qb,kP,kQ,kY⟩:=split_walk k
  cases hQ with
  |@cons _ va _ _ _ ya he ha=>
    cases kQ with
    |@cons _ vb _ _ _ yb ke hb=>
      have hs:=strict_high_unique he ke hx
      have hg:g=g':=by
        have hh:=walk_high hP kP hs
        simpa [initial] using hh
      subst g'
      obtain ⟨hp,hstate⟩:=walk_unique_prefix hP kP hs
      have len:=walk_length hP
      subst pb
      subst sb
      refine ⟨rfl,?_,?_⟩
      · rw [hY,kY,take_append_of_length _ _ _ len,take_append_of_length _ _ _ len]
      · intro hG
        have hE:emit sa x va.high=emit sa x vb.high:=by
          have hov:sa.overflow=g:=by
            have hh:=walk_overflow hP
            simpa [initial] using hh
          simp [emit,hov,hG]
        rw [hY,kY]
        change (pa++([emit sa x va.high]++ya)).take (xs.length+1)=
          (pa++([emit sa x vb.high]++yb)).take (xs.length+1)
        rw [←List.append_assoc,←List.append_assoc]
        rw [take_append_of_length _ _ _ (by simp [len]),take_append_of_length _ _ _ (by simp [len]),hE]
theorem anchor_clock {g g':Nat}{a a' b b':Word}{xs ra rb:List Nat}{x:Nat}
    (h:ClockStep g a b)(k:ClockStep g' a' b')
    (ha:a.pairs=xs++x::ra)(hb:a'.pairs=xs++x::rb)(hx:x≠9):
    g=g'∧b.pairs.take xs.length=b'.pairs.take xs.length∧
      (g=1→b.pairs.take (xs.length+1)=b'.pairs.take (xs.length+1)):=by
  obtain ⟨sa,ys,hW,_,hY,_⟩:=h
  obtain ⟨sb,zs,kW,_,kY,_⟩:=k
  rw [ha] at hW
  rw [hb] at kW
  obtain ⟨hg,hF,hG⟩:=anchor_walk hW kW hx
  have la:=walk_length hW
  have lb:=walk_length kW
  simp only [List.length_append,List.length_cons] at la lb
  rw [←hY,←kY]
  refine ⟨hg,?_,?_⟩
  · rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]
    exact hF
  · intro hg1
    rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]
    exact hG hg1

def agree (n:Nat)(a b:Word):Prop:=a.pairs.take n=b.pairs.take n

theorem agree_down {a b:Word}{m n:Nat}(h:agree n a b)(hm:m≤n):agree m a b:=by
  unfold agree at *
  have h':=congrArg (List.take m) h
  simpa only [List.take_take,Nat.min_eq_left hm] using h'

theorem anchor_step {g g' m:Nat}{a a' b b':Word}{xs ra:List Nat}{x:Nat}
    (h:ClockStep g a b)(k:ClockStep g' a' b')
    (ha:a.pairs=xs++x::ra)(hx:x≠9)(hg:g≤1)
    (hSame:agree (xs.length+1) a a')(hm:m≤xs.length+g):
    g=g'∧agree m b b':=by
  have htake:a.pairs.take (xs.length+1)=xs++[x]:=by
    rw [ha]
    change (xs++([x]++ra)).take (xs.length+1)=xs++[x]
    rw [←List.append_assoc]
    rw [take_append_of_length _ _ _ (by simp)]
  have htake':a'.pairs.take (xs.length+1)=xs++[x]:=hSame.symm.trans htake
  have hb:a'.pairs=xs++x::a'.pairs.drop (xs.length+1):=by
    have z:=List.take_append_drop (xs.length+1) a'.pairs
    rw [htake'] at z
    simpa only [List.append_assoc,List.singleton_append] using z.symm
  obtain ⟨he,hF,hG⟩:=anchor_clock h k ha hb hx
  refine ⟨he,?_⟩
  by_cases h0:g=0
  · apply agree_down (n:=xs.length) hF;omega
  · have h1:g=1:=by omega
    apply agree_down (n:=xs.length+1) (hG h1)
    omega

/-- A finite backward cone certificate freezes a genuine physical prefix
and actual F/G calendar through arbitrary right suffix perturbations.
Its width can vary at each age; no finite-state or bounded cap premise. -/
theorem causal_cone (A B:Nat→Word)(g h n:Nat→Nat)(H:Nat)
    (hA:∀t,t<H→ClockStep (g t) (A t) (A (t+1)))
    (hB:∀t,t<H→ClockStep (h t) (B t) (B (t+1)))
    (hg:∀t,t<H→g t≤1)
    (ha:∀t,t<H→∃xs x ra,(A t).pairs=xs++x::ra∧x≠9∧
      n t=xs.length+1∧n (t+1)≤xs.length+g t)
    (h0:agree (n 0) (A 0) (B 0)):
    (∀t,t≤H→agree (n t) (A t) (B t))∧(∀t,t<H→g t=h t):=by
  have hAg:∀t,t≤H→agree (n t) (A t) (B t):=by
    intro t
    induction t with
    |zero=>intro _;exact h0
    |succ t ih=>
      intro ht
      obtain ⟨xs,x,ra,hW,hX,hn,hm⟩:=ha t (by omega)
      have hs:=ih (by omega)
      rw [hn] at hs
      exact (anchor_step (hA t (by omega)) (hB t (by omega)) hW hX (hg t (by omega)) hs hm).2
  refine ⟨hAg,?_⟩
  intro t ht
  obtain ⟨xs,x,ra,hW,hX,hn,hm⟩:=ha t ht
  have hs:=hAg t (by omega)
  rw [hn] at hs
  exact (anchor_step (hA t ht) (hB t ht) hW hX (hg t ht) hs hm).1
#print axioms anchor_clock
#print axioms anchor_step
#print axioms causal_cone
end Fusion196.CausalPrefix
