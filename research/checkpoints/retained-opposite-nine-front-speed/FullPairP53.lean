import P196.MovingWall.P12WireNoGo
namespace Fusion196.FullPairP53
open Agent120.Neutral MovingWall.NineWire MovingWall.P12WireNoGo LatticeBand
set_option autoImplicit false
set_option warningAsError true

theorem nine_carries (P : List Nat) (hrev : P.reverse=P)
    (hbound : ∀v∈P,v≤18) (a : Nat) :
    ∀n,a+n≤P.length→(∀i,a≤i→i<a+n→P[i]?=some 9)→
      carryAt P (a+n)=carryAt P a ∧ beAt P (a+n)=beAt P a := by
  intro n
  induction n with
  | zero => intro _ _; simp
  | succ n ih =>
    intro hfit hn
    have h0:=ih (by omega) (fun i hi hj=>hn i hi (by omega))
    have hi:a+n<P.length:=by omega
    have hq:=hn (a+n) (by omega) (by omega)
    rw[List.getElem?_eq_getElem hi] at hq
    have hq' : P[a+n]'hi=9 := Option.some.inj hq
    have hl:=carryAt_succ P (a+n) hi
    have hh:=beAt_step P hrev (a+n) hi
    rw[hq'] at hl hh
    have h1:=carryAt_le_one P hbound (a+n) (by omega)
    have h2:=beAt_le_one P hbound (a+n+1) (by omega)
    change carryAt P (a+n+1)=carryAt P a ∧ beAt P (a+n+1)=beAt P a
    constructor <;> omega

theorem least_off (P : List Nat) (a m : Nat)
    (h:∃w,a≤w ∧ w≤m ∧ P[w]?≠some 9):
    ∃x,a≤x ∧ x≤m ∧ P[x]?≠some 9 ∧
      ∀i,a≤i→i<x→P[i]?=some 9 := by
  have hmin:∀w,a≤w→w≤m→P[w]?≠some 9→
      ∃x,a≤x ∧ x≤m ∧ P[x]?≠some 9 ∧
        ∀i,a≤i→i<x→P[i]?=some 9 := by
    intro w
    induction w using Nat.strongRecOn with
    | ind w ih =>
      intro ha hw he
      by_cases H:∃i,a≤i ∧ i<w ∧ P[i]?≠some 9
      · obtain ⟨i,hi,hlt,hne⟩:=H
        exact ih i hlt hi (by omega) hne
      · refine ⟨w,ha,hw,he,?_⟩
        intro i hi hj
        apply Classical.byContradiction
        intro hne
        exact H ⟨i,hi,hj,hne⟩
  obtain ⟨w,ha,hw,he⟩:=h
  exact hmin w ha hw he

theorem half_off (D : List Nat) (hd : ∀d∈D,d<10)
    (a e : Nat) (ha:a≤D.length/2) (hL:12≤D.length) (he:e≤1)
    (hl:carryAt (pairs D) a=e) (hh:beAt (pairs D) a=1-e):
    ∃x,a≤x ∧ x≤D.length/2 ∧ (pairs D)[x]?≠some 9 ∧
      ∀i,a≤i→i<x→(pairs D)[i]?=some 9 := by
  apply least_off (pairs D) a (D.length/2)
  let P:=pairs D
  let m:=D.length/2
  have hlen:P.length=D.length:=length_pairs D
  have hp:=pairs_bound D hd
  have hrev:P.reverse=P:=pairs_reverse D
  by_cases hp0:D.length%2=0
  · apply Classical.byContradiction
    intro H
    have hn:∀i,a≤i→i<m→P[i]?=some 9:=by
      intro i hi hj
      apply Classical.byContradiction
      intro hNo
      exact H ⟨i,hi,by dsimp[m] at hj;omega,hNo⟩
    have hc:=nine_carries P hrev hp a (m-a) (by dsimp[m];omega)
      (fun i hi hj=>hn i hi (by dsimp[m] at hj ⊢;omega))
    have hm:a+(m-a)=m:=by dsimp[m];omega
    rw[hm] at hc
    have heq:beAt P m=carryAt P m:=by
      unfold beAt
      have h:P.length-m=m:=by dsimp[m];omega
      rw[h]
    change carryAt P a=e at hl
    change beAt P a=1-e at hh
    omega
  · have hm:m<D.length:=by dsimp[m];omega
    have hmi:D.length-1-m=m:=by dsimp[m];omega
    have hR:D.reverse[m]?=D[m]? := by
      rw[List.getElem?_reverse hm,hmi]
    have hP:P[m]?=some (D[m] + D[m]):=by
      unfold P pairs
      simp [List.getElem?_zipWith',hR,List.getElem?_eq_getElem hm]
    refine ⟨m,ha,Nat.le_refl _,?_⟩
    change P[m]?≠some 9
    rw[hP]
    intro h
    have :=Option.some.inj h
    omega

theorem nine_output (P : List Nat) (hrev:P.reverse=P)
    (hbound : ∀v∈P,v≤18) (i e : Nat) (hi:i<P.length) (he:e≤1)
    (hn:P[i]?=some 9) (hl:carryAt P i=e) (hh:beAt P i=1-e)
    (hprev:(norm 10 P 0).2=1→0<i ∧ P[i-1]?=some 9):
    let Q := (norm 10 P 0).1
    let g := (norm 10 P 0).2
    let D' := if g=0 then Q else Q++[1]
    (pairs D')[i]?=some 9 := by
  intro Q g D'
  have hslice:slice P i 1=[9]:=by
    rw[slice_succ P i 0 (by omega),slice_zero]
    rw[List.getElem?_eq_getElem hi] at hn
    rw[Option.some.inj hn]
  have hbe:beAt P (i+1)=1-e:=by
    have h0:=beAt_step P hrev i hi
    have hq:P[i]'hi=9:=by
      rw[List.getElem?_eq_getElem hi] at hn
      exact Option.some.inj hn
    rw[hq,hh] at h0
    have h1:=beAt_le_one P hbound (i+1) (by omega)
    omega
  have hs:=slice_pairs_next P hrev hbound i 1 e he (by omega) (by omega) hl hh hprev
  change slice (pairs D') i 1 =
    wireNextRow g e (loDigits (slice P i 1) e) (hiDigits (slice P i 1) (beAt P (i+1))).1 at hs
  rw[hslice,hbe] at hs
  have hec:e=0∨e=1:=by omega
  have hg:g≤1:=norm_carry_le_one 10 (by omega) P 0 hbound (by omega)
  have hgc:g=0∨g=1:=by omega
  have h1:slice (pairs D') i 1=[9]:=by
    rw[hs]
    rcases hec with e0|e1
    · rcases hgc with g0|g1
      · simp [e0,g0,wireNextRow,loDigits,hiDigits]
      · simp [e0,g1,wireNextRow,loDigits,hiDigits]
    · rcases hgc with g0|g1
      · simp [e1,g0,wireNextRow,loDigits,hiDigits]
      · simp [e1,g1,wireNextRow,loDigits,hiDigits]
  have helem := congrArg (fun W : List Nat => W[0]?) h1
  change (slice (pairs D') i 1)[0]? = ([9] : List Nat)[0]? at helem
  rw[getElem?_slice _ _ _ _ (by omega)] at helem
  simpa using helem

structure PersistentOpp (n tau0 a : Nat) : Prop where
  pos : 0<n
  wide : ∀t,12≤(digits 10 (orbit 10 n t)).length
  cut : ∀t,a≤(digits 10 (orbit 10 n t)).length/2
  overflow_eq : ∀t,carryAt (pairs (digits 10 (orbit 10 n t)))
    (pairs (digits 10 (orbit 10 n t))).length=wireG[(tau0+t)%wireG.length]?.getD 0
  wire_low : ∀t,carryAt (pairs (digits 10 (orbit 10 n t))) a=
    wireE[(tau0+t)%wireG.length]?.getD 0
  wire_high : ∀t,beAt (pairs (digits 10 (orbit 10 n t))) a=
    1-wireE[(tau0+t)%wireG.length]?.getD 0
  first_nine : ∀t,(pairs (digits 10 (orbit 10 n t)))[a]?=some 9
  prev_nine : ∀t,wireG[(tau0+t)%wireG.length]?.getD 0=1→
    0<a ∧ (pairs (digits 10 (orbit 10 n t)))[a-1]?=some 9

theorem no_persistent_opp {n tau0 a : Nat} (h : PersistentOpp n tau0 a) : False := by
  let D : Nat→List Nat := fun t=>digits 10 (orbit 10 n t)
  let P : Nat→List Nat := fun t=>pairs (D t)
  let E : Nat→Nat := fun t=>wireE[(tau0+t)%wireG.length]?.getD 0
  let G : Nat→Nat := fun t=>wireG[(tau0+t)%wireG.length]?.getD 0
  have hD (t:Nat) : ∀d∈D t,d<10 := (digits_canonical 10 (by omega) (orbit 10 n t)).1
  have hE (t:Nat) : E t≤1 := by
    have ht0:=Nat.mod_lt (tau0+t) (by decide : 0<wireG.length)
    have ht:(tau0+t)%wireG.length<12:=by simpa [wireG] using ht0
    generalize he:(tau0+t)%wireG.length=k at ht
    have hk:k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6∨k=7∨k=8∨k=9∨k=10∨k=11:=by omega
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [E,he,wireE]
  have hfirst (t:Nat) : ∃x,a≤x ∧ x≤(D t).length/2 ∧ (P t)[x]?≠some 9 ∧
      ∀i,a≤i→i<x→(P t)[i]?=some 9 :=
    half_off (D t) (hD t) a (E t) (h.cut t) (h.wide t) (hE t)
      (h.wire_low t) (h.wire_high t)
  let x : Nat→Nat := fun t=>Classical.choose (hfirst t)
  have hx (t:Nat) : a≤x t ∧ x t≤(D t).length/2 ∧ (P t)[x t]?≠some 9 ∧
      ∀i,a≤i→i<x t→(P t)[i]?=some 9 := Classical.choose_spec (hfirst t)
  have hxgt (t:Nat) : a<x t := by
    have h1:=(hx t).1
    by_cases H:x t=a
    · have he:=(hx t).2.2.1
      rw[H] at he
      exact False.elim (he (h.first_nine t))
    · omega
  have hlen (t:Nat) : (P t).length=(D t).length:=length_pairs _
  have hcar (t i:Nat) (ha:a≤i) (hi:i≤x t):
      carryAt (P t) i=E t ∧ beAt (P t) i=1-E t := by
    have hf:a+(i-a)≤(P t).length:=by rw[hlen];have :=(hx t).2.1;omega
    have hc:=nine_carries (P t) (pairs_reverse _) (pairs_bound _ (hD t)) a (i-a) hf
      (fun j hj hk=>(hx t).2.2.2 j hj (by omega))
    have e:a+(i-a)=i:=by omega
    rw[e] at hc
    exact ⟨hc.1.trans (h.wire_low t),hc.2.trans (h.wire_high t)⟩
  have hout (t i:Nat) (ha:a≤i) (hi:i<x t) : (P (t+1))[i]?=some 9 := by
    have hl:=hcar t i ha (by omega)
    have hn:=(hx t).2.2.2 i ha hi
    have hfit:i<(P t).length:=by rw[hlen];have :=(hx t).2.1;omega
    have hg:(norm 10 (P t) 0).2=G t:=by
      have hh:=h.overflow_eq t
      unfold carryAt at hh
      simpa [P,D,G,List.take_length] using hh
    have hprev:(norm 10 (P t) 0).2=1→0<i ∧ (P t)[i-1]?=some 9:=by
      intro H
      rw[hg] at H
      by_cases e:i=a
      · subst i;exact h.prev_nine t H
      · exact ⟨by omega,(hx t).2.2.2 (i-1) (by omega) (by omega)⟩
    have o:=nine_output (P t) (pairs_reverse _) (pairs_bound _ (hD t)) i (E t)
      hfit (hE t) hn hl.1 hl.2 hprev
    have hD1 : D (t+1) =
        if (norm 10 (P t) 0).2 = 0 then (norm 10 (P t) 0).1 else (norm 10 (P t) 0).1 ++ [1] :=
      digits_step_of_pos (orbit 10 n t) (orbit_pos n h.pos t)
    change (pairs (D (t+1)))[i]?=some 9
    rw[hD1]
    exact o
  have hmono (t:Nat) : x t≤x (t+1):=by
    apply Classical.byContradiction
    intro H
    exact (hx (t+1)).2.2.1 (hout t (x (t+1)) (hx (t+1)).1 (by omega))
  have hw : SustainsNineWire wireG wireE 6 n tau0 x := by
    refine ⟨h.pos,by decide,by decide,by decide,?_,?_,?_,h.overflow_eq,?_,?_,?_,?_,hmono,?_⟩
    · intro tau ht
      simp [wireE,wireG] at ht
      have hk:tau=0∨tau=1∨tau=2∨tau=3∨tau=4∨tau=5∨tau=6∨tau=7∨tau=8∨tau=9∨tau=10∨tau=11:=by omega
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro tau ht
      simp [wireE,wireG] at ht
      have hk:tau=0∨tau=1∨tau=2∨tau=3∨tau=4∨tau=5∨tau=6∨tau=7∨tau=8∨tau=9∨tau=10∨tau=11:=by omega
      rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    · intro t
      change x t+6≤(P t).length
      rw[hlen]
      have :=(hx t).2.1
      have h0:=h.wide t
      change 12≤(D t).length at h0
      omega
    · intro t
      exact (hcar t (x t) (hx t).1 (by omega)).1
    · intro t
      exact (hcar t (x t) (hx t).1 (by omega)).2
    · intro t _
      exact ⟨by have :=hxgt t;omega,(hx t).2.2.2 (x t-1) (by have :=hxgt t;omega) (by have :=hxgt t;omega)⟩
    · intro t
      change (P t)[x t]?.getD 0≠9
      intro H
      have hh:x t<(P t).length:=by rw[hlen];have :=(hx t).2.1;have h0:=h.wide t;change 12≤(D t).length at h0;omega
      rw[List.getElem?_eq_getElem hh] at H
      simp only [Option.getD_some] at H
      exact (hx t).2.2.1 (by rw[List.getElem?_eq_getElem hh,H])
    · intro t j hj
      exact (hx (t+1)).2.2.2 (x t+j) (by have :=(hx t).1;omega) (by omega)
  exact no_sustained_wire hw (fun t=>by have :=(hx t).2.1;change 2*x t≤(D t).length;omega)

#print axioms no_persistent_opp
end Fusion196.FullPairP53