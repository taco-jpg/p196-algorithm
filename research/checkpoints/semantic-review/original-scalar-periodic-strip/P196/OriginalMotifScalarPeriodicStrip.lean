import P196.OriginalMotifScalarSynchronizedStrip
import P196.OriginalMotifScalarFiniteReturn

/-! SOURCE_ONLY_UNCOMPILED.
Temporal folding of one common-depth strip from the same finite returned
LegalScalarBoundary path. Every array is sampled at t % p. Only the two
actual cap-digit arrays are identified across the endpoint; no equality
of carries at unequal actual widths is assumed. -/
namespace P196.OriginalMotifScalarPeriodicStrip
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarPackedColumns
open P196.OriginalMotifScalarCommonDepth
open P196.OriginalMotifScalarSynchronizedStrip
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

private theorem mod_successor_index (p t : Nat) :
    (t%p+1)%p=(t+1)%p := by
  rw [Nat.add_mod t 1 p,Nat.add_mod (t%p) 1 p,Nat.mod_mod]

private theorem folded_successor
    (p : Nat) (hp : 0<p) (F : Nat → Nat)
    (hF : F p=F 0) (t : Nat) :
    F ((t+1)%p)=F (t%p+1) := by
  have ht : t%p<p := Nat.mod_lt t hp
  rw [←mod_successor_index p t]
  by_cases hn : t%p+1<p
  · rw [Nat.mod_eq_of_lt hn]
  · have he : t%p+1=p := by omega
    rw [he,Nat.mod_self,hF]

/-- One jointly periodic witness at every cut of the original finite
cap path. The realization clause fixes every selected value to the
actual original packed word and carry at the selected phase. -/
theorem scalar_legal_finite_return_periodic_strip
    (S p : Nat) (hS : 0<S) (hp : 0<p)
    (x y d g : Nat → Nat)
    (h : ∀ t, t<p → LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x p=x 0) (hy : y p=y 0) (hd : d p=d 0) :
    let M := grownMiddle g 7
    let W := fun t => S+M t+S
    let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
    let q := fun t => columnSum (e t) (W t)
    let G := fun t => g (t%p)
    let delta := fun t => d (t%p)
    ∃ A B L H D : Nat → Nat → Nat,
      (∀ i t,
        A i t=e (t%p) i ∧
        B i t=e (t%p) (W (t%p)-1-i) ∧
        L i t=carry (q (t%p)) i ∧
        H i t=carry (q (t%p)) (W (t%p)-i) ∧
        D i t=(if i=0 then 1 else output (q (t%p)) (W (t%p)-i))) ∧
      (∀ i, i≤S → ∀ t,
        A i (t+p)=A i t ∧ B i (t+p)=B i t ∧
        L i (t+p)=L i t ∧ H i (t+p)=H i t ∧ D i (t+p)=D i t) ∧
      (∀ t, A S t=delta t ∧ B S t=delta t ∧
        L S t=(if delta t=6 then 1 else 0) ∧
        H S t=(if delta t=6 then 1 else 0) ∧
        (G t=1 → D S t=delta (t+1))) ∧
      (∀ t, L 0 t=0 ∧ H 0 t=G t ∧ D 0 t=1) ∧
      (∀ i, i<S → ∀ t, A i t<10 ∧ B i t<10 ∧
        L i t≤1 ∧ H i t≤1 ∧ L (i+1) t≤1 ∧
        H (i+1) t≤1 ∧ D i t<10 ∧ D (i+1) t<10 ∧
        L (i+1) t=(A i t+B i t+L i t)/10 ∧
        H i t=(A i t+B i t+H (i+1) t)/10 ∧
        A i (t+1)=(A i t+B i t+L i t)%10 ∧
        D (i+1) t=(A i t+B i t+H (i+1) t)%10 ∧
        B i (t+1)=(if G t=1 then D i t else D (i+1) t)) := by
  let M := grownMiddle g 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (x t) (y t) (d t)
  let q := fun t => columnSum (e t) (W t)
  let G := fun t => g (t%p)
  let delta := fun t => d (t%p)
  let X := fun t => x (t%p)
  let Y := fun t => y (t%p)
  have he : ∀ t, LegalScalarBoundary S (X t) (Y t) (delta t)
      (X (t+1)) (Y (t+1)) (delta (t+1)) (G t) :=
    P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_periodic
      S p x y d g hp h hx hy hd
  let N := grownMiddle G 7
  let V := fun t => S+N t+S
  let E := fun t => scalarPackedDigits S (N t) (X t) (Y t) (delta t)
  let Q := fun t => columnSum (E t) (V t)
  let A0 := fun i t => E t i
  let B0 := fun i t => E t (V t-1-i)
  let L0 := fun i t => carry (Q t) i
  let H0 := fun i t => carry (Q t) (V t-i)
  let D0 := fun i t => if i=0 then 1 else output (Q t) (V t-i)
  let A := fun i t => A0 i (t%p)
  let B := fun i t => B0 i (t%p)
  let L := fun i t => L0 i (t%p)
  let H := fun i t => H0 i (t%p)
  let D := fun i t => D0 i (t%p)
  have hNbound : ∀ t, 7≤N t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
      change 7≤N t+G t
      omega
  have hNprefix (u : Nat) (hu : u≤p) : N u=M u :=
    P196.OriginalMotifScalarFiniteReturn.grownMiddle_periodic_prefix g 7 p u hu
  have hVprefix (u : Nat) (hu : u<p) : V u=W u := by
    change S+N u+S=S+M u+S
    rw [hNprefix u (by omega)]
  have hEprefix (u : Nat) (hu : u<p) : E u=e u := by
    funext j
    change scalarPackedDigits S (N u) (x (u%p)) (y (u%p)) (d (u%p)) j=
      scalarPackedDigits S (M u) (x u) (y u) (d u) j
    rw [hNprefix u (by omega),Nat.mod_eq_of_lt hu]
  have hQprefix (u : Nat) (hu : u<p) : Q u=q u := by
    change columnSum (E u) (V u)=columnSum (e u) (W u)
    rw [hEprefix u hu,hVprefix u hu]
  have hwrap (i : Nat) (hi : i≤S) :
      A0 i p=A0 i 0 ∧ B0 i p=B0 i 0 := by
    have hpair := packed_outer_pair S (N p) (X p) (Y p) (delta p) i
      (hNbound p) (by omega)
    have hzero := packed_outer_pair S (N 0) (X 0) (Y 0) (delta 0) i
      (hNbound 0) (by omega)
    constructor
    · change E p i=E 0 i
      calc
        E p i=(if i<S then X p/10^i%10 else delta p) := hpair.1
        _=(if i<S then X 0/10^i%10 else delta 0) := by
          simp only [X,delta,Nat.mod_self,Nat.zero_mod]
        _=E 0 i := hzero.1.symm
    · change E p (V p-1-i)=E 0 (V 0-1-i)
      calc
        E p (V p-1-i)=(if i<S then Y p/10^(S-1-i)%10 else delta p) := hpair.2
        _=(if i<S then Y 0/10^(S-1-i)%10 else delta 0) := by
          simp only [Y,delta,Nat.mod_self,Nat.zero_mod]
        _=E 0 (V 0-1-i) := hzero.2.symm
  have hmiddle : ∀ t, A0 S t=delta t ∧ B0 S t=delta t ∧
      L0 S t=(if delta t=6 then 1 else 0) ∧
      H0 S t=(if delta t=6 then 1 else 0) ∧
      (G t=1 → D0 S t=delta (t+1)) := by
    intro t
    have hpairs := packed_outer_pair S (N t) (X t) (Y t) (delta t) S
      (hNbound t) (by omega)
    have ht := common_depth_terminal S X Y delta G hS he t
    have ha : A0 S t=delta t := by
      simpa only [A0,E,Nat.lt_irrefl,if_false] using hpairs.1
    have hb : B0 S t=delta t := by
      simpa only [B0,E,V,Nat.lt_irrefl,if_false] using hpairs.2
    change L0 S t=(if delta t=6 then 1 else 0) ∧
      H0 S t=(if delta t=6 then 1 else 0) ∧
      (G t=1 → output (Q t) (V t-S)=delta (t+1)) at ht
    refine ⟨ha,hb,ht.1,ht.2.1,?_⟩
    intro hg
    simpa only [D0,if_neg (show S≠0 by omega)] using ht.2.2 hg
  have houter : ∀ t, L0 0 t=0 ∧ H0 0 t=G t ∧ D0 0 t=1 := by
    intro t
    have ht := packed_legal_edge_columns S (N t) (X t) (Y t) (delta t)
      (X (t+1)) (Y (t+1)) (delta (t+1)) (G t) hS (he t)
    refine ⟨rfl,?_,rfl⟩
    change carry (Q t) (V t-0)=G t
    rw [Nat.sub_zero]
    exact ht.1
  refine ⟨A,B,L,H,D,?_,?_,?_,?_,?_⟩
  · intro i t
    have hu : t%p<p := Nat.mod_lt t hp
    refine ⟨?_,?_,?_,?_,?_⟩
    · change E (t%p) i=e (t%p) i
      rw [hEprefix _ hu]
    · change E (t%p) (V (t%p)-1-i)=e (t%p) (W (t%p)-1-i)
      rw [hEprefix _ hu,hVprefix _ hu]
    · change carry (Q (t%p)) i=carry (q (t%p)) i
      rw [hQprefix _ hu]
    · change carry (Q (t%p)) (V (t%p)-i)=carry (q (t%p)) (W (t%p)-i)
      rw [hQprefix _ hu,hVprefix _ hu]
    · change (if i=0 then 1 else output (Q (t%p)) (V (t%p)-i))=
        (if i=0 then 1 else output (q (t%p)) (W (t%p)-i))
      rw [hQprefix _ hu,hVprefix _ hu]
  · intro i hi t
    have hm : (t+p)%p=t%p := by
      rw [Nat.add_mod]
      simp
    change A0 i ((t+p)%p)=A0 i (t%p) ∧
      B0 i ((t+p)%p)=B0 i (t%p) ∧
      L0 i ((t+p)%p)=L0 i (t%p) ∧
      H0 i ((t+p)%p)=H0 i (t%p) ∧
      D0 i ((t+p)%p)=D0 i (t%p)
    rw [hm] <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · intro t
    have ht := hmiddle (t%p)
    refine ⟨?_,?_,?_,?_,?_⟩
    · simpa only [A,delta,Nat.mod_mod] using ht.1
    · simpa only [B,delta,Nat.mod_mod] using ht.2.1
    · simpa only [L,delta,Nat.mod_mod] using ht.2.2.1
    · simpa only [H,delta,Nat.mod_mod] using ht.2.2.2.1
    · intro hg
      have hg' : G (t%p)=1 := by simpa only [G,Nat.mod_mod] using hg
      have hd' := ht.2.2.2.2 hg'
      simpa only [D,delta,mod_successor_index] using hd'
  · intro t
    simpa only [L,H,D,G,Nat.mod_mod] using houter (t%p)
  · intro i hi t
    have hc := packed_strip_cell S X Y delta G hS he i (by omega)
    obtain ⟨ha,hb,hl,hh,hln,hhn,hD,hDn⟩ := hc.1 (t%p)
    obtain ⟨hl',hh',ha',hd',hb'⟩ := hc.2 (t%p)
    have haNext : A i (t+1)=A0 i (t%p+1) :=
      folded_successor p hp (A0 i) (hwrap i (by omega)).1 t
    have hbNext : B i (t+1)=B0 i (t%p+1) :=
      folded_successor p hp (B0 i) (hwrap i (by omega)).2 t
    refine ⟨ha,hb,hl,hh,hln,hhn,hD,hDn,hl',hh',?_,hd',?_⟩
    · exact haNext.trans ha'
    · have hb'' : B0 i (t%p+1)=(if G t=1 then D i t else D (i+1) t) := by
        simpa only [G,Nat.mod_mod] using hb'
      exact hbNext.trans hb''

#print axioms scalar_legal_finite_return_periodic_strip
end P196.OriginalMotifScalarPeriodicStrip
