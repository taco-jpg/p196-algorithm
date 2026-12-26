import P196.DigitCarry.RunDynamics.RunRewrite.Local

/-! REPORT_205 D3: constructive carry fields for bounded two-sided words
with eventual nonneutral constant tails, using the existing normalizer. -/

namespace PaperIsolatedInterfaces

open Agent109 PaperRunRewrite

abbrev Row := Int → Nat

def LeftCarry (u c : Row) : Prop :=
  (∀ i, c i≤1) ∧ ∀ i, c (i+1)=f (u i) (c i)

def RightCarry (u c : Row) : Prop :=
  (∀ i, c i≤1) ∧ ∀ i, c (i-1)=f (u i) (c i)

def scan (u : Row) (a : Int) (e n : Nat) : Nat :=
  (norm ((List.range n).map (fun (j : Nat)=>u (a+(j:Int)))) e).2

theorem scan_zero (u : Row) (a : Int) (e : Nat) : scan u a e 0=e := rfl

theorem scan_succ (u : Row) (a : Int) (e n : Nat) :
    scan u a e (n+1)=f (u (a+(n:Int))) (scan u a e n) := by
  simp only [scan,List.range_succ,List.map_append,List.map_cons,List.map_nil,norm_append,norm]
  rfl

theorem scan_bit (u : Row) (a : Int) (e n : Nat)
    (hu : ∀ i,u i≤18) (he : e≤1) : scan u a e n≤1 := by
  apply norm_carry_le _ _ _ he
  intro x hx
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
  exact hu _

theorem stable_carry (s : Nat) (hs : s≤18) : f s (kOf s)=kOf s := by
  unfold f kOf
  split <;> omega

theorem stable_bit (s : Nat) : kOf s≤1 := by
  unfold kOf
  split <;> omega

def fromLeft (u : Row) (a : Int) (A : Nat) : Row :=
  fun i=>if i<a then kOf A else scan u a (kOf A) (i-a).toNat

theorem fromLeft_bit (u : Row) (a : Int) (A : Nat) (hu : ∀ i,u i≤18) :
    ∀ i,fromLeft u a A i≤1 := by
  intro i
  unfold fromLeft
  split
  · exact stable_bit A
  · exact scan_bit u a _ _ hu (stable_bit A)

theorem fromLeft_start (u : Row) (a : Int) (A : Nat) :
    fromLeft u a A a=kOf A := by
  simp [fromLeft,scan_zero]

theorem fromLeft_rec (u : Row) (a : Int) (A : Nat) (hA : A≤18)
    (hu : ∀ i,i<a → u i=A) :
    ∀ i,fromLeft u a A (i+1)=f (u i) (fromLeft u a A i) := by
  intro i
  by_cases hi : i<a
  · rw [show fromLeft u a A i=kOf A by simp [fromLeft,hi],hu i hi,stable_carry A hA]
    by_cases hj : i+1<a
    · rw [fromLeft,if_pos hj]
    · have he : i+1=a := by omega
      rw [he,fromLeft_start]
  · have hj : ¬i+1<a := by omega
    have hn : (i+1-a).toNat=(i-a).toNat+1 := by omega
    have he : a+((i-a).toNat:Int)=i := by omega
    simp only [fromLeft,if_neg hj,if_neg hi]
    rw [hn,scan_succ,he]

theorem left_exists (u : Row) (a : Int) (A : Nat) (hu : ∀ i,u i≤18)
    (hA : A≤18) (ht : ∀ i,i<a → u i=A) : ∃ c,LeftCarry u c :=
  ⟨fromLeft u a A,fromLeft_bit u a A hu,fromLeft_rec u a A hA ht⟩

theorem reset_left (u c : Row) (hc : LeftCarry u c) (i : Int)
    (hs : u (i-1)≤18) (hn : u (i-1)≠9) : c i=kOf (u (i-1)) := by
  have hr:=hc.2 (i-1)
  rw [show i-1+1=i by omega] at hr
  rw [hr,f_reset _ _ hs hn (hc.1 _)]

theorem reset_right (u c : Row) (hc : RightCarry u c) (i : Int)
    (hs : u (i+1)≤18) (hn : u (i+1)≠9) : c i=kOf (u (i+1)) := by
  have hr:=hc.2 (i+1)
  rw [show i+1-1=i by omega] at hr
  rw [hr,f_reset _ _ hs hn (hc.1 _)]

theorem forward_agreement (u v c d : Row) (hc : LeftCarry u c) (hd : LeftCarry v d)
    (a : Int) (n : Nat) (h0 : c a=d a)
    (hu : ∀ i,a≤i → i<a+(n:Int) → u i=v i) :
    c (a+(n:Int))=d (a+(n:Int)) := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
      have he:=ih (fun i hi hj=>hu i hi (by omega))
      have hs:=hu (a+(n:Int)) (by omega) (by omega)
      have hk : a+((n+1:Nat):Int)=a+(n:Int)+1 := by omega
      rw [hk,hc.2,hd.2,he,hs]

theorem left_unique (u c d : Row) (hc : LeftCarry u c) (hd : LeftCarry u d)
    (a : Int) (A : Nat) (hA : A≤18) (hn : A≠9)
    (ht : ∀ i,i<a → u i=A) : c=d := by
  funext i
  let j:=min a i
  have hj : u (j-1)=A:=ht _ (by dsimp [j]; omega)
  have hc0:=reset_left u c hc j (by rw [hj]; exact hA) (by rw [hj]; exact hn)
  have hd0:=reset_left u d hd j (by rw [hj]; exact hA) (by rw [hj]; exact hn)
  have he : j+(((i-j).toNat):Int)=i := by dsimp [j]; omega
  have hh:=forward_agreement u u c d hc hd j (i-j).toNat (hc0.trans hd0.symm)
    (fun _ _ _=>rfl)
  rwa [he] at hh

def reflect (u : Row) : Row := fun i=>u (-i)

theorem reflect_left (u c : Row) (h : LeftCarry u c) :
    RightCarry (reflect u) (reflect c) := by
  refine ⟨fun i=>h.1 (-i),?_⟩
  intro i
  change c (-(i-1))=f (u (-i)) (c (-i))
  rw [show -(i-1)= -i+1 by omega,h.2]

theorem reflect_right (u c : Row) (h : RightCarry u c) :
    LeftCarry (reflect u) (reflect c) := by
  refine ⟨fun i=>h.1 (-i),?_⟩
  intro i
  change c (-(i+1))=f (u (-i)) (c (-i))
  rw [show -(i+1)= -i-1 by omega,h.2]

theorem reflect_twice (u : Row) : reflect (reflect u)=u := by
  funext i
  simp [reflect]

theorem right_exists (u : Row) (b : Int) (B : Nat) (hu : ∀ i,u i≤18)
    (hB : B≤18) (ht : ∀ i,b≤i → u i=B) : ∃ c,RightCarry u c := by
  obtain ⟨c,hc⟩:=left_exists (reflect u) (1-b) B (fun i=>hu (-i)) hB
    (fun i hi=>ht (-i) (by omega))
  refine ⟨reflect c,?_⟩
  simpa only [reflect_twice] using reflect_left (reflect u) c hc

theorem right_unique (u c d : Row) (hc : RightCarry u c) (hd : RightCarry u d)
    (b : Int) (B : Nat) (hB : B≤18) (hn : B≠9)
    (ht : ∀ i,b≤i → u i=B) : c=d := by
  have he:=left_unique (reflect u) (reflect c) (reflect d)
    (reflect_right u c hc) (reflect_right u d hd) (1-b) B hB hn
    (fun i hi=>ht (-i) (by omega))
  have hh:=congrArg reflect he
  simpa only [reflect_twice] using hh

structure Profile where
  row : Row
  bounded : ∀ i,row i≤18
  lo : Int
  hi : Int
  ordered : lo≤hi
  low : Nat
  high : Nat
  low_non9 : low≠9
  high_non9 : high≠9
  left_tail : ∀ i,i<lo → row i=low
  right_tail : ∀ i,hi≤i → row i=high

theorem Profile.low_bound (u : Profile) : u.low≤18 := by
  have h:=u.bounded (u.lo-1)
  rwa [u.left_tail _ (by omega)] at h

theorem Profile.high_bound (u : Profile) : u.high≤18 := by
  have h:=u.bounded u.hi
  rwa [u.right_tail _ (by omega)] at h

noncomputable def Profile.left (u : Profile) : Row :=
  Classical.choose (left_exists u.row u.lo u.low u.bounded u.low_bound u.left_tail)

noncomputable def Profile.right (u : Profile) : Row :=
  Classical.choose (right_exists u.row u.hi u.high u.bounded u.high_bound u.right_tail)

theorem Profile.left_spec (u : Profile) : LeftCarry u.row u.left :=
  Classical.choose_spec (left_exists u.row u.lo u.low u.bounded u.low_bound u.left_tail)

theorem Profile.right_spec (u : Profile) : RightCarry u.row u.right :=
  Classical.choose_spec (right_exists u.row u.hi u.high u.bounded u.high_bound u.right_tail)

theorem Profile.left_eq (u : Profile) (c : Row) (hc : LeftCarry u.row c) : u.left=c :=
  left_unique u.row u.left c u.left_spec hc u.lo u.low u.low_bound u.low_non9 u.left_tail

theorem Profile.right_eq (u : Profile) (c : Row) (hc : RightCarry u.row c) : u.right=c :=
  right_unique u.row u.right c u.right_spec hc u.hi u.high u.high_bound u.high_non9 u.right_tail

end PaperIsolatedInterfaces

#print axioms PaperIsolatedInterfaces.left_exists
#print axioms PaperIsolatedInterfaces.right_exists
#print axioms PaperIsolatedInterfaces.left_unique
#print axioms PaperIsolatedInterfaces.right_unique
