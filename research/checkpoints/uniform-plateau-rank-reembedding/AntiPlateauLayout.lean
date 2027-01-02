import AntiPlateauMany
namespace Fusion196.AntiPlateauLayout
open Lychrel196 DecimalDigits Fusion196.AntiPlateauWindow Fusion196.AntiPlateauMany
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000
set_option maxHeartbeats 0

structure Slot where
  gap : Nat
  pos : Nat
  useA : Bool

def slots : List Slot := [⟨0,0,false⟩,⟨1,0,true⟩,⟨0,1,false⟩,⟨1,1,true⟩,⟨0,2,false⟩,⟨1,2,true⟩,⟨0,3,false⟩,⟨1,3,true⟩,⟨0,4,false⟩,⟨1,4,true⟩,⟨0,5,false⟩,⟨1,5,true⟩,⟨0,6,false⟩,⟨1,6,true⟩,⟨0,7,false⟩,⟨1,7,true⟩,⟨0,8,false⟩,⟨1,8,true⟩,⟨0,9,false⟩,⟨1,9,true⟩,⟨0,10,false⟩,⟨1,10,true⟩,⟨1,11,false⟩,⟨2,0,true⟩,⟨1,12,false⟩,⟨2,1,true⟩,⟨1,13,false⟩,⟨2,2,true⟩,⟨1,14,false⟩,⟨2,3,true⟩,⟨1,15,false⟩,⟨2,4,true⟩,⟨1,16,false⟩,⟨2,5,true⟩,⟨1,17,false⟩,⟨2,6,true⟩,⟨1,18,false⟩,⟨2,7,true⟩,⟨1,19,false⟩,⟨2,8,true⟩,⟨2,9,false⟩,⟨3,0,true⟩,⟨2,10,false⟩,⟨3,1,true⟩,⟨2,11,false⟩,⟨3,2,true⟩,⟨2,12,false⟩,⟨3,3,true⟩,⟨2,13,false⟩,⟨3,4,true⟩,⟨2,14,false⟩,⟨3,5,true⟩,⟨2,15,false⟩,⟨3,6,true⟩,⟨3,7,false⟩,⟨4,0,true⟩,⟨3,8,false⟩,⟨4,1,true⟩,⟨3,9,false⟩,⟨4,2,true⟩,⟨3,10,false⟩,⟨4,3,true⟩,⟨3,11,false⟩,⟨4,4,true⟩,⟨4,5,false⟩,⟨5,0,true⟩,⟨4,6,false⟩,⟨5,1,true⟩,⟨4,7,false⟩,⟨5,2,true⟩,⟨5,3,false⟩,⟨6,0,true⟩]

theorem slots_bound : ∀ x,x∈slots→x.gap≤6 ∧ x.pos<20 := by
  have h:(slots.all (fun x=>decide (x.gap≤6 ∧ x.pos<20)))=true:=by decide
  intro x hx
  exact of_decide_eq_true ((List.all_eq_true.mp h) x hx)

theorem slots_unique : slots.Pairwise (fun x y=>x.gap≠y.gap ∨ x.pos≠y.pos) := by decide

def t (r : Nat) := r+1
def N (r : Nat) := 24*r
def L (r : Nat) := N r*t r+3
def start (r : Nat) (x : Slot) := 2*x.gap*r+2+2*x.pos
def mirror (r : Nat) (x : Slot) := N r-1-start r x
def spot (r : Nat) (x : Slot) : Spot :=
  ⟨start r x*t r,mirror r x*t r,x.useA⟩
def plan (r : Nat) := slots.map (spot r)

def InGap (r g i : Nat) : Prop :=
  g*r+2≤i ∧ i+3≤(g+1)*r

theorem start_gap (r : Nat) (x : Slot) (hr:44≤r) (hx:x∈slots) :
    InGap r (2*x.gap) (start r x) := by
  have h:=slots_bound x hx
  unfold InGap start
  rw [Nat.add_mul]
  omega

theorem start_lt (r : Nat) (x : Slot) (hr:44≤r) (hx:x∈slots) :
    start r x<N r:=by
  have h:=start_gap r x hr hx
  have hx1:=slots_bound x hx
  have hh:=Nat.mul_le_mul_right r (show 2*x.gap+1≤24 by omega)
  unfold InGap at h
  unfold N
  omega

theorem mirror_gap (r : Nat) (x : Slot) (hr:44≤r) (hx:x∈slots) :
    InGap r (23-2*x.gap) (mirror r x) := by
  have hb:=slots_bound x hx
  have h:=start_gap r x hr hx
  have hi:=start_lt r x hr hx
  have hA:=Nat.mul_le_mul_right r (show 2*x.gap≤23 by omega)
  have he:(23-2*x.gap)*r=(23*r)-(2*x.gap*r):=by
    rw [Nat.sub_mul]
  have h24:(23-2*x.gap+1)*r=24*r-(2*x.gap*r):=by
    rw [show 23-2*x.gap+1=24-2*x.gap by omega,Nat.sub_mul]
  unfold InGap at h ⊢
  unfold mirror N at hi ⊢
  rw [he,h24]
  rw [Nat.add_mul,Nat.one_mul] at h
  omega

theorem gaps_apart (r g h i j : Nat) (hg:InGap r g i) (hh:InGap r h j)
    (hd:g≠h) : i+2≤j ∨ j+2≤i := by
  unfold InGap at hg hh
  by_cases hglt:g<h
  · have hm:=Nat.mul_le_mul_right r (show g+1≤h by omega)
    exact Or.inl (by omega)
  · have hm:=Nat.mul_le_mul_right r (show h+1≤g by omega)
    exact Or.inr (by omega)

theorem starts_apart (r : Nat) (x y : Slot) (hr:44≤r)
    (hx:x∈slots) (hy:y∈slots) (hd:x.gap≠y.gap ∨ x.pos≠y.pos) :
    start r x+2≤start r y ∨ start r y+2≤start r x := by
  by_cases he:x.gap=y.gap
  · unfold start
    rw [he]
    omega
  · exact gaps_apart r _ _ _ _ (start_gap r x hr hx) (start_gap r y hr hy) (by omega)

theorem mirror_apart (r : Nat) (x y : Slot) (hr:44≤r)
    (hx:x∈slots) (hy:y∈slots) (hd:x.gap≠y.gap ∨ x.pos≠y.pos) :
    mirror r x+2≤mirror r y ∨ mirror r y+2≤mirror r x := by
  have h:=starts_apart r x y hr hx hy hd
  have h1:=start_lt r x hr hx
  have h2:=start_lt r y hr hy
  unfold mirror
  omega

theorem cross_apart (r : Nat) (x y : Slot) (hr:44≤r) (hx:x∈slots) (hy:y∈slots) :
    start r x+2≤mirror r y ∨ mirror r y+2≤start r x := by
  have h1:=slots_bound x hx
  have h2:=slots_bound y hy
  exact gaps_apart r _ _ _ _ (start_gap r x hr hx) (mirror_gap r y hr hy) (by omega)

theorem scale_apart (r i j : Nat) (hr:44≤r) (h:i+2≤j ∨ j+2≤i) :
    i*t r+capLen (t r)≤j*t r ∨ j*t r+capLen (t r)≤i*t r := by
  rcases h with h|h
  · have hm:=Nat.mul_le_mul_right (t r) h
    rw [Nat.add_mul] at hm
    unfold capLen t at *
    omega
  · have hm:=Nat.mul_le_mul_right (t r) h
    rw [Nat.add_mul] at hm
    unfold capLen t at *
    omega

theorem specs_apart (r : Nat) (x y : Slot) (hr:44≤r)
    (hx:x∈slots) (hy:y∈slots) (hd:x.gap≠y.gap ∨ x.pos≠y.pos) :
    apart (t r) (spot r x) (spot r y) := by
  have h1:=scale_apart r _ _ hr (starts_apart r x y hr hx hy hd)
  have h2:=scale_apart r _ _ hr (mirror_apart r x y hr hx hy hd)
  have h3:=scale_apart r _ _ hr (cross_apart r x y hr hx hy)
  have h4:=scale_apart r _ _ hr (cross_apart r y x hr hy hx)
  intro i hh hc
  simp only [touch,spot] at hh hc
  omega

theorem plan_pairwise (r : Nat) (hr:44≤r) : (plan r).Pairwise (apart (t r)) := by
  unfold plan
  rw [List.pairwise_map]
  -- Strengthen the finite coordinate uniqueness by membership.
  have h:=slots_unique
  generalize he:slots=xs at *
  have hb:∀ x,x∈xs→x∈slots:=by intro x hx;rw [he];exact hx
  clear he
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    rw [List.pairwise_cons] at h ⊢
    refine ⟨fun y hy=>specs_apart r x y hr (hb x (by simp))
      (hb y (by simp [hy])) (h.1 y hy),?_⟩
    exact ih h.2 (fun y hy=>hb y (by simp [hy]))

theorem spot_length (r : Nat) (x : Slot) (hr:44≤r) (hx:x∈slots) :
    len (spot r x).p (capLen (t r)) (spot r x).s=L r := by
  have hi:=start_lt r x hr hx
  have he:start r x+1+mirror r x=N r:=by unfold mirror;omega
  unfold len spot capLen L
  rw [show start r x*t r+(t r+3)+mirror r x*t r=
    (start r x+1+mirror r x)*t r+3 by simp [Nat.add_mul,Nat.add_assoc];omega,he]

theorem gap_window (r g i p : Nat) (hr:44≤r) (hg:InGap r g i)
    (hp:i*t r≤p) (he:p<i*t r+capLen (t r)) :
    g*r*t r+3≤p ∧ p<(g+1)*r*t r-r := by
  unfold InGap at hg
  have h1:=Nat.mul_le_mul_right (t r) hg.1
  have h2:=Nat.mul_le_mul_right (t r) hg.2
  rw [Nat.add_mul (g*r) 2 (t r)] at h1
  rw [Nat.add_mul i 3 (t r)] at h2
  have hlow:r≤(g+1)*r:=by
    simpa using Nat.mul_le_mul_right r (show 1≤g+1 by omega)
  have hM:(g+1)*r≤(g+1)*r*t r:=by
    simpa using Nat.mul_le_mul_left ((g+1)*r) (show 1≤t r by unfold t;omega)
  unfold capLen t at *
  omega

def Stock (r : Nat) (d : Nat→Nat) : Prop :=
  ∀ g,g<24→∀ i,g*r*t r+3≤i→i<(g+1)*r*t r-r→
    d i=if g%2=0 then 0 else 9

theorem layout_legal (r : Nat) (d : Nat→Nat) (hr:44≤r)
    (hs:Stock r d) (hb:∀ i,i<L r→d i≤9) (hl:0<d (L r-1)) :
    ∀ y,y∈plan r→legal d (L r) (t r) y := by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
  have hbound:=slots_bound x hx
  have hlen:=spot_length r x hr hx
  have h1:=start_gap r x hr hx
  have h2:=mirror_gap r x hr hx
  have hp:0<(spot r x).p:=by
    unfold spot
    have hi:0<start r x:=by unfold start;omega
    exact Nat.mul_pos hi (by unfold t;omega)
  have hq:0<(spot r x).s:=by
    unfold spot
    have hi:0<mirror r x:=by unfold InGap at h2;omega
    exact Nat.mul_pos hi (by unfold t;omega)
  have hsep:=scale_apart r _ _ hr (cross_apart r x x hr hx hx)
  refine ⟨hlen,hp,hq,by unfold capLen t;omega,hsep,?_,?_,?_,?_⟩
  · intro i hlo hhi
    have h:=gap_window r (2*x.gap) (start r x) i hr h1 hlo hhi
    rw [hs _ (by omega) i h.1 h.2]
    simp
  · intro i hlo hhi
    have h:=gap_window r (23-2*x.gap) (mirror r x) i hr h2 hlo hhi
    rw [hs _ (by omega) i h.1 h.2]
    simp [show (23-2*x.gap)%2≠0 by omega]
  · intro i hi
    rw [hlen] at hi
    exact hb i hi
  · rw [hlen];exact hl

theorem actual_layout (r : Nat) (d : Nat→Nat) (hr:44≤r)
    (hs:Stock r d) (hb:∀ i,i<L r→d i≤9) (hl:0<d (L r-1)) :
    RunFacts d (run d (t r) (plan r)) (L r) (t r) (plan r) :=
  run_facts d _ _ _ (by unfold t;omega) hb (layout_legal r d hr hs hb hl) (plan_pairwise r hr)

#print axioms actual_layout
#print axioms plan_pairwise
end Fusion196.AntiPlateauLayout
