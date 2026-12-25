import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Local column equations for one SAME E8 physical right-cap return.
The two carry arrays are the actual scans of each complete source row.
A finite column follows the original target crop, with explicit interior
margins. No global Fields object, First228 realization, independently
chosen inlet, new finite table, or shortened return is introduced.
-/
namespace NeutralNineCap.EightBulkLocalColumns

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingLocalColumnEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingLocalColumnSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))

def cell (Q : List Nat) (j : Nat) : Nat := Q.getD j 0

/-- Forward carry immediately before the displayed cell. -/
def lowAt (Q : List Nat) (li j : Nat) : Nat :=
  exitCarry (Q.take j) li

/-- Reverse carry including the displayed cell. -/
def highAt (Q : List Nat) (hi j : Nat) : Nat :=
  exitCarry (Q.drop j).reverse hi

private theorem cell_bound (Q : List Nat) (hQ : bounded Q) (j : Nat) :
    cell Q j<=18 := by
  induction Q generalizing j with
  | nil => change 0<=18; omega
  | cons a Q ih =>
    cases j with
    | zero => exact hQ a List.mem_cons_self
    | succ j =>
      exact ih (fun x hx => hQ x (List.mem_cons_of_mem a hx)) j

private theorem low_bound (Q : List Nat) (hQ : bounded Q) (li j : Nat)
    (hli : li<=1) : lowAt Q li j<=1 := by
  apply exit_bound _ _ hli
  intro x hx
  exact hQ x (List.mem_of_mem_take hx)

private theorem high_bound (Q : List Nat) (hQ : bounded Q) (hi j : Nat)
    (hhi : hi<=1) : highAt Q hi j<=1 := by
  apply exit_bound _ _ hhi
  intro x hx
  exact hQ x (List.mem_of_mem_drop (List.mem_reverse.mp hx))

private theorem low_succ (Q : List Nat) (li j : Nat) (hj : j<Q.length) :
    lowAt Q li (j+1)=(cell Q j+lowAt Q li j)/10 := by
  induction Q generalizing li j with
  | nil => simp only [List.length_nil] at hj; omega
  | cons a Q ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change exitCarry (Q.take (j+1)) ((a+li)/10)=
        (Q.getD j 0+exitCarry (Q.take j) ((a+li)/10))/10
      exact ih ((a+li)/10) j (by
        simp only [List.length_cons] at hj
        omega)

private theorem high_succ (Q : List Nat) (hi j : Nat) (hj : j<Q.length) :
    highAt Q hi j=(cell Q j+highAt Q hi (j+1))/10 := by
  induction Q generalizing j with
  | nil => simp only [List.length_nil] at hj; omega
  | cons a Q ih =>
    cases j with
    | zero =>
      change exitCarry (a::Q).reverse hi=(a+exitCarry Q.reverse hi)/10
      simp only [List.reverse_cons,exit_append,exitCarry]
    | succ j =>
      change highAt Q hi j=(cell Q j+highAt Q hi (j+1))/10
      exact ih j (by
        simp only [List.length_cons] at hj
        omega)

private theorem low_digit (Q : List Nat) (li j : Nat) (hj : j<Q.length) :
    (digits Q li).getD j 0=(cell Q j+lowAt Q li j)%10 := by
  induction Q generalizing li j with
  | nil => simp only [List.length_nil] at hj; omega
  | cons a Q ih =>
    cases j with
    | zero => rfl
    | succ j =>
      change (digits Q ((a+li)/10)).getD j 0=
        (cell Q j+lowAt Q ((a+li)/10) j)%10
      exact ih ((a+li)/10) j (by
        simp only [List.length_cons] at hj
        omega)

private theorem reverse_digits_cons (a : Nat) (Q : List Nat) (hi : Nat) :
    (digits (a::Q).reverse hi).reverse=
      (a+exitCarry Q.reverse hi)%10::(digits Q.reverse hi).reverse := by
  simp only [List.reverse_cons,digits_append,List.reverse_append,digits,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]

private theorem high_digit (Q : List Nat) (hi j : Nat) (hj : j<Q.length) :
    (digits Q.reverse hi).reverse.getD j 0=
      (cell Q j+highAt Q hi (j+1))%10 := by
  induction Q generalizing j with
  | nil => simp only [List.length_nil] at hj; omega
  | cons a Q ih =>
    rw [reverse_digits_cons]
    cases j with
    | zero => rfl
    | succ j =>
      change (digits Q.reverse hi).reverse.getD j 0=
        (cell Q j+highAt Q hi (j+1))%10
      exact ih j (by
        simp only [List.length_cons] at hj
        omega)

private theorem append_get_left (A B : List Nat) (j : Nat) (hj : j<A.length) :
    (A++B).getD j 0=A.getD j 0 := by
  induction A generalizing j with
  | nil => simp only [List.length_nil] at hj; omega
  | cons a A ih =>
    cases j with
    | zero => rfl
    | succ j =>
      exact ih j (by
        simp only [List.length_cons] at hj
        omega)

private theorem append_get_right (A B : List Nat) (j : Nat) :
    (A++B).getD (A.length+j) 0=B.getD j 0 := by
  induction A with
  | nil => simp only [List.nil_append,List.length_nil,Nat.zero_add]
  | cons a A ih =>
    have hs : (a::A).length+j=(A.length+j)+1 := by
      simp only [List.length_cons]
      omega
    rw [hs]
    change (A++B).getD (A.length+j) 0=B.getD j 0
    exact ih

private theorem middle_get (A B C : List Nat) (j : Nat) (hj : j<B.length) :
    (A++B++C).getD (A.length+j) 0=B.getD j 0 := by
  rw [List.append_assoc,append_get_right]
  exact append_get_left B C j hj

private theorem zip_get (A B : List Nat) (j : Nat)
    (ha : j<A.length) (hb : j<B.length) :
    (List.zipWith (Nat.add) A B).getD j 0=A.getD j 0+B.getD j 0 := by
  induction A generalizing B j with
  | nil => simp only [List.length_nil] at ha; omega
  | cons a A ih =>
    cases B with
    | nil => simp only [List.length_nil] at hb; omega
    | cons b B =>
      cases j with
      | zero => rfl
      | succ j =>
        exact ih B j (by
          simp only [List.length_cons] at ha
          omega) (by
          simp only [List.length_cons] at hb
          omega)

private theorem window_odd_cell (Q L R : List Nat) (li hi j : Nat)
    (hj : j<Q.length) :
    (window Q li hi L [] R).getD j 0=
      (cell Q j+lowAt Q li j)%10+
      (cell Q j+highAt Q hi (j+1))%10 := by
  change (List.zipWith Nat.add (digits Q li++L)
    ((digits Q.reverse hi).reverse++R)).getD j 0=_
  rw [zip_get _ _ j (by
      simp only [List.length_append,digits_length]
      omega) (by
      simp only [List.length_append,List.length_reverse,digits_length]
      omega)]
  rw [append_get_left _ _ j (by simpa only [digits_length] using hj),
    append_get_left _ _ j (by
      simpa only [List.length_reverse,digits_length] using hj),
    low_digit Q li j hj,high_digit Q hi j hj]

private theorem window_even_cell (Q L R : List Nat) (li hi b j : Nat)
    (hj : j+1<Q.length) :
    (window Q li hi L [b] R).getD (j+1) 0=
      (cell Q (j+1)+lowAt Q li (j+1))%10+
      (cell Q j+highAt Q hi (j+1))%10 := by
  change (List.zipWith Nat.add (digits Q li++L)
    (b::((digits Q.reverse hi).reverse++R))).getD (j+1) 0=_
  rw [zip_get _ _ (j+1) (by
      simp only [List.length_append,digits_length]
      omega) (by
      simp only [List.length_cons,List.length_append,List.length_reverse,digits_length]
      omega)]
  rw [append_get_left _ _ (j+1) (by simpa only [digits_length] using hj),
    low_digit Q li (j+1) hj]
  change _+((digits Q.reverse hi).reverse++R).getD j 0=_
  rw [append_get_left _ _ j (by
      simp only [List.length_reverse,digits_length]
      omega),high_digit Q hi j (by omega)]

private theorem high_prefix_length (u : Nat) :
    (tableFrame (u%76)).highLeft0.length=1-u%2 := by
  have hs := (existingLocalColumnSchedule
    (show Fin 304 from ⟨u%304,Nat.mod_lt _ (by decide)⟩)).2.2.1
  have h76 : (u%304)%76=u%76 :=
    Nat.mod_mod_of_dvd u (show 76∣304 from ⟨4,rfl⟩)
  have h2 : (u%304)%2=u%2 :=
    Nat.mod_mod_of_dvd u (show 2∣304 from ⟨152,rfl⟩)
  simpa only [phase,Nat.mod_mod,h76,h2] using hs

/-- One complete actual edge gives the local parity update at an
interior source coefficient. The target index subtracts the ORIGINAL
target-left crop. Both carries are actual scans of this SAME Q. -/
theorem right_cap_interior_step (u j : Nat) (Q Z : List Nat)
    (h : Accept (rightFrameAt u) Q Z)
    (hpos : 0<j) (hsource : j<Q.length)
    (hleft : (rightFrameAt u).targetLeft.length<=j)
    (htarget : j-(rightFrameAt u).targetLeft.length<Z.length) :
    Z.getD (j-(rightFrameAt u).targetLeft.length) 0=
      if u%2=0 then
        (cell Q j+lowAt Q (rightFrameAt u).lowIn j)%10+
        (cell Q (j-1)+highAt Q (rightFrameAt u).highIn j)%10
      else
        (cell Q j+lowAt Q (rightFrameAt u).lowIn j)%10+
        (cell Q j+highAt Q (rightFrameAt u).highIn (j+1))%10 := by
  let F := rightFrameAt u
  let L := if exitCarry Q F.lowIn=0 then F.lowHead0 else F.lowHead1
  let R := if exitCarry Q F.lowIn=0 then F.highRight0 else F.highRight1
  have hi : F.targetLeft.length+(j-F.targetLeft.length)=j := by
    dsimp only [F]
    omega
  have ht := middle_get F.targetLeft Z F.targetRight
    (j-F.targetLeft.length) htarget
  rw [hi] at ht
  have hout : (frameWindow F Q).getD j 0=
      Z.getD (j-F.targetLeft.length) 0 :=
    (congrArg (fun W : List Nat => W.getD j 0) h.2.2.1).trans ht
  by_cases he : u%2=0
  · have hh : F.highLeft0=[highA u] ∧ F.highLeft1=[highA u] := by
      constructor <;>
        simp only [F,rightFrameAt,PeriodicCapGluing.rightFrame,
          high_prefix_length,he,Nat.sub_zero,
          List.replicate_succ,List.replicate_zero]
    have hw : frameWindow F Q=window Q F.lowIn F.highIn L [highA u] R := by
      simp only [frameWindow,hh.1,hh.2,ite_self,L,R]
    have hs := window_even_cell Q L R F.lowIn F.highIn (highA u) (j-1)
      (by omega)
    have hj : j-1+1=j := by omega
    rw [hj] at hs
    have heq := hout.symm.trans
      ((congrArg (fun W : List Nat => W.getD j 0) hw).trans hs)
    simpa only [he,ite_true,F] using heq
  · have ho : u%2=1 := by omega
    have hh : F.highLeft0=[] ∧ F.highLeft1=[] := by
      constructor <;>
        simp only [F,rightFrameAt,PeriodicCapGluing.rightFrame,
          high_prefix_length,ho,Nat.sub_self,List.replicate_zero]
    have hw : frameWindow F Q=window Q F.lowIn F.highIn L [] R := by
      simp only [frameWindow,hh.1,hh.2,ite_self,L,R]
    have hs := window_odd_cell Q L R F.lowIn F.highIn j hsource
    have heq := hout.symm.trans
      ((congrArg (fun W : List Nat => W.getD j 0) hw).trans hs)
    simpa only [he,ite_false,F] using heq

def fullRow (k : Nat) (R : Nat → List Nat) (u : Nat) : List Nat :=
  word u++periodicRow (304*k) R u

def column (k : Nat) (R : Nat → List Nat) (t : Nat)
    (s : Nat → Nat) (i d : Nat) : Nat :=
  cell (fullRow k R (t+i)) (s i-d)

def lowColumn (k : Nat) (R : Nat → List Nat) (t : Nat)
    (s : Nat → Nat) (i d : Nat) : Nat :=
  lowAt (fullRow k R (t+i)) (rightFrameAt (t+i)).lowIn (s i-d)

def highColumn (k : Nat) (R : Nat → List Nat) (t : Nat)
    (s : Nat → Nat) (i d : Nat) : Nat :=
  highAt (fullRow k R (t+i)) (rightFrameAt (t+i)).highIn (s i-d)

/-- Exact five-part local stencil required by the existing D13
EightEight Rules consumer. Only the SAME complete E8 return is supplied.
The ten finite rows follow the actual crop and remain inside the row.
The last row is a target, never a newly assumed outgoing source law. -/
theorem returning_local_stencil (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t : Nat) (heven : t%2=0) (s : Nat → Nat)
    (hmargin : ∀ i, i<=9 → 5<=s i ∧ s i<(fullRow k R (t+i)).length)
    (hcrop : ∀ i, i<=8 →
      s (i+1)+(rightFrameAt (t+i)).targetLeft.length=s i) :
    (∀ i, i<=8 → ∀ d,
      column k R t s i d<=18 ∧ lowColumn k R t s i d<=1 ∧
        highColumn k R t s i d<=1) ∧
    (∀ i, i<=8 → ∀ d, 1<=d → d<=3 →
      lowColumn k R t s i d=
        (column k R t s i (d+1)+lowColumn k R t s i (d+1))/10) ∧
    (∀ i, i<=8 → ∀ d, 1<=d → d<=4 →
      highColumn k R t s i d=
        (column k R t s i d+highColumn k R t s i (d-1))/10) ∧
    (∀ i, i<=8 → i%2=0 → ∀ d, 1<=d → d<=4 →
      column k R t s (i+1) d=
        (column k R t s i d+lowColumn k R t s i d)%10+
        (column k R t s i (d+1)+highColumn k R t s i d)%10) ∧
    (∀ i, i<=7 → i%2=1 → ∀ d, 1<=d → d<=4 →
      column k R t s (i+1) d=
        (column k R t s i d+lowColumn k R t s i d)%10+
        (column k R t s i d+highColumn k R t s i (d-1))%10) := by
  have hedge (i : Nat) :
      Accept (rightFrameAt (t+i)) (fullRow k R (t+i))
        (fullRow k R (t+i+1)) :=
    existingLocalColumnEdge k R hk h (t+i)
  have hlo (i : Nat) : (rightFrameAt (t+i)).lowIn<=1 :=
    low_in_le (t+i)
  have hhi (i : Nat) : (rightFrameAt (t+i)).highIn<=1 :=
    (table_shape ((t+i)%76) (Nat.mod_lt _ (by decide))).highIn
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi d
    exact ⟨cell_bound _ (hedge i).1 _,
      low_bound _ (hedge i).1 _ _ (hlo i),
      high_bound _ (hedge i).1 _ _ (hhi i)⟩
  · intro i hi d hd hd3
    have hm := hmargin i (by omega)
    have hn : s i-(d+1)+1=s i-d := by omega
    have hs := low_succ (fullRow k R (t+i))
      (rightFrameAt (t+i)).lowIn (s i-(d+1)) (by omega)
    rw [hn] at hs
    exact hs
  · intro i hi d hd hd4
    have hm := hmargin i (by omega)
    have hn : s i-d+1=s i-(d-1) := by omega
    have hs := high_succ (fullRow k R (t+i))
      (rightFrameAt (t+i)).highIn (s i-d) (by omega)
    rw [hn] at hs
    exact hs
  · intro i hi hp d hd hd4
    have hm := hmargin i (by omega)
    have hn := hmargin (i+1) (by omega)
    have hc := hcrop i hi
    have hindex : s i-d-(rightFrameAt (t+i)).targetLeft.length=s (i+1)-d := by
      omega
    have hbefore : s i-d-1=s i-(d+1) := by omega
    have hs := right_cap_interior_step (t+i) (s i-d)
      (fullRow k R (t+i)) (fullRow k R (t+i+1)) (hedge i)
      (by omega) (by omega) (by omega) (by
        rw [hindex]
        simpa only [Nat.add_assoc] using
          (show s (i+1)-d<(fullRow k R (t+(i+1))).length from by omega))
    have ht : (t+i)%2=0 := by omega
    simpa only [column,lowColumn,highColumn,cell,ht,ite_true,hindex,
      hbefore,Nat.add_assoc] using hs
  · intro i hi hp d hd hd4
    have hm := hmargin i (by omega)
    have hn := hmargin (i+1) (by omega)
    have hc := hcrop i (by omega)
    have hindex : s i-d-(rightFrameAt (t+i)).targetLeft.length=s (i+1)-d := by
      omega
    have hafter : s i-d+1=s i-(d-1) := by omega
    have hs := right_cap_interior_step (t+i) (s i-d)
      (fullRow k R (t+i)) (fullRow k R (t+i+1)) (hedge i)
      (by omega) (by omega) (by omega) (by
        rw [hindex]
        simpa only [Nat.add_assoc] using
          (show s (i+1)-d<(fullRow k R (t+(i+1))).length from by omega))
    have ht : (t+i)%2≠0 := by omega
    simpa only [column,lowColumn,highColumn,cell,ht,ite_false,hindex,
      hafter,Nat.add_assoc] using hs

#print axioms right_cap_interior_step
#print axioms returning_local_stencil
end NeutralNineCap.EightBulkLocalColumns
