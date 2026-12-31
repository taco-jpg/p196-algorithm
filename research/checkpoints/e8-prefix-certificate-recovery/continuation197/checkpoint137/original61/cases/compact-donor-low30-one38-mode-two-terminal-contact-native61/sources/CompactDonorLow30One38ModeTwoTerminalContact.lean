import CompactDonorLow30One38ModeTwoTerminalPrefix
import Lean.PrivateName

/-! The actual finite terminal cap selects one of the three seventh-column
contacts. No independent validity premise is imposed on the final profile. -/
namespace Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalContact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38ModeTwoSixthContact
open Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "terminalPrefixValid" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `CompactDonorLow30One38ModeTwoTerminalPrefix
    `Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalPrefix.joined_terminal_valid))

private theorem left_seventh_data
    (u34 v34 v35 v36 : Port) (c34 c35 c36 c37 : Nat)
    (lu34 : u34.lo=1) (du34 : u34.delay=2+u34.hi)
    (n34 : Step 2 u34 c34 c35 v34)
    (n35 : Step 3 (⟨0,1,0⟩ : Port) c35 c36 v35)
    (n36 : Step 0 (⟨0,1,9⟩ : Port) c36 c37 v36)
    (bv34 : v34.hi≤1) (bv35 : v35.hi≤1) (bv36 : v36.hi≤1) :
    v35=(⟨0,1,0⟩ : Port) ∧
    v36.lo=0 ∧ v36.hi=1 ∧ v36.delay=c37 := by
  have bu34:=n34.1.2.1
  have high34:=n34.2.2.2.2.1
  have high35:=n35.2.2.2.2.1
  have high36:=n36.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu34]
    at n34 n35 n36
  have ec36 : c36=9 := by omega
  have upper35 : c35≤12 := by omega
  have ec35 : c35=9 := by omega
  exact ⟨lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
    by omega,by omega,by omega⟩

private theorem right_seventh_modes
    (k : Nat) (u38 u40 v37 v38 v39 v40 : Port)
    (c37 c38 c39 c40 c41 : Nat)
    (rk : k=9 ∨ k=11 ∨ k=12 ∨ k=13)
    (lu38 : u38.lo=1) (du38 : u38.delay=3+u38.hi)
    (lu40 : u40.lo=1) (du40 : u40.delay+u40.hi+3=k)
    (n37 : Step 1 (⟨1,0,0⟩ : Port) c37 c38 v37)
    (n38 : Step 2 u38 c38 c39 v38)
    (n39 : Step 3 (⟨0,1,0⟩ : Port) c39 c40 v39)
    (n40 : Step 0 u40 c40 c41 v40)
    (bv37 : v37.hi≤1) (bv38 : v38.hi≤1)
    (bv39 : v39.hi≤1) (bv40 : v40.hi≤1) :
    (k=9 ∧ u38.hi=0 ∧ c37=3 ∧ c38=8 ∧ c39=12 ∧ c40=5 ∧
      v37=(⟨0,1,0⟩ : Port) ∧ v38.lo=0 ∧ v38.delay=8+v38.hi ∧
      v39=(⟨1,1,0⟩ : Port) ∧ u40=(⟨1,0,6⟩ : Port)) ∨
    (k=9 ∧ u38.hi=1 ∧ c37=8 ∧ c38=17 ∧ c39=12 ∧ c40=5 ∧
      v37=(⟨0,0,0⟩ : Port) ∧ v38.lo=1 ∧ v38.delay=7+v38.hi ∧
      v39=(⟨1,1,0⟩ : Port) ∧ u40=(⟨1,0,6⟩ : Port)) ∨
    (k=11 ∧ u38.hi=1 ∧ c37=8 ∧ c38=18 ∧ c39=13 ∧ c40=7 ∧
      v37=(⟨0,1,0⟩ : Port) ∧ v38.lo=1 ∧ v38.delay=8+v38.hi ∧
      v39=(⟨1,1,0⟩ : Port) ∧ u40=(⟨1,0,8⟩ : Port)) := by
  have bu38:=n38.1.2.1
  have bu40:=n40.1.2.1
  have high37:=n37.2.2.2.2.1
  have high38:=n38.2.2.2.2.1
  have high39:=n39.2.2.2.2.1
  have high40:=n40.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu38,lu40]
    at n37 n38 n39 n40
  have upper39 : c39≤13 := by omega
  have lower39 : 9≤c39 := by omega
  have upper40 : c40≤9 := by omega
  have ne40 : c40≠9 := by omega
  have zero40 : u40.hi=0 := by omega
  have ek : k=c40+4 := by omega
  have lower39' : 10≤c39 := by omega
  have upper40' : c40≤7 := by omega
  have rk' : k=9 ∨ k=11 := by omega
  have bit38 : u38.hi=0 ∨ u38.hi=1 := by omega
  rcases rk' with h9 | h11
  · have ec40 : c40=5 := by omega
    have ec39 : c39=12 := by omega
    have ev39 : v39=(⟨1,1,0⟩ : Port) :=
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega)
    have eu40 : u40=(⟨1,0,6⟩ : Port) :=
      lowThirtyPortEq _ 1 0 6 lu40 zero40 (by omega)
    rcases bit38 with h0 | h1
    · have ec38 : c38=8 := by omega
      have ec37 : c37=3 := by omega
      exact Or.inl ⟨h9,h0,ec37,ec38,ec39,ec40,
        lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
        by omega,by omega,ev39,eu40⟩
    · have ec38 : c38=17 := by omega
      have ec37 : c37=8 := by omega
      exact Or.inr (Or.inl ⟨h9,h1,ec37,ec38,ec39,ec40,
        lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega),
        by omega,by omega,ev39,eu40⟩)
  · have ec40 : c40=7 := by omega
    have ec39 : c39=13 := by omega
    have one38 : u38.hi=1 := by omega
    have ec38 : c38=18 := by omega
    have ec37 : c37=8 := by omega
    exact Or.inr (Or.inr ⟨h11,one38,ec37,ec38,ec39,ec40,
      lowThirtyPortEq _ 0 1 0 (by omega) (by omega) (by omega),
      by omega,by omega,
      lowThirtyPortEq _ 1 1 0 (by omega) (by omega) (by omega),
      lowThirtyPortEq _ 1 0 8 lu40 zero40 (by omega)⟩)

private theorem no_010_018_step_pair
    (w35 w36 : Port) (d35 d36 d37 : Nat)
    (h35 : Step 3 (⟨0,1,0⟩ : Port) d35 d36 w35)
    (h36 : Step 0 (⟨0,1,8⟩ : Port) d36 d37 w36)
    (bw35 : w35.hi≤1) (bw36 : w36.hi≤1) : False := by
  have high35:=h35.2.2.2.2.1
  have high36:=h36.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h35 h36
  have ed36 : d36=18 := by omega
  omega

private theorem no_010_018_terminal_cap
    (E : Time → Fin 2) (cs : List Column) (p : Profile) (j : Epoch)
    (e35 : p (at80 j 35)=(⟨0,1,0⟩ : Port))
    (e36 : p (at80 j 36)=(⟨0,1,8⟩ : Port))
    (htail : Joined cs p (fun i => portFamily i.val (E i))) : False := by
  cases cs with
  | nil =>
      have hp : p=(fun i => portFamily i.val (E i)) := htail
      have hh : (p (at80 j 36)).hi=1 := congrArg Port.hi e36
      rw [hp] at hh
      have val36 : (36 : Fin 80).val=36 := by
        change (36 : Nat)%80=36
        decide +kernel
      change (portFamily (80*j.val+(36 : Fin 80).val) (E (at80 j 36))).hi=1 at hh
      rw [val36] at hh
      have hj:=j.isLt
      have casesj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
      rcases casesj with h | h | h <;> simp [portFamily,h] at hh
  | cons d ds =>
      obtain ⟨w,hw,ht⟩ := htail
      have hv := terminalPrefixValid E ds w ht
      have phase35 : ((35 : Fin 80).val%4)=3 := by
        change (35 : Nat)%4=3
        decide +kernel
      have phase36 : ((36 : Fin 80).val%4)=0 := by
        change (36 : Nat)%4=0
        decide +kernel
      have n35 : Step 3 (⟨0,1,0⟩ : Port) (d (at80 j 35))
          (d (at80 j 36)) (w (at80 j 35)) := by
        simpa only [phase35,e35] using
          (lowThirtyLinkAt p w d hw j (35 : Fin 80) (36 : Fin 80) (by rfl))
      have n36 : Step 0 (⟨0,1,8⟩ : Port) (d (at80 j 36))
          (d (at80 j 37)) (w (at80 j 36)) := by
        simpa only [phase36,e36] using
          (lowThirtyLinkAt p w d hw j (36 : Fin 80) (37 : Fin 80) (by rfl))
      exact no_010_018_step_pair
        (w (at80 j 35)) (w (at80 j 36))
        (d (at80 j 35)) (d (at80 j 36)) (d (at80 j 37))
        n35 n36 (hv (at80 j 35)).2.1 (hv (at80 j 36)).2.1

theorem b_one_mode_two_zero50_terminal_cap_contact
    (B : Branches) (p q r s t u v : Profile) (x y z a b c : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p x q) (hthird : Link q y r)
    (hfourth : Link r z s) (hfifth : Link s a t)
    (hsixth : Link t b u) (hseventh : Link u c v)
    (j : Epoch) (hB : B j=1)
    (h30 : (p (at80 j ⟨30,by omega⟩)).hi=0)
    (h34 : (p (at80 j ⟨34,by omega⟩)).hi=0)
    (h36 : (p (at80 j ⟨36,by omega⟩)).hi=0)
    (h38 : (p (at80 j ⟨38,by omega⟩)).hi=1)
    (hmode : a (at80 j ⟨38,by omega⟩)=2)
    (hzero : (p (at80 j 50)).hi=0)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    a (at80 j 45)=8 ∧ (t (at80 j 44)).hi=1 ∧
    b (at80 j 41)=9 ∧
    u (at80 j 38)=(⟨1,0,3⟩ : Port) ∧
    u (at80 j 40)=(⟨1,0,6⟩ : Port) ∧
    u (at80 j 41)=(⟨0,1,0⟩ : Port) ∧
    u (at80 j 42)=(⟨0,0,9⟩ : Port) ∧
    u (at80 j 43)=(⟨1,1,0⟩ : Port) ∧
    v (at80 j 35)=(⟨0,1,0⟩ : Port) ∧
    v (at80 j 36)=(⟨0,1,3⟩ : Port) ∧
    v (at80 j 37)=(⟨0,1,0⟩ : Port) ∧
    (v (at80 j 38)).lo=0 ∧
    (v (at80 j 38)).delay=8+(v (at80 j 38)).hi ∧
    v (at80 j 39)=(⟨1,1,0⟩ : Port) ∧
    c (at80 j 37)=3 ∧ c (at80 j 38)=8 ∧
    c (at80 j 39)=12 ∧ c (at80 j 40)=5 := by
  have hu : ∀ i : Time, Valid i.val (u i) := fun i => (hseventh i).1
  have hv := terminalPrefixValid E cs v htail
  obtain ⟨_,_,_,lu34,du34,eu35,eu36,eu37,lu38,du38⟩ :=
    b_one_mode_two_zero50_terminal_cap_prefix B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero E cs htail
  obtain ⟨_,_,_,eu39,lu40,du40,lu42,du42,_,modes⟩ :=
    b_one_mode_two_zero50_sixth_contact B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hzero
  have range41 : b (at80 j 41)=9 ∨ b (at80 j 41)=11 ∨
      b (at80 j 41)=12 ∨ b (at80 j 41)=13 := by
    rcases modes with m1 | m2 | m3 | m4 | m5 | m6 | m7
    · have h:=m1.2.2.1
      omega
    · have h:=m2.2.2.1
      omega
    · have h:=m3.2.2.1
      omega
    · have h:=m4.2.2.1
      omega
    · have h:=m5.2.2.1
      omega
    · have h:=m6.2.2.1
      omega
    · have h:=m7.2.2.1
      omega
  have phase34 : ((34 : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : ((35 : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase36 : ((36 : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : ((37 : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : ((38 : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((39 : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : ((40 : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have n34 : Step 2 (u (at80 j 34)) (c (at80 j 34))
      (c (at80 j 35)) (v (at80 j 34)) := by
    simpa only [phase34] using
      (lowThirtyLinkAt u v c hseventh j (34 : Fin 80) (35 : Fin 80) (by rfl))
  have n35 : Step 3 (⟨0,1,0⟩ : Port) (c (at80 j 35))
      (c (at80 j 36)) (v (at80 j 35)) := by
    simpa only [phase35,eu35] using
      (lowThirtyLinkAt u v c hseventh j (35 : Fin 80) (36 : Fin 80) (by rfl))
  have n36 : Step 0 (⟨0,1,9⟩ : Port) (c (at80 j 36))
      (c (at80 j 37)) (v (at80 j 36)) := by
    simpa only [phase36,eu36] using
      (lowThirtyLinkAt u v c hseventh j (36 : Fin 80) (37 : Fin 80) (by rfl))
  have n37 : Step 1 (⟨1,0,0⟩ : Port) (c (at80 j 37))
      (c (at80 j 38)) (v (at80 j 37)) := by
    simpa only [phase37,eu37] using
      (lowThirtyLinkAt u v c hseventh j (37 : Fin 80) (38 : Fin 80) (by rfl))
  have n38 : Step 2 (u (at80 j 38)) (c (at80 j 38))
      (c (at80 j 39)) (v (at80 j 38)) := by
    simpa only [phase38] using
      (lowThirtyLinkAt u v c hseventh j (38 : Fin 80) (39 : Fin 80) (by rfl))
  have n39 : Step 3 (⟨0,1,0⟩ : Port) (c (at80 j 39))
      (c (at80 j 40)) (v (at80 j 39)) := by
    simpa only [phase39,eu39] using
      (lowThirtyLinkAt u v c hseventh j (39 : Fin 80) (40 : Fin 80) (by rfl))
  have n40 : Step 0 (u (at80 j 40)) (c (at80 j 40))
      (c (at80 j 41)) (v (at80 j 40)) := by
    simpa only [phase40] using
      (lowThirtyLinkAt u v c hseventh j (40 : Fin 80) (41 : Fin 80) (by rfl))
  obtain ⟨ev35,lv36,hv36,dv36⟩ := left_seventh_data
    (u (at80 j 34)) (v (at80 j 34)) (v (at80 j 35)) (v (at80 j 36))
    (c (at80 j 34)) (c (at80 j 35)) (c (at80 j 36)) (c (at80 j 37))
    lu34 du34 n34 n35 n36
    (hv (at80 j 34)).2.1 (hv (at80 j 35)).2.1 (hv (at80 j 36)).2.1
  have right := right_seventh_modes
    (b (at80 j 41)) (u (at80 j 38)) (u (at80 j 40))
    (v (at80 j 37)) (v (at80 j 38)) (v (at80 j 39)) (v (at80 j 40))
    (c (at80 j 37)) (c (at80 j 38)) (c (at80 j 39))
    (c (at80 j 40)) (c (at80 j 41))
    range41 lu38 du38 lu40 du40 n37 n38 n39 n40
    (hv (at80 j 37)).2.1 (hv (at80 j 38)).2.1
    (hv (at80 j 39)).2.1 (hv (at80 j 40)).2.1
  rcases right with good | bad | bad
  · obtain ⟨eb41,zero38,ec37,ec38,ec39,ec40,ev37,lv38,dv38,ev39,eu40⟩ := good
    have chosen : a (at80 j 45)=8 ∧ (t (at80 j 44)).hi=1 ∧
        b (at80 j 42)=9 ∧ u (at80 j 41)=(⟨0,1,0⟩ : Port) ∧
        u (at80 j 43)=(⟨1,1,0⟩ : Port) := by
      rcases modes with m1 | m2 | m3 | m4 | m5 | m6 | m7
      · have h:=m1.2.2.1
        omega
      · have h:=m2.2.2.1
        omega
      · have h:=m3.2.2.1
        omega
      · have h:=m4.2.2.1
        omega
      · have h:=m5.2.2.1
        omega
      · have h:=m6.2.2.1
        omega
      · obtain ⟨ea,eN,_,eb42,_,_,eu41,eu43⟩ := m7
        exact ⟨ea,eN,eb42,eu41,eu43⟩
    obtain ⟨ea45,ht44,eb42,eu41,eu43⟩ := chosen
    have eu38 : u (at80 j 38)=(⟨1,0,3⟩ : Port) :=
      lowThirtyPortEq _ 1 0 3 lu38 zero38 (by omega)
    have upper42 := (hu (at80 j 42)).2.2.1
    have eu42 : u (at80 j 42)=(⟨0,0,9⟩ : Port) :=
      lowThirtyPortEq _ 0 0 9 lu42 (by omega) (by omega)
    have ev36 : v (at80 j 36)=(⟨0,1,3⟩ : Port) :=
      lowThirtyPortEq _ 0 1 3 lv36 hv36 (by omega)
    exact ⟨ea45,ht44,eb41,eu38,eu40,eu41,eu42,eu43,
      ev35,ev36,ev37,lv38,dv38,ev39,ec37,ec38,ec39,ec40⟩
  · obtain ⟨_,_,ec37,_,_,_,_,_,_,_,_⟩ := bad
    have ev36 : v (at80 j 36)=(⟨0,1,8⟩ : Port) :=
      lowThirtyPortEq _ 0 1 8 lv36 hv36 (by omega)
    exact False.elim (no_010_018_terminal_cap E cs v j ev35 ev36 htail)
  · obtain ⟨_,_,ec37,_,_,_,_,_,_,_,_⟩ := bad
    have ev36 : v (at80 j 36)=(⟨0,1,8⟩ : Port) :=
      lowThirtyPortEq _ 0 1 8 lv36 hv36 (by omega)
    exact False.elim (no_010_018_terminal_cap E cs v j ev35 ev36 htail)

#print axioms b_one_mode_two_zero50_terminal_cap_contact
end Rec0Rotation.CompactDonorLow30One38ModeTwoTerminalContact
