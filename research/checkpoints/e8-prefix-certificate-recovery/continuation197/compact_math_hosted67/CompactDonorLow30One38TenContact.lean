import CompactDonorPersistentNinePair
import Lean.PrivateName

/-! The actual z41=10 arm of the remaining C1 modes.
The same seven Links retain every intermediate profile and column.
The coefficient9 branch is kept, and no validity premise is added
for the final profile. -/
namespace Rec0Rotation.CompactDonorLow30One38TenContact
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38
open Rec0Rotation.CompactDonorLow30One38Middle
open Rec0Rotation.CompactDonorLow30One38OtherModes
open Rec0Rotation.CompactDonorPersistentNinePair
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem sixth_left
    (u34 u35 u36 : Port) (b34 b35 b36 b37 : Nat)
    (f34 : Step 2 (⟨0,1,0⟩ : Port) b34 b35 u34)
    (f35 : Step 3 (⟨1,0,0⟩ : Port) b35 b36 u35)
    (f36 : Step 0 (⟨0,1,7⟩ : Port) b36 b37 u36)
    (h34 : u34.hi≤1) (h35 : u35.hi≤1) (h36 : u36.hi≤1) :
    b34=18 ∧ b35=8 ∧ b36=17 ∧
    u34.lo=1 ∧ u34.delay=8+u34.hi ∧
    u35=(⟨0,0,0⟩ : Port) ∧
    u36.lo=1 ∧ u36.delay+u36.hi+7=b37 := by
  have g36:=f36
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g36
  have eb36 : b36=17 := by omega
  have lu36 : u36.lo=1 := by omega
  have du36 : u36.delay+u36.hi+7=b37 := by omega
  clear g36
  have g35:=f35
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g35
  have upper35 : b35≤9 := by omega
  have eb35 : b35=8 := by
    by_cases hnine : b35=9
    · omega
    · omega
  have eu35 : u35=(⟨0,0,0⟩ : Port) :=
    lowThirtyPortEq _ 0 0 0 (by omega) (by omega) (by omega)
  clear g35
  have g34:=f34
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g34
  have eb34 : b34=18 := by omega
  exact ⟨eb34,eb35,eb36,by omega,by omega,eu35,lu36,du36⟩

private theorem seventh_left
    (u34 v34 v35 : Port) (c34 c35 c36 : Nat)
    (lu34 : u34.lo=1) (du34 : u34.delay=8+u34.hi)
    (g34 : Step 2 u34 c34 c35 v34)
    (g35 : Step 3 (⟨0,0,0⟩ : Port) c35 c36 v35)
    (hnot : c36≠18) :
    u34=(⟨1,0,8⟩ : Port) ∧
    v34=(⟨1,0,9⟩ : Port) ∧
    v35.lo=0 ∧ v35.delay=0 ∧ v35.hi≤1 ∧
    c34=9 ∧ c35=8 ∧ c36=16+v35.hi := by
  have hu34:=g34.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lu34,du34]
    at g34 g35
  have upper35 : c35≤9 := by omega
  have zero34 : u34.hi=0 := by
    by_cases hz : u34.hi=0
    · exact hz
    · have ho : u34.hi=1 := by omega
      have ec35 : c35=9 := by omega
      have ec36 : c36=18 := by omega
      exact False.elim (hnot ec36)
  have upper34 : c34≤9 := by omega
  have ec34 : c34=9 := by
    by_cases hn : c34=9
    · exact hn
    · have ec35 : c35=9 := by omega
      have ec36 : c36=18 := by omega
      exact False.elim (hnot ec36)
  have ec35 : c35=8 := by omega
  exact ⟨lowThirtyPortEq _ 1 0 8 lu34 zero34 (by omega),
    lowThirtyPortEq _ 1 0 9 (by omega) (by omega) (by omega),
    by omega,by omega,by omega,ec34,ec35,by omega⟩

private theorem sixth_right
    (k : Nat) (hk : k≤1)
    (t38 t40 t41 u37 u38 u39 u40 : Port)
    (b37 b38 b39 b40 b41 a41 a42 : Nat)
    (eb37 : b37=16+k)
    (lt38 : t38.lo=0) (dt38 : t38.delay=6+t38.hi)
    (f37 : Step 1 (⟨1,1,0⟩ : Port) b37 b38 u37)
    (f38 : Step 2 t38 b38 b39 u38)
    (f39 : Step 3 (⟨0,1,0⟩ : Port) b39 b40 u39)
    (f40 : Step 0 t40 b40 b41 u40)
    (e40 : Step 0 (⟨0,1,8⟩ : Port) 18 a41 t40)
    (e41 : Step 1 (⟨1,0,0⟩ : Port) a41 a42 t41)
    (h37 : u37.hi≤1) (h38 : u38.hi≤1)
    (h39 : u39.hi≤1) (h40 : u40.hi≤1) :
    k=0 ∧ t38=(⟨0,1,7⟩ : Port) ∧
    t40=(⟨1,0,1⟩ : Port) ∧ t41=(⟨1,0,0⟩ : Port) ∧
    u37=(⟨1,0,0⟩ : Port) ∧ u39=(⟨1,0,0⟩ : Port) ∧
    b38=13 ∧ b39=10 ∧ b40=0 ∧ a41=9 ∧ a42=9 := by
  have g37:=f37
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g37
  have eb38 : b38=13+2*k+u37.hi := by omega
  have lu37 : u37.lo=1 := by omega
  have du37 : u37.delay=0 := by omega
  clear g37
  have bounds38 : 13≤b38 ∧ b38≤16 := by omega
  have g38:=f38
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,lt38,dt38] at g38
  have one38 : t38.hi=1 := by omega
  have eb39 : b39=10+2*k+u37.hi := by omega
  clear g38
  have bounds39 : 10≤b39 ∧ b39≤13 := by omega
  have g39:=f39
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at g39
  have eb40 : b40=4*k+2*u37.hi+u39.hi := by omega
  have lu39 : u39.lo=1 := by omega
  have du39 : u39.delay=0 := by omega
  clear g39
  have upper40 : b40≤7 := by omega
  have ge40:=e40
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at ge40
  have low40 : t40.lo=1 := by omega
  have boundT40:=f40.1.2.1
  have charge40 : a41=8+t40.hi+t40.delay := by omega
  clear ge40
  have g40:=f40
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,low40] at g40
  have zero40 : t40.hi=0 := by omega
  have delay40 : t40.delay=b40+1 := by omega
  clear g40
  have ea41 : a41=9+4*k+2*u37.hi+u39.hi := by omega
  have ge41:=e41
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at ge41
  have upper41 : a41≤9 := by omega
  have zeroK : k=0 := by omega
  have zero37 : u37.hi=0 := by omega
  have zero39 : u39.hi=0 := by omega
  have eb40zero : b40=0 := by omega
  have ea41nine : a41=9 := by omega
  exact ⟨zeroK,
    lowThirtyPortEq _ 0 1 7 lt38 one38 (by omega),
    lowThirtyPortEq _ 1 0 1 low40 zero40 (by omega),
    lowThirtyPortEq _ 1 0 0 (by omega) (by omega) (by omega),
    lowThirtyPortEq _ 1 0 0 lu37 zero37 du37,
    lowThirtyPortEq _ 1 0 0 lu39 zero39 du39,
    by omega,by omega,eb40zero,ea41nine,by omega⟩

private theorem moving_large
    (d : Nat) (hd : 8≤d ∧ d≤9) (u v : Port) (y : Nat)
    (hlo : u.lo=1) (h : Step 0 u (9+d) y v) :
    u=(⟨1,1,d⟩ : Port) := by
  have hu:=h.1.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance,hlo] at h
  exact lowThirtyPortEq _ 1 1 d hlo (by omega) (by omega)

private theorem local_contact
    (t38 t40 t41 u34 u35 u36 u37 u38 u39 u40 v34 v35 v36 : Port)
    (a41 a42 b34 b35 b36 b37 b38 b39 b40 b41 c34 c35 c36 c37 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=6+t38.hi)
    (f34 : Step 2 (⟨0,1,0⟩ : Port) b34 b35 u34)
    (f35 : Step 3 (⟨1,0,0⟩ : Port) b35 b36 u35)
    (f36 : Step 0 (⟨0,1,7⟩ : Port) b36 b37 u36)
    (f37 : Step 1 (⟨1,1,0⟩ : Port) b37 b38 u37)
    (f38 : Step 2 t38 b38 b39 u38)
    (f39 : Step 3 (⟨0,1,0⟩ : Port) b39 b40 u39)
    (f40 : Step 0 t40 b40 b41 u40)
    (e40 : Step 0 (⟨0,1,8⟩ : Port) 18 a41 t40)
    (e41 : Step 1 (⟨1,0,0⟩ : Port) a41 a42 t41)
    (g34 : Step 2 u34 c34 c35 v34)
    (g35 : Step 3 u35 c35 c36 v35)
    (g36 : Step 0 u36 c36 c37 v36)
    (h37 : u37.hi≤1) (h38 : u38.hi≤1)
    (h39 : u39.hi≤1) (h40 : u40.hi≤1) :
    (v34=(⟨1,0,9⟩ : Port) ∧ v35=(⟨0,0,0⟩ : Port)) ∨
    (t38=(⟨0,1,7⟩ : Port) ∧ t40=(⟨1,0,1⟩ : Port) ∧
     t41=(⟨1,0,0⟩ : Port) ∧
     u34=(⟨1,0,8⟩ : Port) ∧ u35=(⟨0,0,0⟩ : Port) ∧
     u36=(⟨1,1,8⟩ : Port) ∧ u37=(⟨1,0,0⟩ : Port) ∧
     u39=(⟨1,0,0⟩ : Port) ∧
     v34=(⟨1,0,9⟩ : Port) ∧ v35=(⟨0,1,0⟩ : Port) ∧
     a41=9 ∧ a42=9 ∧
     b34=18 ∧ b35=8 ∧ b36=17 ∧ b37=16 ∧
     b38=13 ∧ b39=10 ∧ b40=0 ∧
     c34=9 ∧ c35=8 ∧ c36=17) := by
  obtain ⟨eb34,eb35,eb36,lu34,du34,eu35,lu36,du36⟩ :=
    sixth_left u34 u35 u36 b34 b35 b36 b37 f34 f35 f36
      g34.1.2.1 g35.1.2.1 g36.1.2.1
  have hnot : c36≠18 := by
    intro he
    have g:=g36
    rw [he] at g
    have eu36 : u36=(⟨1,1,9⟩ : Port) :=
      moving_large 9 (by omega) u36 v36 c37 lu36 (by
        simpa only [show (9 : Nat)+9=18 from rfl] using g)
    have hh : u36.hi=1 := congrArg Port.hi eu36
    have hd : u36.delay=9 := congrArg Port.delay eu36
    have eb37 : b37=16+1 := by omega
    have impossible : (1 : Nat)=0 :=
      (sixth_right 1 (by omega) t38 t40 t41 u37 u38 u39 u40
        b37 b38 b39 b40 b41 a41 a42 eb37 lt38 dt38
        f37 f38 f39 f40 e40 e41 h37 h38 h39 h40).1
    omega
  rw [eu35] at g35
  obtain ⟨eu34,ev34,lv35,dv35,bv35,ec34,ec35,ec36⟩ :=
    seventh_left u34 v34 v35 c34 c35 c36 lu34 du34 g34 g35 hnot
  by_cases hz35 : v35.hi=0
  · exact Or.inl ⟨ev34,lowThirtyPortEq _ 0 0 0 lv35 hz35 dv35⟩
  · have ho35 : v35.hi=1 := by omega
    have ec36seventeen : c36=17 := by omega
    have g:=g36
    rw [ec36seventeen] at g
    have eu36 : u36=(⟨1,1,8⟩ : Port) :=
      moving_large 8 (by omega) u36 v36 c37 lu36 (by
        simpa only [show (9 : Nat)+8=17 from rfl] using g)
    have hh : u36.hi=1 := congrArg Port.hi eu36
    have hd : u36.delay=8 := congrArg Port.delay eu36
    have eb37 : b37=16+0 := by omega
    obtain ⟨_,et38,et40,et41,eu37,eu39,eb38,eb39,eb40,ea41,ea42⟩ :=
      sixth_right 0 (by omega) t38 t40 t41 u37 u38 u39 u40
        b37 b38 b39 b40 b41 a41 a42 eb37 lt38 dt38
        f37 f38 f39 f40 e40 e41 h37 h38 h39 h40
    exact Or.inr ⟨et38,et40,et41,eu34,eu35,eu36,eu37,eu39,
      ev34,lowThirtyPortEq _ 0 1 0 lv35 ho35 dv35,ea41,ea42,
      eb34,eb35,eb36,by omega,eb38,eb39,eb40,ec34,ec35,ec36seventeen⟩

structure TenContact (t u v : Profile) (a b c : Column) (j : Epoch) : Prop where
  t36 : t (at80 j ⟨36,by omega⟩)=(⟨0,1,7⟩ : Port)
  t38 : t (at80 j ⟨38,by omega⟩)=(⟨0,1,7⟩ : Port)
  t40 : t (at80 j ⟨40,by omega⟩)=(⟨1,0,1⟩ : Port)
  t41 : t (at80 j ⟨41,by omega⟩)=(⟨1,0,0⟩ : Port)
  u34 : u (at80 j ⟨34,by omega⟩)=(⟨1,0,8⟩ : Port)
  u35 : u (at80 j ⟨35,by omega⟩)=(⟨0,0,0⟩ : Port)
  u36 : u (at80 j ⟨36,by omega⟩)=(⟨1,1,8⟩ : Port)
  u37 : u (at80 j ⟨37,by omega⟩)=(⟨1,0,0⟩ : Port)
  u39 : u (at80 j ⟨39,by omega⟩)=(⟨1,0,0⟩ : Port)
  v34 : v (at80 j ⟨34,by omega⟩)=(⟨1,0,9⟩ : Port)
  v35 : v (at80 j ⟨35,by omega⟩)=(⟨0,1,0⟩ : Port)
  a41 : a (at80 j ⟨41,by omega⟩)=9
  a42 : a (at80 j ⟨42,by omega⟩)=9
  b34 : b (at80 j ⟨34,by omega⟩)=18
  b35 : b (at80 j ⟨35,by omega⟩)=8
  b36 : b (at80 j ⟨36,by omega⟩)=17
  b37 : b (at80 j ⟨37,by omega⟩)=16
  b38 : b (at80 j ⟨38,by omega⟩)=13
  b39 : b (at80 j ⟨39,by omega⟩)=10
  b40 : b (at80 j ⟨40,by omega⟩)=0
  c34 : c (at80 j ⟨34,by omega⟩)=9
  c35 : c (at80 j ⟨35,by omega⟩)=8
  c36 : c (at80 j ⟨36,by omega⟩)=17

theorem ten_high36_low41_pair_or_contact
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
    (hmode : a (at80 j ⟨38,by omega⟩)≠2)
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (ht36 : (t (at80 j ⟨36,by omega⟩)).hi=1)
    (hs41 : (s (at80 j ⟨41,by omega⟩)).hi=0) :
    NinePair v (at80 j ⟨34,by omega⟩) ∨ TenContact t u v a b c j := by
  obtain ⟨_,_,otherModes⟩ :=
    b_one_one38_other_modes_right B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode
  have selected :
      a (at80 j ⟨38,by omega⟩)=6 ∧
      (t (at80 j ⟨39,by omega⟩)).hi=1 ∧
      (s (at80 j ⟨41,by omega⟩)).lo=1 ∧
      (s (at80 j ⟨41,by omega⟩)).delay=0 := by
    rcases otherModes with nine | ten
    · have hnine:=nine.1
      omega
    · rcases ten with ⟨ha38,ht39,_,_,ls41,ds41,_,_,_,_,_,_,_,_⟩
      exact ⟨ha38,ht39,ls41,ds41⟩
  clear otherModes
  obtain ⟨ha38,ht39,ls41,ds41⟩:=selected
  have es41 : s (at80 j ⟨41,by omega⟩)=(⟨1,0,0⟩ : Port) :=
    lowThirtyPortEq _ 1 0 0 ls41 hs41 ds41
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,et34,et35,lt36,dt36⟩ :=
    b_one_one38_seven_links B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  obtain ⟨_,lt38,dt38,middleModes⟩ :=
    b_one_one38_middle_modes B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38
  have middle :
      a (at80 j ⟨37,by omega⟩)=12 ∧
      a (at80 j ⟨40,by omega⟩)=18 ∧
      s (at80 j ⟨40,by omega⟩)=(⟨0,1,8⟩ : Port) ∧
      t (at80 j ⟨37,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
      t (at80 j ⟨39,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    rcases middleModes with one | two | six
    · have h:=one.2.1
      omega
    · have h:=two.2.1
      omega
    · rcases six with ⟨ea37,_,_,ea40,es40,et37,lt39,dt39⟩
      refine ⟨ea37,by omega,?_,et37,lowThirtyPortEq _ 0 1 0 lt39 ht39 dt39⟩
      simpa only [ht39,show (7 : Nat)+1=8 from rfl] using es40
  clear middleModes
  obtain ⟨ea37,ea40,es40,et37,et39⟩:=middle
  rw [ha38] at dt38
  have et36 : t (at80 j ⟨36,by omega⟩)=(⟨0,1,7⟩ : Port) :=
    lowThirtyPortEq _ 0 1 7 lt36 ht36 (by omega)
  have phase34 : ((⟨34,by omega⟩ : Fin 80).val%4)=2 := by
    change (34 : Nat)%4=2
    decide +kernel
  have phase35 : ((⟨35,by omega⟩ : Fin 80).val%4)=3 := by
    change (35 : Nat)%4=3
    decide +kernel
  have phase36 : ((⟨36,by omega⟩ : Fin 80).val%4)=0 := by
    change (36 : Nat)%4=0
    decide +kernel
  have phase37 : ((⟨37,by omega⟩ : Fin 80).val%4)=1 := by
    change (37 : Nat)%4=1
    decide +kernel
  have phase38 : ((⟨38,by omega⟩ : Fin 80).val%4)=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : ((⟨39,by omega⟩ : Fin 80).val%4)=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : ((⟨40,by omega⟩ : Fin 80).val%4)=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : ((⟨41,by omega⟩ : Fin 80).val%4)=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have f34:=lowThirtyLinkAt _ _ _ hsixth j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at f34
  have f35:=lowThirtyLinkAt _ _ _ hsixth j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at f35
  have f36:=lowThirtyLinkAt _ _ _ hsixth j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at f36
  have f37:=lowThirtyLinkAt _ _ _ hsixth j ⟨37,by omega⟩ ⟨38,by omega⟩ (by rfl)
  simp only [phase37] at f37
  have f38:=lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl)
  simp only [phase38] at f38
  have f39:=lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl)
  simp only [phase39] at f39
  have f40:=lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at f40
  have e40:=lowThirtyLinkAt _ _ _ hfifth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl)
  simp only [phase40] at e40
  have e41:=lowThirtyLinkAt _ _ _ hfifth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl)
  simp only [phase41] at e41
  have g34:=lowThirtyLinkAt _ _ _ hseventh j ⟨34,by omega⟩ ⟨35,by omega⟩ (by rfl)
  simp only [phase34] at g34
  have g35:=lowThirtyLinkAt _ _ _ hseventh j ⟨35,by omega⟩ ⟨36,by omega⟩ (by rfl)
  simp only [phase35] at g35
  have g36:=lowThirtyLinkAt _ _ _ hseventh j ⟨36,by omega⟩ ⟨37,by omega⟩ (by rfl)
  simp only [phase36] at g36
  rw [et34] at f34
  rw [et35] at f35
  rw [et36] at f36
  rw [et37] at f37
  rw [et39] at f39
  rw [es40,ea40] at e40
  rw [es41] at e41
  have contact :=
    local_contact (lt38 := lt38) (dt38 := dt38)
      (f34 := f34) (f35 := f35) (f36 := f36)
      (f37 := f37) (f38 := f38) (f39 := f39) (f40 := f40)
      (e40 := e40) (e41 := e41)
      (g34 := g34) (g35 := g35) (g36 := g36)
      (h37 := (hseventh (at80 j ⟨37,by omega⟩)).1.2.1)
      (h38 := (hseventh (at80 j ⟨38,by omega⟩)).1.2.1)
      (h39 := (hseventh (at80 j ⟨39,by omega⟩)).1.2.1)
      (h40 := (hseventh (at80 j ⟨40,by omega⟩)).1.2.1)
  rcases contact with pair | remaining
  · have hj:=j.isLt
    have hnext : tick (at80 j ⟨34,by omega⟩)=at80 j ⟨35,by omega⟩ := by
      apply Fin.ext
      dsimp only [tick,at80]
      omega
    exact Or.inl ⟨pair.1,by simpa only [hnext] using pair.2⟩
  · rcases remaining with
      ⟨et38,et40,et41,eu34,eu35,eu36,eu37,eu39,ev34,ev35,
        ea41,ea42,eb34,eb35,eb36,eb37,eb38,eb39,eb40,ec34,ec35,ec36⟩
    exact Or.inr ⟨et36,et38,et40,et41,eu34,eu35,eu36,eu37,eu39,ev34,ev35,
      ea41,ea42,eb34,eb35,eb36,eb37,eb38,eb39,eb40,ec34,ec35,ec36⟩

theorem ten_terminal_cap_contact_or_carry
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
    (hmode : a (at80 j ⟨38,by omega⟩)≠2)
    (hz41 : z (at80 j ⟨41,by omega⟩)=10)
    (E : Time → Fin 2) (cs : List Column)
    (hcap : Joined cs v (fun i => portFamily i.val (E i))) :
    (t (at80 j ⟨36,by omega⟩)).hi=0 ∨
    (s (at80 j ⟨41,by omega⟩)).hi=1 ∨ TenContact t u v a b c j := by
  have bt36:=(hsixth (at80 j ⟨36,by omega⟩)).1.2.1
  have bs41:=(hfifth (at80 j ⟨41,by omega⟩)).1.2.1
  by_cases htzero : (t (at80 j ⟨36,by omega⟩)).hi=0
  · exact Or.inl htzero
  · have htone : (t (at80 j ⟨36,by omega⟩)).hi=1 := by omega
    by_cases hsone : (s (at80 j ⟨41,by omega⟩)).hi=1
    · exact Or.inr (Or.inl hsone)
    · have hszero : (s (at80 j ⟨41,by omega⟩)).hi=0 := by omega
      have contact := ten_high36_low41_pair_or_contact
        B p q r s t u v x y z a b c
        hfirst hsecond hthird hfourth hfifth hsixth hseventh
        j hB h30 h34 h36 h38 hmode hz41 htone hszero
      rcases contact with pair | remaining
      · have hj:=j.isLt
        have hphase : (at80 j ⟨34,by omega⟩).val%4=2 := by
          dsimp only [at80]
          omega
        exact False.elim ((nine_pair_no_terminal_cap E cs v _ hphase pair) hcap)
      · exact Or.inr (Or.inr remaining)

#print axioms ten_high36_low41_pair_or_contact
#print axioms ten_terminal_cap_contact_or_carry
end Rec0Rotation.CompactDonorLow30One38TenContact
