import CompactDonorLow30One38NineCarry

/-! The next actual middle contact of the nine branch. All profile fields
remain attached to the supplied seven Links and the same terminal tail. -/
namespace Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorLow30Window
open Rec0Rotation.CompactDonorLow30One38NineCarry
open Rec0Rotation.CompactFiniteColumnCycle
open Rec0Rotation.CompactSpatialTwelvePorts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem local_boundary44
    (s44 s45 : Port) (z45 z46 : Nat)
    (f44 : Step 0 (⟨0,0,5⟩ : Port) 5 z45 s44)
    (f45 : Step 1 (⟨0,1,0⟩ : Port) z45 z46 s45)
    (b44 : s44.hi≤1) (b45 : s45.hi≤1) :
    s44.lo=0 ∧ 4≤s44.delay+s44.hi := by
  have high45:=f45.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f44 f45
  have ez45 : z45=5+s44.delay+s44.hi := by omega
  have lower45 : 9≤z45 := by omega
  exact ⟨by omega,by omega⟩

private theorem local_sixth_bridge
    (t38 t40 u38 u39 u40 : Port) (a41 b38 b39 b40 b41 : Nat)
    (lt38 : t38.lo=0) (dt38 : t38.delay=6+t38.hi)
    (f40 : Step 0 (⟨0,1,7⟩ : Port) 17 a41 t40)
    (g38 : Step 2 t38 b38 b39 u38)
    (g39 : Step 3 (⟨0,0,0⟩ : Port) b39 b40 u39)
    (g40 : Step 0 t40 b40 b41 u40)
    (bu40 : u40.hi≤1) :
    t40.lo=1 ∧ t40.hi=1 ∧ t40.delay+8=a41 ∧
    6≤b39 ∧ b39+u39.hi≤9 ∧
    b40=2*b39+u39.hi ∧ b40=a41+1 ∧
    u39.lo=0 ∧ u39.delay=0 := by
  have bt40:=g40.1.2.1
  have high40:=g40.2.2.2.2.1
  have exit40:=f40.2.2.2.2.2.2
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f40 g38 g39 g40
  have lower39 : 6≤b39 := by omega
  have upper39 : b39+u39.hi≤9 := by omega
  have coefficient40 : b40=2*b39+u39.hi := by omega
  have highT40 : t40.hi=1 := by omega
  have delayT40 : t40.delay+8=a41 := by omega
  have join40 : b40=a41+1 := by omega
  exact ⟨by omega,highT40,delayT40,lower39,upper39,
    coefficient40,join40,by omega,by omega⟩

private theorem local_fifth_modes
    (s44 t41 t42 t43 t44 u39 : Port)
    (a41 a42 a43 a44 a45 b39 b40 : Nat)
    (ls44 : s44.lo=0) (ds44 : 4≤s44.delay+s44.hi)
    (lower39 : 6≤b39) (upper39 : b39+u39.hi≤9)
    (coefficient40 : b40=2*b39+u39.hi) (join40 : b40=a41+1)
    (bu39 : u39.hi≤1)
    (f41 : Step 1 (⟨0,1,0⟩ : Port) a41 a42 t41)
    (f42 : Step 2 (⟨1,1,0⟩ : Port) a42 a43 t42)
    (f43 : Step 3 (⟨0,0,0⟩ : Port) a43 a44 t43)
    (f44 : Step 0 s44 a44 a45 t44)
    (b41 : t41.hi≤1) (b42 : t42.hi≤1)
    (b43 : t43.hi≤1) (b44 : t44.hi≤1) :
    (b39=8 ∧ 1≤u39.hi+t41.hi ∧
      a41=15+u39.hi ∧ a42=10+2*u39.hi+t41.hi ∧
      a43=1+2*u39.hi+t41.hi ∧ a44=2+4*u39.hi+2*t41.hi+t43.hi ∧
      t41=(⟨1,t41.hi,0⟩ : Port) ∧
      t42=(⟨1,t42.hi,2*u39.hi+t41.hi+t42.hi⟩ : Port) ∧
      t43=(⟨0,t43.hi,0⟩ : Port)) ∨
    (b39=9 ∧ u39.hi=0 ∧ a41=17 ∧ a42=15 ∧ a43=6 ∧ a44=13 ∧
      t41=(⟨1,1,0⟩ : Port) ∧
      t42=(⟨1,t42.hi,5+t42.hi⟩ : Port) ∧
      t43=(⟨0,1,0⟩ : Port) ∧ s44=(⟨0,1,3⟩ : Port)) := by
  have bs44:=f44.1.2.1
  have high41:=f41.2.2.2.2.1
  have high42:=f42.2.2.2.2.1
  have high43:=f43.2.2.2.2.1
  have high44:=f44.2.2.2.2.1
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at f41 f42 f43 f44
  have lower42 : 9≤a42 := by omega
  have cases39 : b39=6 ∨ b39=7 ∨ b39=8 ∨ b39=9 := by omega
  rcases cases39 with six | seven | eight | nine
  · have lower41 : 11≤a41 := by omega
    have upper41 : a41≤12 := by omega
    have upper42 : a42≤5 := by omega
    omega
  · have lower41 : 13≤a41 := by omega
    have upper41 : a41≤14 := by omega
    have ea42 : a42=9 := by omega
    have ea43 : a43=0 := by omega
    have upper44 : a44≤1 := by omega
    have zero44 : s44.hi=0 := by omega
    omega
  · have ea41 : a41=15+u39.hi := by omega
    have ea42 : a42=10+2*u39.hi+t41.hi := by omega
    have ea43 : a43=1+2*u39.hi+t41.hi := by omega
    have ea44 : a44=2+4*u39.hi+2*t41.hi+t43.hi := by omega
    have positive : 1≤u39.hi+t41.hi := by
      by_cases hz : u39.hi+t41.hi=0
      · have upper44 : a44≤3 := by omega
        have zero44 : s44.hi=0 := by omega
        omega
      · omega
    exact Or.inl ⟨eight,positive,ea41,ea42,ea43,ea44,
      lowThirtyPortEq _ 1 t41.hi 0 (by omega) rfl (by omega),
      lowThirtyPortEq _ 1 t42.hi (2*u39.hi+t41.hi+t42.hi)
        (by omega) rfl (by omega),
      lowThirtyPortEq _ 0 t43.hi 0 (by omega) rfl (by omega)⟩
  · have hu : u39.hi=0 := by omega
    have ea41 : a41=17 := by omega
    have ea42 : a42=14+t41.hi := by omega
    have ea43 : a43=5+t41.hi := by omega
    have ea44 : a44=10+2*t41.hi+t43.hi := by omega
    have highS44 : s44.hi=1 := by omega
    have delayS44 : s44.delay=2*t41.hi+t43.hi := by omega
    have ht41 : t41.hi=1 := by omega
    have ht43 : t43.hi=1 := by omega
    exact Or.inr ⟨nine,hu,ea41,by omega,by omega,by omega,
      lowThirtyPortEq _ 1 1 0 (by omega) ht41 (by omega),
      lowThirtyPortEq _ 1 t42.hi (5+t42.hi) (by omega) rfl (by omega),
      lowThirtyPortEq _ 0 1 0 (by omega) ht43 (by omega),
      lowThirtyPortEq _ 0 1 3 ls44 highS44 (by omega)⟩

theorem b_one_one38_nine_sixth_middle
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
    (hnine : z (at80 j ⟨41,by omega⟩)=9)
    (E : Time → Fin 2) (cs : List Column)
    (htail : Joined cs v (fun i => portFamily i.val (E i))) :
    (t (at80 j ⟨40,by omega⟩)).hi=1 ∧
    b (at80 j ⟨40,by omega⟩)=a (at80 j ⟨41,by omega⟩)+1 ∧
    u (at80 j ⟨39,by omega⟩)=(⟨0,(u (at80 j ⟨39,by omega⟩)).hi,0⟩ : Port) ∧
    ((b (at80 j ⟨39,by omega⟩)=8 ∧
       t (at80 j ⟨40,by omega⟩)=(⟨1,1,7+(u (at80 j ⟨39,by omega⟩)).hi⟩ : Port) ∧
       1≤(u (at80 j ⟨39,by omega⟩)).hi+(t (at80 j ⟨41,by omega⟩)).hi ∧
       a (at80 j ⟨41,by omega⟩)=15+(u (at80 j ⟨39,by omega⟩)).hi ∧
       a (at80 j ⟨42,by omega⟩)=10+2*(u (at80 j ⟨39,by omega⟩)).hi+(t (at80 j ⟨41,by omega⟩)).hi ∧
       a (at80 j ⟨43,by omega⟩)=1+2*(u (at80 j ⟨39,by omega⟩)).hi+(t (at80 j ⟨41,by omega⟩)).hi ∧
       a (at80 j ⟨44,by omega⟩)=2+4*(u (at80 j ⟨39,by omega⟩)).hi+2*(t (at80 j ⟨41,by omega⟩)).hi+(t (at80 j ⟨43,by omega⟩)).hi ∧
       t (at80 j ⟨41,by omega⟩)=(⟨1,(t (at80 j ⟨41,by omega⟩)).hi,0⟩ : Port) ∧
       t (at80 j ⟨42,by omega⟩)=(⟨1,(t (at80 j ⟨42,by omega⟩)).hi,2*(u (at80 j ⟨39,by omega⟩)).hi+(t (at80 j ⟨41,by omega⟩)).hi+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
       t (at80 j ⟨43,by omega⟩)=(⟨0,(t (at80 j ⟨43,by omega⟩)).hi,0⟩ : Port)) ∨
     (b (at80 j ⟨39,by omega⟩)=9 ∧ b (at80 j ⟨40,by omega⟩)=18 ∧
       u (at80 j ⟨39,by omega⟩)=(⟨0,0,0⟩ : Port) ∧
       t (at80 j ⟨40,by omega⟩)=(⟨1,1,9⟩ : Port) ∧
       a (at80 j ⟨41,by omega⟩)=17 ∧ a (at80 j ⟨42,by omega⟩)=15 ∧
       a (at80 j ⟨43,by omega⟩)=6 ∧ a (at80 j ⟨44,by omega⟩)=13 ∧
       t (at80 j ⟨41,by omega⟩)=(⟨1,1,0⟩ : Port) ∧
       t (at80 j ⟨42,by omega⟩)=(⟨1,(t (at80 j ⟨42,by omega⟩)).hi,5+(t (at80 j ⟨42,by omega⟩)).hi⟩ : Port) ∧
       t (at80 j ⟨43,by omega⟩)=(⟨0,1,0⟩ : Port) ∧
       s (at80 j ⟨44,by omega⟩)=(⟨0,1,3⟩ : Port))) := by
  obtain ⟨_,hs41,hs42,hs43,hr44,_,_,hz44,_,_,_,_,_,hr45,_,_,_,
      _,_,_,ha40,hs40,_,_,lt38,dt38,ht39⟩ :=
    b_one_one38_nine_terminal_readout B p q r s t u v x y z a b c
      hfirst hsecond hthird hfourth hfifth hsixth hseventh
      j hB h30 h34 h36 h38 hmode hnine E cs htail
  have index45 : (⟨45,by omega⟩ : Fin 80)=(45 : Fin 80) := by
    apply Fin.ext
    change (45 : Nat)=(45 : Fin 80).val
    decide +kernel
  have hr45' : r (at80 j ⟨45,by omega⟩)=(⟨0,1,0⟩ : Port) := by
    simpa only [index45] using hr45
  have phase38 : (⟨38,by omega⟩ : Fin 80).val%4=2 := by
    change (38 : Nat)%4=2
    decide +kernel
  have phase39 : (⟨39,by omega⟩ : Fin 80).val%4=3 := by
    change (39 : Nat)%4=3
    decide +kernel
  have phase40 : (⟨40,by omega⟩ : Fin 80).val%4=0 := by
    change (40 : Nat)%4=0
    decide +kernel
  have phase41 : (⟨41,by omega⟩ : Fin 80).val%4=1 := by
    change (41 : Nat)%4=1
    decide +kernel
  have phase42 : (⟨42,by omega⟩ : Fin 80).val%4=2 := by
    change (42 : Nat)%4=2
    decide +kernel
  have phase43 : (⟨43,by omega⟩ : Fin 80).val%4=3 := by
    change (43 : Nat)%4=3
    decide +kernel
  have phase44 : (⟨44,by omega⟩ : Fin 80).val%4=0 := by
    change (44 : Nat)%4=0
    decide +kernel
  have phase45 : (⟨45,by omega⟩ : Fin 80).val%4=1 := by
    change (45 : Nat)%4=1
    decide +kernel
  have f4_44 : Step 0 (⟨0,0,5⟩ : Port) 5 (z (at80 j ⟨45,by omega⟩)) (s (at80 j ⟨44,by omega⟩)) := by
    simpa only [phase44,hr44,hz44] using
      (lowThirtyLinkAt _ _ _ hfourth j ⟨44,by omega⟩ ⟨45,by omega⟩ (by rfl))
  have f4_45 : Step 1 (⟨0,1,0⟩ : Port) (z (at80 j ⟨45,by omega⟩)) (z (at80 j ⟨46,by omega⟩)) (s (at80 j ⟨45,by omega⟩)) := by
    simpa only [phase45,hr45'] using
      (lowThirtyLinkAt _ _ _ hfourth j ⟨45,by omega⟩ ⟨46,by omega⟩ (by rfl))
  have f5_40 : Step 0 (⟨0,1,7⟩ : Port) 17 (a (at80 j ⟨41,by omega⟩)) (t (at80 j ⟨40,by omega⟩)) := by
    simpa only [phase40,hs40,ha40] using
      (lowThirtyLinkAt _ _ _ hfifth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl))
  have f6_38 : Step 2 (t (at80 j ⟨38,by omega⟩)) (b (at80 j ⟨38,by omega⟩)) (b (at80 j ⟨39,by omega⟩)) (u (at80 j ⟨38,by omega⟩)) := by
    simpa only [phase38] using
      (lowThirtyLinkAt _ _ _ hsixth j ⟨38,by omega⟩ ⟨39,by omega⟩ (by rfl))
  have f6_39 : Step 3 (⟨0,0,0⟩ : Port) (b (at80 j ⟨39,by omega⟩)) (b (at80 j ⟨40,by omega⟩)) (u (at80 j ⟨39,by omega⟩)) := by
    simpa only [phase39,ht39] using
      (lowThirtyLinkAt _ _ _ hsixth j ⟨39,by omega⟩ ⟨40,by omega⟩ (by rfl))
  have f6_40 : Step 0 (t (at80 j ⟨40,by omega⟩)) (b (at80 j ⟨40,by omega⟩)) (b (at80 j ⟨41,by omega⟩)) (u (at80 j ⟨40,by omega⟩)) := by
    simpa only [phase40] using
      (lowThirtyLinkAt _ _ _ hsixth j ⟨40,by omega⟩ ⟨41,by omega⟩ (by rfl))
  have f5_41 : Step 1 (⟨0,1,0⟩ : Port) (a (at80 j ⟨41,by omega⟩)) (a (at80 j ⟨42,by omega⟩)) (t (at80 j ⟨41,by omega⟩)) := by
    simpa only [phase41,hs41] using
      (lowThirtyLinkAt _ _ _ hfifth j ⟨41,by omega⟩ ⟨42,by omega⟩ (by rfl))
  have f5_42 : Step 2 (⟨1,1,0⟩ : Port) (a (at80 j ⟨42,by omega⟩)) (a (at80 j ⟨43,by omega⟩)) (t (at80 j ⟨42,by omega⟩)) := by
    simpa only [phase42,hs42] using
      (lowThirtyLinkAt _ _ _ hfifth j ⟨42,by omega⟩ ⟨43,by omega⟩ (by rfl))
  have f5_43 : Step 3 (⟨0,0,0⟩ : Port) (a (at80 j ⟨43,by omega⟩)) (a (at80 j ⟨44,by omega⟩)) (t (at80 j ⟨43,by omega⟩)) := by
    simpa only [phase43,hs43] using
      (lowThirtyLinkAt _ _ _ hfifth j ⟨43,by omega⟩ ⟨44,by omega⟩ (by rfl))
  have f5_44 : Step 0 (s (at80 j ⟨44,by omega⟩)) (a (at80 j ⟨44,by omega⟩)) (a (at80 j ⟨45,by omega⟩)) (t (at80 j ⟨44,by omega⟩)) := by
    simpa only [phase44] using
      (lowThirtyLinkAt _ _ _ hfifth j ⟨44,by omega⟩ ⟨45,by omega⟩ (by rfl))
  obtain ⟨ls44,ds44⟩:=local_boundary44
    (f44 := f4_44) (f45 := f4_45)
    (b44 := (hfifth (at80 j ⟨44,by omega⟩)).1.2.1)
    (b45 := (hfifth (at80 j ⟨45,by omega⟩)).1.2.1)
  obtain ⟨lt40,ht40,dt40,lb39,ub39,eb40,join40,lu39,du39⟩:=
    local_sixth_bridge (lt38 := lt38) (dt38 := dt38)
      (f40 := f5_40) (g38 := f6_38) (g39 := f6_39) (g40 := f6_40)
      (bu40 := (hseventh (at80 j ⟨40,by omega⟩)).1.2.1)
  have modes:=local_fifth_modes
    (ls44 := ls44) (ds44 := ds44) (lower39 := lb39) (upper39 := ub39)
    (coefficient40 := eb40) (join40 := join40)
    (bu39 := (hseventh (at80 j ⟨39,by omega⟩)).1.2.1)
    (f41 := f5_41) (f42 := f5_42) (f43 := f5_43) (f44 := f5_44)
    (b41 := (hsixth (at80 j ⟨41,by omega⟩)).1.2.1)
    (b42 := (hsixth (at80 j ⟨42,by omega⟩)).1.2.1)
    (b43 := (hsixth (at80 j ⟨43,by omega⟩)).1.2.1)
    (b44 := (hsixth (at80 j ⟨44,by omega⟩)).1.2.1)
  refine ⟨ht40,join40,
    lowThirtyPortEq _ 0 (u (at80 j ⟨39,by omega⟩)).hi 0 lu39 rfl du39,?_⟩
  rcases modes with eight | nine
  · rcases eight with ⟨eb39,positive,ea41,ea42,ea43,ea44,et41,et42,et43⟩
    exact Or.inl ⟨eb39,
      lowThirtyPortEq _ 1 1 (7+(u (at80 j ⟨39,by omega⟩)).hi) lt40 ht40 (by omega),
      positive,ea41,ea42,ea43,ea44,et41,et42,et43⟩
  · rcases nine with ⟨eb39,hu39,ea41,ea42,ea43,ea44,et41,et42,et43,es44⟩
    exact Or.inr ⟨eb39,by omega,
      lowThirtyPortEq _ 0 0 0 lu39 hu39 du39,
      lowThirtyPortEq _ 1 1 9 lt40 ht40 (by omega),
      ea41,ea42,ea43,ea44,et41,et42,et43,es44⟩

#check @b_one_one38_nine_sixth_middle
#print axioms b_one_one38_nine_sixth_middle
end Rec0Rotation.CompactDonorLow30One38NineSixthMiddle
