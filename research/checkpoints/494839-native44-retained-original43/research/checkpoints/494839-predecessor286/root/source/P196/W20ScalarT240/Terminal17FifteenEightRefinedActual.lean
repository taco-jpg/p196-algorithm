import P196.W20ScalarT240.Terminal17FifteenEightRefinedAlgebra
import P196.W20ScalarT240.Terminal21TenNineExcluded

namespace W20ScalarT240.Terminal17FifteenEightRefined
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

structure RefinedProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal21EightTenTail.PriorEntry rows base
  downstream : Terminal21EightTenTail.DownstreamProfile rows base
  sixth21 : (rows.getD (base+21) []).getD 5 0∈[6,7,8]
  seventh17 : SeventhPairs ((rows.getD (base+17) []).getD 6 0)
    (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)

theorem caps_low11_high13_fifteen_eight_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) : RefinedProfile rows base := by
  obtain ⟨prior,z,a,b,c,d,q,AA,BB,CC,DD,tail,next,selected⟩ :=
    Terminal21EightTenTail.caps_low11_high13_fifteen_eight_downstream_profile
      width rows hc base hb k11 hentry h13one hv v21
  have downstream : Terminal21EightTenTail.DownstreamProfile rows base :=
    ⟨z,a,b,c,d,q,AA,BB,CC,DD,tail,next,selected⟩
  have saved_prior := prior
  obtain ⟨x,t,A,B,C,D,E,F,G,H,p,r,_Cone,tt,Ezero,y,i,j,k,l,m,s⟩ := saved_prior
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  have hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10] := by
    simpa only [tt] using p.q21
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 :=
    p.original.ecut.symm.trans Ezero
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 :=
    p.gcut.symm.trans r.last23
  have cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 :=
    p.hcut.symm.trans r.last24
  have not_nine : (rows.getD (base+21) []).getD 5 0≠9 :=
    fun h => Terminal21TenNine.caps_phase21_ten_sixth_nine_excluded
      width rows hc base hb hw6 hpref cut21 cut23 cut24 h
  have value21 : (rows.getD (base+21) []).getD 5 0=
      (Terminal17FifteenEightNine.six21 y i j k l).getD 5 0 :=
    take_value _ _ 6 5 (by decide) s.q21
  have no_bad : ¬((y.val=13 ∧ i.val=0) ∨ (y.val=17 ∧ i.val=1)) := by
    intro choice
    have forced := coalesced_source_forces_nine y i j k l m choice s.gate21
    exact not_nine (value21.trans forced.1)
  have pair := refined_seventh_pairs y.val i.val s.selection no_bad
  have sixth : z.val∈[6,7,8] :=
    selected_sixth_values z.val a.val b.val c.val d.val q.val selected
      (fun h => not_nine (tail.zval.symm.trans h))
  exact {
    prior := prior
    downstream := downstream
    sixth21 := by simpa only [tail.zval] using sixth
    seventh17 := by simpa only [s.yval,s.acut] using pair }

theorem caps_low11_high13_fifteen_eight_sixth_three_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    (rows.getD (base+21) []).getD 5 0∈[6,7,8] :=
  (caps_low11_high13_fifteen_eight_refined_profile
    width rows hc base hb k11 hentry h13one hv v21).sixth21

theorem caps_low11_high13_fifteen_eight_seventh_thirteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8) :
    (rows.getD (base+17) []).getD 6 0≠13 := by
  have p := caps_low11_high13_fifteen_eight_refined_profile
    width rows hc base hb k11 hentry h13one hv v21
  exact seventh_not_thirteen _ _ p.seventh17

theorem caps_low11_high13_fifteen_eight_seventh_seventeen_cut_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=15)
    (v21 : (rows.getD (base+21) []).getD 3 0=8)
    (hy : (rows.getD (base+17) []).getD 6 0=17) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0 := by
  have p := caps_low11_high13_fifteen_eight_refined_profile
    width rows hc base hb k11 hentry h13one hv v21
  exact seventh_seventeen_cut_zero _ _ p.seventh17 hy

#print axioms caps_low11_high13_fifteen_eight_refined_profile
#print axioms caps_low11_high13_fifteen_eight_sixth_three_values
#print axioms caps_low11_high13_fifteen_eight_seventh_thirteen_excluded
#print axioms caps_low11_high13_fifteen_eight_seventh_seventeen_cut_zero
end W20ScalarT240.Terminal17FifteenEightRefined
