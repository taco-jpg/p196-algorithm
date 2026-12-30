from pathlib import Path
root=Path(__file__).resolve().parent
old=(root.parent/'checkpoint257/source/P196/W20ScalarT240/Terminal9FourNineSmallActual.lean').read_text()
helpers=old[old.index('private theorem take_getD'):old.index('private theorem two_cuts')]
s='''import P196.W20ScalarT240.Terminal9FourThirteenAlgebra
import P196.W20ScalarT240.Terminal9TwelveThirdProfile

namespace W20ScalarT240.Terminal9FourThirteen
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

'''+helpers+'''
private theorem one_cut (q : List Nat) (scalar i c v : Nat)
    (hi : i<q.length) (hc : highCarryAt q scalar (i+1)=c)
    (hv : highCarryAt q scalar i=v) : (q.getD i 0+c)/10=v := by
  have h := highCarryAt_eq q scalar i hi
  rw [hc] at h
  exact h.symm.trans hv

theorem caps_phase9_5121413_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+9) []).take 4=[5,12,14,13]) : False := by
  have hw3 : 3≤width := by omega
  have entry2 : (rows.getD (base+9) []).take 2=[5,12] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have entry3 : (rows.getD (base+9) []).take 3=[5,12,14] := by
    have h := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using h
  obtain ⟨t,aa,bb,r,n,_tb,_ab,_bb,_aa_actual,_bb_actual,q9triple,_q10triple,
    q11triple,profile,_cut92,cut11⟩ :=
    Terminal9TwelveThirdProfile.caps_phase9_512_third_profile
      width rows hc base hb hw3 entry2
  have t14 : t=14 := congrArg (fun q : List Nat => q.getD 2 0)
    (q9triple.symm.trans entry3)
  have n6 : n=6 := by
    rcases profile with low | middle | high <;> omega
  have q11six : (rows.getD (base+11) []).take 3=[1,7,6] := by
    simpa only [n6] using q11triple
  obtain ⟨_n6,_cut11,cut13,_rest⟩ :=
    Terminal11SevenFuture.caps_phase11_17_third_six width rows hc base hb hw3
      6 (by decide) q11six
'''
for t,k,r,v,args,entry in [(9,4,4,'a','a','hentry'),(10,4,4,'b','a b','q10'),(11,4,4,'c','a b c','q11'),(12,4,3,'d','a b c d','q12')]:
 s+=f'''  obtain ⟨{v},{v}a,e{t}⟩ := caps_forward_prefix width rows hc base hb
    {t} (by decide) {k} (by decide) hw {r} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {r}=row{t+1} {args} := by
    change (rows.getD (base+{t+1}) []).take {r}=
      (step {t} ((rows.getD (base+{t}) []).take {k}) {v}.val).take {r} at e{t}
    simpa only [{entry},row{t+1}] using e{t}
'''
s+='''  obtain ⟨e,ea,_e13⟩ := caps_forward_prefix width rows hc base hb
    13 (by decide) 3 (by decide) hw3 3 (by decide)
'''
for t,k,j,v,q in [(11,4,3,'c','row11 a b'),(13,3,2,'e','row13 a b c d')]:
 s+=f'''  have val{t} : (rows.getD (base+{t}) []).getD {j} 0=({q}).getD {j} 0 := by
    have h := congrArg (fun q : List Nat => q.getD {j} 0) q{t}
    dsimp only at h
    rw [take_getD _ {k} {j} (by decide)] at h
    exact h
  have len{t} := (caps_head_data width rows hc (base+{t}) (by omega)).source_length
  have {v}cut : highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {k}={v}.val := {v}a.symm
  have gate{t} := one_cut (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {j} {v}.val 0
    (by rw [len{t}]; omega) {v}cut cut{t}
  rw [val{t}] at gate{t}
'''
s+='''  exact thirteen_certificate a b c d e gate11 gate13

#print axioms caps_phase9_5121413_excluded
end W20ScalarT240.Terminal9FourThirteen
'''
p=root/'source/P196/W20ScalarT240/Terminal9FourThirteenActual.lean'
p.write_text(s)
print(p)
