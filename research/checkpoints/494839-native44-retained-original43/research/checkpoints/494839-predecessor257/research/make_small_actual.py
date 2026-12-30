from pathlib import Path
root=Path(__file__).resolve().parent
old=(root.parent/'checkpoint256/source/P196/W20ScalarT240/Terminal5ThreeNineSixthActual.lean').read_text()
helpers=old[old.index('private theorem take_getD'):old.index('theorem caps_phase5_71039_sixth_profile')]
s='''import P196.W20ScalarT240.Terminal9FourNineSmallAlgebra
import P196.W20ScalarT240.Terminal9TwelveThirdProfile

namespace W20ScalarT240.Terminal9FourNineSmall
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
\n'''+helpers+'''
theorem caps_phase9_512149_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (hp : p=9 ∨ p=10 ∨ p=11)
    (hentry : (rows.getD (base+9) []).take 5=[5,12,14,9,p]) : False := by
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have entry2 : (rows.getD (base+9) []).take 2=[5,12] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have entry3 : (rows.getD (base+9) []).take 3=[5,12,14] := by
    have h := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using h
  obtain ⟨t,aa,bb,r,n,_tb,_ab,_bb,aa_actual,_bb_actual,q9triple,_q10triple,
    q11triple,profile,_cut92,cut11⟩ :=
    Terminal9TwelveThirdProfile.caps_phase9_512_third_profile
      width rows hc base hb hw3 entry2
  have t14 : t=14 := congrArg (fun q : List Nat => q.getD 2 0)
    (q9triple.symm.trans entry3)
  have forced : aa=1 ∧ n=6 := by
    rcases profile with low | middle | high <;> omega
  have cut9 : highCarryAt (rows.getD (base+9) []) (scalarCarry (base+9)) 3=1 :=
    aa_actual.symm.trans forced.1
  have q11six : (rows.getD (base+11) []).take 3=[1,7,6] := by
    simpa only [forced.2] using q11triple
  obtain ⟨_n6,_cut11,cut13,cut15,_rest⟩ :=
    Terminal11SevenFuture.caps_phase11_17_third_six width rows hc base hb hw3
      6 (by decide) q11six
  let P : Fin 19 := ⟨p,by omega⟩
'''
steps=[(9,5,5,'a','P a','hentry','hw'),(10,5,5,'b','P a b','q10','hw'),(11,5,5,'c','P a b c','q11','hw'),(12,5,4,'d','P a b c d','q12','hw'),(13,4,4,'e','P a b c d e','q13','hw4'),(14,4,4,'f','P a b c d e f','q14','hw4')]
for t,k,r,v,args,pref,bound in steps:
    s+=f'''  obtain ⟨{v},{v}a,e{t}⟩ := caps_forward_prefix width rows hc base hb
    {t} (by decide) {k} (by decide) {bound} {r} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {r}=row{t+1} {args} := by
    change (rows.getD (base+{t+1}) []).take {r}=
      (step {t} ((rows.getD (base+{t}) []).take {k}) {v}.val).take {r} at e{t}
    simpa only [{pref},row{t+1}] using e{t}
'''
s+='''  obtain ⟨g,ga,_e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 4 (by decide) hw4 4 (by decide)
'''
for t,k,j,v,pref,q in [(9,5,3,'a','hentry',None),(11,5,3,'c','q11','row11 P a b'),(13,4,2,'e','q13','row13 P a b c d'),(15,4,2,'g','q15','row15 P a b c d e f')]:
    for offset in (0,1):
        index=j+offset;value=('9' if offset==0 else 'p') if q is None else f'({q}).getD {index} 0'
        s+=f'''  have val{t}_{offset} : (rows.getD (base+{t}) []).getD {index} 0={value} := by
    have h := congrArg (fun q : List Nat => q.getD {index} 0) {pref}
    dsimp only at h
    rw [take_getD _ {k} {index} (by decide)] at h
    exact h
'''
    s+=f'''  have len{t} := (caps_head_data width rows hc (base+{t}) (by omega)).source_length
  have {v}cut : highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {k}={v}.val := {v}a.symm
  have gate{t} := two_cuts (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {j} {v}.val {1 if t in (9,15) else 0}
    (by rw [len{t}]; omega) {v}cut cut{t}
  rw [val{t}_0,val{t}_1] at gate{t}
'''
s+='''  exact small_certificate P a b c d e f g hp gate9 gate11 gate13 gate15

#print axioms caps_phase9_512149_small_fifth_excluded
end W20ScalarT240.Terminal9FourNineSmall
'''
p=root/'source/P196/W20ScalarT240/Terminal9FourNineSmallActual.lean';p.write_text(s);print(p)
