from pathlib import Path
root=Path(__file__).resolve().parent
old=(root/'source/P196/W20ScalarT240/Terminal5ThreeNineFifthActual.lean').read_text()
helpers=old[old.index('private theorem take_getD'):old.index('theorem caps_phase5_71039_fifth_profile')]
s='''import P196.W20ScalarT240.Terminal5ThreeNineSixthAlgebra
import P196.W20ScalarT240.Terminal5ThreeNineFifthActual

namespace W20ScalarT240.Terminal5ThreeNineSixth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
\n'''+helpers+'''
private theorem two_cuts (q : List Nat) (scalar i c v : Nat)
    (hi : i+1<q.length) (hc : highCarryAt q scalar (i+2)=c)
    (hv : highCarryAt q scalar i=v) :
    (q.getD i 0+(q.getD (i+1) 0+c)/10)/10=v := by
  have a := highCarryAt_eq q scalar i (by omega)
  have b := highCarryAt_eq q scalar (i+1) hi
  rw [b,hc] at a
  exact a.symm.trans hv

theorem caps_phase5_71039_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (n m : Nat) (hentry : (rows.getD (base+5) []).take 6=[7,10,3,9,n,m]) :
    AllowedFifth n ∧ SixthResult n m := by
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have entry4 : (rows.getD (base+5) []).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  have entry5 : (rows.getD (base+5) []).take 5=[7,10,3,9,n] := by
    have h := congrArg (fun q : List Nat => q.take 5) hentry
    simpa only [List.take_take] using h
  have allowed : AllowedFifth n :=
    Terminal5ThreeNineFifth.caps_phase5_71039_fifth_profile width rows hc base hb hw5 n entry5
  obtain ⟨cut5,cut6,cut7,cut9,_rest⟩ :=
    Terminal5ThreeNineForcedProfile.caps_phase5_71039_forced_profile
      width rows hc base hb hw4 entry4
  have ports := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have nb : n≤18 := ports.2.2.1 n (List.mem_of_mem_take (by rw [hentry]; simp))
  have mb : m≤18 := ports.2.2.1 m (List.mem_of_mem_take (by rw [hentry]; simp))
  let N : Fin 19 := ⟨n,by omega⟩
  let M : Fin 19 := ⟨m,by omega⟩
'''
for t,k,r,v,args,entry in [(5,6,6,'a','N M a','hentry'),(6,6,6,'b','N M a b','q6'),(7,6,6,'c','N M a b c','q7'),(8,6,5,'d','N M a b c d','q8')]:
    s+=f'''  obtain ⟨{v},{v}a,e{t}⟩ := caps_forward_prefix width rows hc base hb
    {t} (by decide) {k} (by decide) hw {r} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {r}=row{t+1} {args} := by
    change (rows.getD (base+{t+1}) []).take {r}=
      (step {t} ((rows.getD (base+{t}) []).take {k}) {v}.val).take {r} at e{t}
    simpa only [{entry},row{t+1}] using e{t}
'''
s+='''  obtain ⟨e,ea,_e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 5 (by decide) hw5 5 (by decide)
'''
for t,k,j,v,pref,q in [(5,6,4,'a','hentry',None),(6,6,4,'b','q6','row6 N M a'),(7,6,4,'c','q7','row7 N M a b'),(9,5,3,'e','q9','row9 N M a b c d')]:
    for offset in (0,1):
        index=j+offset;value=('n' if offset==0 else 'm') if q is None else f'({q}).getD {index} 0'
        s+=f'''  have val{t}_{offset} : (rows.getD (base+{t}) []).getD {index} 0={value} := by
    have h := congrArg (fun q : List Nat => q.getD {index} 0) {pref}
    dsimp only at h
    rw [take_getD _ {k} {index} (by decide)] at h
    exact h
'''
    s+=f'''  have len{t} := (caps_head_data width rows hc (base+{t}) (by omega)).source_length
  have {v}cut : highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {k}={v}.val := {v}a.symm
  have gate{t} := two_cuts (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {j} {v}.val {0 if t==6 else 1}
    (by rw [len{t}]; omega) {v}cut cut{t}
  rw [val{t}_0,val{t}_1] at gate{t}
'''
s+='''  exact ⟨allowed,sixth_certificate N M a b c d e allowed gate5 gate6 gate7 gate9⟩

#print axioms caps_phase5_71039_sixth_profile
end W20ScalarT240.Terminal5ThreeNineSixth
'''
p=root/'source/P196/W20ScalarT240/Terminal5ThreeNineSixthActual.lean';p.write_text(s);print(p)
