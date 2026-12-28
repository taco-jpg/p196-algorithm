from pathlib import Path
root=Path(__file__).resolve().parent
s='''import P196.W20ScalarT240.Terminal5ThreeNineFifthAlgebra
import P196.W20ScalarT240.Terminal5ThreeNineForcedProfile

namespace W20ScalarT240.Terminal5ThreeNineFifth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

theorem caps_phase5_71039_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (n : Nat) (hentry : (rows.getD (base+5) []).take 5=[7,10,3,9,n]) :
    n=9 ∨ n=11 ∨ n=12 ∨ n=13 ∨ n=14 := by
  have hw4 : 4≤width := by omega
  have entry4 : (rows.getD (base+5) []).take 4=[7,10,3,9] := by
    have h := congrArg (fun q : List Nat => q.take 4) hentry
    simpa only [List.take_take] using h
  obtain ⟨cut5,cut6,cut7,cut9,_rest⟩ :=
    Terminal5ThreeNineForcedProfile.caps_phase5_71039_forced_profile
      width rows hc base hb hw4 entry4
  have ports := edge_ports width (base+5) _ _
    (actual_edge width rows hc (base+5) (by omega))
  have nb : n≤18 := ports.2.2.1 n (List.mem_of_mem_take (by rw [hentry]; simp))
  let N : Fin 19 := ⟨n,by omega⟩
'''
steps=[(5,5,5,'a','N a','hentry'),(6,5,5,'b','N a b','q6'),
       (7,5,5,'c','N a b c','q7'),(8,5,4,'d','N a b c d','q8')]
for t,k,r,v,args,entry in steps:
    q=f'row{t+1} {args}'
    s+=f'''  obtain ⟨{v},{v}a,e{t}⟩ := caps_forward_prefix width rows hc base hb
    {t} (by decide) {k} (by decide) hw {r} (by decide)
  have q{t+1} : (rows.getD (base+{t+1}) []).take {r}={q} := by
    change (rows.getD (base+{t+1}) []).take {r}=
      (step {t} ((rows.getD (base+{t}) []).take {k}) {v}.val).take {r} at e{t}
    simpa only [{entry},row{t+1}] using e{t}
'''
s+='''  obtain ⟨e,ea,_e9⟩ := caps_forward_prefix width rows hc base hb
    9 (by decide) 4 (by decide) hw4 4 (by decide)
'''
for t,k,j,v,pref,value in [(5,5,4,'a','hentry','n'),(6,5,4,'b','q6','(row6 N a).getD 4 0'),(7,5,4,'c','q7','(row7 N a b).getD 4 0'),(9,4,3,'e','q9','(row9 N a b c d).getD 3 0')]:
    s+=f'''  have value{t} : (rows.getD (base+{t}) []).getD {j} 0={value} := by
    have h := congrArg (fun q : List Nat => q.getD {j} 0) {pref}
    dsimp only at h
    rw [take_getD _ {k} {j} (by decide)] at h
    exact h
  have len{t} := (caps_head_data width rows hc (base+{t}) (by omega)).source_length
  have {v}cut : highCarryAt (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {k}={v}.val := {v}a.symm
  have rec{t} := highCarryAt_eq (rows.getD (base+{t}) []) (scalarCarry (base+{t})) {j}
    (by rw [len{t}]; omega)
  rw [value{t},{v}cut] at rec{t}
  have gate{t} : ({value}+{v}.val)/10={0 if t==6 else 1} := rec{t}.symm.trans cut{t}
'''
s+='''  exact fifth_certificate N a b c d e gate5 gate6 gate7 gate9

#print axioms caps_phase5_71039_fifth_profile
end W20ScalarT240.Terminal5ThreeNineFifth
'''
p=root/'source/P196/W20ScalarT240/Terminal5ThreeNineFifthActual.lean'
p.write_text(s)
print(p)
