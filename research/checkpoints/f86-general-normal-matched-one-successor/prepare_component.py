from pathlib import Path
import ast,hashlib,json,re
R=Path(__file__).resolve().parent
old=Path('/workspace/scratch/uniform-upper-one-successor-0001/UpperMismatchOneSuccessor.lean').read_text()
helpers=old[old.index('private theorem row_bit'):old.index('def OneNextRows')]
scalar_old=old[old.index('private theorem one_next_rows_scalar'):old.index('private theorem upper_one_port_scalar')]
generic_body=old.split('theorem same_upper_one_successor',1)[1].split(' := by\n',1)[1].split('  have emitP :',1)[0]
def rows_at(index):
 return 'OneNextRows (U '+index+') (T U L '+index+') (R U L '+index+') (Q U L '+index+')\n      (carry U (L - ('+index+' + 1))) (carry (T U L) (L - ('+index+' + 1))) (carry (R U L) (L - ('+index+' + 1)))'
rows1='OneNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))\n      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))'
generic_header='''theorem same_one_frame_next_rows
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : StateFrame U L i 1 4 9 1 1 0 1 0 1) :
    '''+rows1+''' ∧ carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 0 ∧ (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1))'''
generic=generic_header+' := by\n'+generic_body+'  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩\n'
scalar='''
private theorem matched_one_scalar (base a low alpha beta delta p u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hp : p ≤ 9)
    (hBase : base = 4 ∨ base = 6) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer base a low alpha beta delta p)
    (hU : u = (p + 1) % 10 + 9)
    (hValues : u = 9 ∨ u = 12 ∨ u = 13 ∨ u = 14) :
    (u = 9 ∧ p = 9 ∧ a = (9 - base) + 9 * beta ∧ low = beta) ∨
    (base = 4 ∧ u = 13 ∧ p = 3 ∧ a = 9 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ low = 1) ∨
    (base = 4 ∧ u = 14 ∧ p = 4 ∧ a = 9 * beta ∧ low = beta) := by
  have betaBit : beta ≤ 1 := by omega
  have lower : 9 * beta ≤ a := by omega
  have pmap : (u = 9 → p = 9) ∧ (u = 12 → p = 2) ∧
      (u = 13 → p = 3) ∧ (u = 14 → p = 4) := by omega
  rcases hValues with u9 | u12 | u13 | u14
  · have p9 := pmap.1 u9
    rcases hTransfer with ⟨balance, matched⟩ | leftWrap | rightWrap
    · exact Or.inl ⟨u9, p9, by omega, matched⟩
    · have bad := leftWrap.2.2.2.2.2; omega
    · have bad := rightWrap.2.2.2.2.2; omega
  · have p2 := pmap.2.1 u12
    rcases hTransfer with ⟨balance, _⟩ | leftWrap | rightWrap
    · omega
    · have bad := leftWrap.2.2.2.2.2; omega
    · have bad := rightWrap.2.2.2.2.2; omega
  · have p3 := pmap.2.2.1 u13
    rcases hTransfer with ⟨balance, _⟩ | leftWrap | rightWrap
    · omega
    · obtain ⟨a9, alpha1, beta0, delta0, low1, pbase⟩ := leftWrap
      exact Or.inr (Or.inl ⟨by omega, u13, p3, a9, alpha1, beta0, delta0, low1⟩)
    · have bad := rightWrap.2.2.2.2.2; omega
  · have p4 := pmap.2.2.2 u14
    rcases hTransfer with ⟨balance, matched⟩ | leftWrap | rightWrap
    · exact Or.inr (Or.inr ⟨by omega, u14, p4, by omega, matched⟩)
    · have bad := leftWrap.2.2.2.2.2; omega
    · have bad := rightWrap.2.2.2.2.2; omega
'''
common='''    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
'''
main_header='theorem same_matched_one_successor\n'+common+'''    (hBase : base = 4 ∨ base = 6) (hMatch : Matched A V i base)
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1)
    (hPh : carry P (W - (i + 1)) = 0)
    (hRun : StateFrame U L i 1 4 9 1 1 0 1 0 1) :
    '''+rows1+''' ∧
    ((U (i + 1) = 9 ∧ P (i + 1) = 9 ∧ Matched A V (i + 1) (9 - base)) ∨
     (base = 4 ∧ U (i + 1) = 13 ∧ P (i + 1) = 3 ∧ A (i + 1) = 9 ∧
       carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
       carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1 ∧
       StateFrame U L (i + 1) 13 7 14 0 0 0 1 0 1) ∨
     (base = 4 ∧ U (i + 1) = 14 ∧ P (i + 1) = 4 ∧ Matched A V (i + 1) 0))'''
main_body=''' := by
  obtain ⟨rows, ul, tl, rl, nextFrame⟩ := same_one_frame_next_rows U L i hU hT hR hQ hB
    (by omega) hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have transfer := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP
    (by omega) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have backP : 0 = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    have e := row_high P W (i + 1) hP (by omega)
    rw [hPh] at e
    exact e
  have pSmall : P (i + 1) ≤ 9 := by omega
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have e := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, hPl, hPh] at e
    exact e
  have values : U (i + 1) = 9 ∨ U (i + 1) = 12 ∨ U (i + 1) = 13 ∨ U (i + 1) = 14 := by
    rcases rows with h | h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  have ports := matched_one_scalar base (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2)))
    (P (i + 1)) (U (i + 1)) (hA.2.2.1 (i + 1) hi)
    (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) pSmall hBase backA transfer emitU values
  refine ⟨rows, ?_⟩
  rcases ports with normal | lower | zero
  · obtain ⟨u9, p9, balance, matched⟩ := normal
    exact Or.inl ⟨u9, p9, balance, matched⟩
  · obtain ⟨b4, u13, p3, a9, alpha1, beta0, delta0, low1⟩ := lower
    have chosen : T U L (i + 1) = 7 ∧ R U L (i + 1) = 14 ∧ Q U L (i + 1) = 9 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧
        carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · exact h.2
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
    obtain ⟨t7, r14, q9, uh1, th0, rh1⟩ := chosen
    exact Or.inr (Or.inl ⟨b4, u13, p3, a9, alpha1, beta0, delta0, low1,
      u13, t7, r14, ul, tl, rl, uh1, th0, rh1, nextFrame q9⟩)
  · obtain ⟨b4, u14, p4, balance, matched⟩ := zero
    exact Or.inr (Or.inr ⟨b4, u14, p4, by simpa only [Nat.zero_add] using balance, matched⟩)
'''
composite_common=common.replace('(hi : i + 1 < V)','(hi : i + 2 < V)')
composite_header='theorem same_eleven_one_successor\n'+composite_common+'''    (hBase : base = 3 ∨ base = 5) (hMatch : Matched A V i base)
    (hPi : P i = 11) (hRun : RunFrame U L i) (hOne : U (i + 1) = 1) :
    P (i + 1) = 9 ∧ Matched A V (i + 1) (9 - base) ∧
    StateFrame U L (i + 1) 1 4 9 1 1 0 1 0 1 ∧
    ((U (i + 2) = 9 ∧ P (i + 2) = 9 ∧ Matched A V (i + 2) base ∧ Q U L (i + 2) = 16) ∨
     (base = 5 ∧ U (i + 2) = 13 ∧ P (i + 2) = 3 ∧ A (i + 2) = 9 ∧
       carry A (V - (i + 1)) = 1 ∧ carry A (V - (i + 2)) = 0 ∧
       carry A (V - (i + 3)) = 0 ∧ carry A (i + 3) = 1 ∧
       StateFrame U L (i + 2) 13 7 14 0 0 0 1 0 1) ∨
     (base = 5 ∧ U (i + 2) = 14 ∧ P (i + 2) = 4 ∧ Matched A V (i + 2) 0))'''
composite_body=''' := by
  have ports := same_phase_eleven_ports A P U V W i base hA hP hWV (by omega)
    hGrowA hGrowP hAP hPU hBase hMatch.1 hMatch.2 hPi
  obtain ⟨p9, balance, matched, _, nextPh0⟩ := ports.2.1 hOne
  have nextMatch : Matched A V (i + 1) (9 - base) := ⟨by omega, matched⟩
  have currentRows := (same_run_frame_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun).1
  have chosen : T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧ Q U L (i + 1) = 9 ∧
      carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧
      carry (R U L) (L - (i + 2)) = 1 := by
    rcases currentRows with h | h | h | h | h | h | h
    · exact h.2
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
  obtain ⟨t4, r9, q9, uh1, th0, rh1⟩ := chosen
  obtain ⟨ui, ti, ri, uli, tli, rli, _, _, _, qframe⟩ := hRun
  have ul : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tl : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rl : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have qNextFrame := (frame_next_support_and_nine_preservation (Q U L) L i hQ hB
    (by omega) hQ1 hB0 hC0 hsmall qframe).2 q9
  have nextState : StateFrame U L (i + 1) 1 4 9 1 1 0 1 0 1 :=
    ⟨hOne, t4, r9, ul, tl, rl, uh1, th0, rh1, qNextFrame⟩
  have pl : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have nextPl : carry P ((i + 1) + 1) = 1 := by rw [row_low P (i + 1), p9, pl]
  have nextBase : 9 - base = 4 ∨ 9 - base = 6 := by omega
  obtain ⟨nextRows, nextPorts⟩ := same_matched_one_successor A P U V W L (i + 1) (9 - base)
    hA hP hU hT hR hQ hB hWV hLW (by omega) hGrowA hGrowP hAP hPU
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall nextBase nextMatch p9 nextPl nextPh0 nextState
  have backBase : 9 - (9 - base) = base := by omega
  simp only [Nat.add_assoc, backBase] at nextPorts nextRows
  refine ⟨p9, nextMatch, nextState, ?_⟩
  rcases nextPorts with normal | lower | zero
  · obtain ⟨u9, p9next, m⟩ := normal
    have q16 : Q U L (i + 2) = 16 := by
      rcases nextRows with h | h | h | h | h | h
      · exact h.2.2.2.1
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
    exact Or.inl ⟨u9, p9next, m, q16⟩
  · obtain ⟨b4, u13, p3, a9, alpha1, beta0, delta0, low1, frame13⟩ := lower
    exact Or.inr (Or.inl ⟨by omega, u13, p3, a9, alpha1, beta0, delta0, low1, frame13⟩)
  · obtain ⟨b4, u14, p4, m⟩ := zero
    exact Or.inr (Or.inr ⟨by omega, u14, p4, m⟩)
'''
prefix='''import UpperMismatchOneSuccessor
import NinePhaseElevenPorts
import UniformNineEntry

namespace P196.Research.NormalMatchedOneSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.NinePhaseElevenPorts
open P196.Research.UniformNineEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
headers=[generic_header,main_header,composite_header]
source=prefix+helpers+scalar_old+generic+scalar+'\n'+main_header+main_body+'\n'+composite_header+composite_body+'\n'+''.join('#print axioms '+h.split()[1]+'\n' for h in headers)+'end P196.Research.NormalMatchedOneSuccessor\n'
(R/'NormalMatchedOneSuccessor.lean').write_text(source)
def frame(i):
 return '(Q U L '+i+' = 9 ∧ carry (Q U L) '+i+' = 0 ∧ carry (Q U L) (L - '+i+') = 1 ∧ nextColumns (Q U L) L '+i+' = 9 ∧ carry (nextColumns (Q U L) L) '+i+' = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) '+i+' = 0)'
def state(i,nums):
 u,t,r,ul,tl,rl,uh,th,rh=nums
 return '('+' ∧ '.join([f'U {i} = {u}',f'T U L {i} = {t}',f'R U L {i} = {r}',f'carry U {i} = {ul}',f'carry (T U L) {i} = {tl}',f'carry (R U L) {i} = {rl}',f'carry U (L - ({i} + 1)) = {uh}',f'carry (T U L) (L - ({i} + 1)) = {th}',f'carry (R U L) (L - ({i} + 1)) = {rh}',frame(i)])+')'
def match(i,b):return '(A '+i+' = '+b+' + 9 * carry A (V - '+i+') ∧ carry A ('+i+' + 1) = carry A (V - '+i+'))'
numbers=[[9,9,18,16,1,0,0],[12,4,9,9,0,1,1],[13,7,14,9,1,0,1],[14,8,17,14,0,1,0],[14,8,17,15,0,1,1],[14,9,18,16,1,0,0]]
values=['U (i + 1)','T U L (i + 1)','R U L (i + 1)','Q U L (i + 1)','carry U (L - (i + 2))','carry (T U L) (L - (i + 2))','carry (R U L) (L - (i + 2))']
row_literal='('+' ∨\n      '.join('('+' ∧ '.join(v+' = '+str(n) for v,n in zip(values,row))+')' for row in numbers)+')'
def expand(h):
 h=h.replace(rows1,row_literal)
 for i in ['i','(i + 1)','(i + 2)']:
  for nums in [[1,4,9,1,1,0,1,0,1],[13,7,14,0,0,0,1,0,1]]:
   h=h.replace('StateFrame U L '+i+' '+' '.join(map(str,nums)),state(i,nums))
  for b in ['(9 - base)','base','0']:
   h=h.replace('Matched A V '+i+' '+b,match(i,b))
  h=h.replace('Frame (Q U L) L '+i,frame(i))
 h=h.replace('RunFrame U L i',state('i',[9,9,9,1,1,0,0,0,1]))
 assert not any(x in h for x in ['StateFrame','RunFrame','Matched A','OneNextRows','Frame (Q'])
 return h
audit='import NormalMatchedOneSuccessor\nnamespace P196.Research.NormalMatchedOneSuccessorAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24 P196.Research.NormalMatchedOneSuccessor\nset_option autoImplicit false\nset_option Elab.async false\n'
interfaces={}
for h in headers:
 name=h.split()[1];args=[a for g in re.findall(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*) :',h) for a in g.split()]
 interfaces[name]={'header':h,'argument_names':args,'literal_audit_header':expand(h)}
 audit+='\n'+expand(h).replace('theorem '+name,'example',1)+' := by\n  exact '+name+' '+' '.join(args)+'\n\n#print axioms '+name+'\n'
audit+='end P196.Research.NormalMatchedOneSuccessorAudit\n'
(R/'NormalMatchedOneSuccessorAudit.lean').write_text(audit)
(R/'PUBLIC_INTERFACES.json').write_text(json.dumps(interfaces,ensure_ascii=False,indent=2)+'\n')
drivers=[Path('/workspace/scratch/uniform-upper-one-successor-0001/verify_three_stages.py'),Path('/workspace/scratch/root64-nine-phase-eleven-ports/verify_three_stages.py'),Path('/workspace/scratch/root64-uniform-nine-entry/verify_three_stages.py')]
deps={}
for f in drivers:
 tree=ast.parse(f.read_text());n=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects' for t in n.targets));deps.update(ast.literal_eval(n.value))
for p in ['/workspace/scratch/uniform-upper-one-successor-0001/UpperMismatchOneSuccessor.olean','/workspace/scratch/root64-nine-phase-eleven-ports/NinePhaseElevenPorts.olean','/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.olean']:
 deps[p]=hashlib.sha256(Path(p).read_bytes()).hexdigest()
base=drivers[-1].read_text();tree=ast.parse(base);n=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects' for t in n.targets))
base=base.replace(ast.get_source_segment(base,n),'dependency_objects = '+repr(deps)).replace("module = 'UniformNineEntry'","module = 'NormalMatchedOneSuccessor'")
paths=sorted({str(Path(p).parent) for p in deps})
base=re.sub(r"env\['LEAN_PATH'\] = .*", "env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(paths)+", str(foundation_root), str(runtime/'lean4/lib/lean')])",base)
base=re.sub(r'len\(groups\)\s*==\s*\d+','len(groups)==6',base)
(R/'verify_three_stages.py').write_text(base)
(R/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
provenance={'schema':1,'reused_source':'5378cfa3c08d1027934c89ccb0f7fff143c11b24','reused_path':'research/checkpoints/f86-general-upper-mismatch-one-successor-component/UpperMismatchOneSuccessor.lean','extraction':'same_one_frame_next_rows exposes the existing future-only proof prefix and private scalar as a reusable actual-row interface. This extraction is not claimed as new mathematics.','new_mathematics':'Normal matched ancestor base4/6 refines the six future-One rows; composition with P11/base3or5 forces only nextU9, or originalbase5 nextU13/14, with exact SAME ancestor and carry conclusions.','base3_consequence':'The P11/base3 U-next1 branch must have followingU9/P9/matchedbase3/Q16.','scope':'Conditional SAME actual rows with explicit room i+2<V, no original196/global closure claim.'}
(R/'EXTRACTION_AND_NOVELTY.json').write_text(json.dumps(provenance,indent=2)+'\n')
print(json.dumps({'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'arguments':{k:len(v['argument_names']) for k,v in interfaces.items()},'dependencies':len(deps)}))
