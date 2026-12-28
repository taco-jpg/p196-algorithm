from pathlib import Path
import ast,hashlib,json,re
R=Path(__file__).resolve().parent
prior=Path('/workspace/scratch/root64-normal-matched-one-successor')
interfaces=json.loads((prior/'PUBLIC_INTERFACES.json').read_text())
room_header='''theorem matched_terminal_room
    (A : Nat → Nat) (V i base : Nat)
    (hi : i < V) (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1)
    (hMatch : Matched A V i base) : i + 1 < V'''
room_body=''' := by
  have first : carry A 1 = 0 := by
    change (A 0 + 0) / 10 = 0
    exact Nat.div_eq_of_lt (by omega)
  have notLast : i + 1 ≠ V := by
    intro edge
    have reflectedIndex : V - i = 1 := by omega
    have same := hMatch.2
    rw [edge, reflectedIndex, hGrowA, first] at same
    omega
  omega
'''
wrapper_header=interfaces['same_eleven_one_successor']['header'].replace('theorem same_eleven_one_successor','theorem same_eleven_one_successor_with_boundary',1).replace('(hi : i + 2 < V)','(hi : i < V)').replace('    (hBase : base = 3 ∨ base = 5)','    (hA0 : A 0 ≤ 9) (hBase : base = 3 ∨ base = 5)',1).replace('    P (i + 1) = 9 ∧ Matched','    i + 2 < V ∧ P (i + 1) = 9 ∧ Matched',1)
wrapper_body=''' := by
  have firstRoom := matched_terminal_room A V i base hi hA0 hGrowA hMatch
  have ports := same_phase_eleven_ports A P U V W i base hA hP hWV firstRoom
    hGrowA hGrowP hAP hPU hBase hMatch.1 hMatch.2 hPi
  obtain ⟨_, balance, matched, _, _⟩ := ports.2.1 hOne
  have nextMatch : Matched A V (i + 1) (9 - base) := ⟨by omega, matched⟩
  have secondRoom := matched_terminal_room A V (i + 1) (9 - base) firstRoom hA0 hGrowA nextMatch
  have room : i + 2 < V := by simpa only [Nat.add_assoc] using secondRoom
  exact ⟨room, same_eleven_one_successor A P U V W L i base hA hP hU hT hR hQ hB
    hWV hLW room hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hBase hMatch hPi hRun hOne⟩
'''
entry=Path('/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.lean').read_text()
old_header='theorem same_u26_nine_enters_uniform_phase'+entry.split('theorem same_u26_nine_enters_uniform_phase',1)[1].split(' := by',1)[0]
actual_header=old_header.rsplit(' :\n',1)[0].replace('same_u26_nine_enters_uniform_phase','same_u26_nine_u28_one_complete_successor',1)
actual_header=actual_header.replace('(hU26 : U 26 = 9)','(hU26 : U 26 = 9) (hOne : U 28 = 1)',1)+''' :
    30 ≤ V ∧ 32 ≤ L ∧ P 28 = 9 ∧ carry A 29 = carry A (V - 28) ∧
    StateFrame U L 28 1 4 9 1 1 0 1 0 1 ∧
    ((P 25 = 2 ∧ A 28 = 4 + 9 * carry A (V - 28)) ∨
     (P 25 = 11 ∧ A 28 = 6 + 9 * carry A (V - 28))) ∧
    ((U 29 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧ carry A 30 = carry A (V - 29) ∧
       ((P 25 = 2 ∧ A 29 = 5 + 9 * carry A (V - 29)) ∨
        (P 25 = 11 ∧ A 29 = 3 + 9 * carry A (V - 29)))) ∨
     (P 25 = 2 ∧ U 29 = 13 ∧ P 29 = 3 ∧ A 29 = 9 ∧
       carry A (V - 28) = 1 ∧ carry A (V - 29) = 0 ∧ carry A (V - 30) = 0 ∧
       carry A 30 = 1 ∧ StateFrame U L 29 13 7 14 0 0 0 1 0 1) ∨
     (P 25 = 2 ∧ U 29 = 14 ∧ P 29 = 4 ∧ Matched A V 29 0))'''
entry_args=[a for g in re.findall(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*) :',old_header) for a in g.split()]
actual_body=''' := by
  obtain ⟨v29, l31, p27, _, al28, run27, cases⟩ :=
    same_u26_nine_enters_uniform_phase '''+' '.join(entry_args)+'''
  have a0 : A 0 ≤ 9 := by omega
  rcases cases with ⟨p25two, a5⟩ | ⟨p25eleven, a3⟩
  · have match27 : Matched A V 27 5 := ⟨a5, al28⟩
    obtain ⟨room, p28, match28, state28, ports⟩ := same_eleven_one_successor_with_boundary
      A P U V W L 27 5 hA hP hU hT hR hQ hB hWV hLW (by omega)
      hGrowA hGrowP hAP hPU hcU hcT hcR hcQ hcB hcC hsmall a0 (Or.inr rfl) match27 p27 run27 hOne
    refine ⟨by omega, by omega, p28, match28.2, state28, Or.inl ⟨p25two, match28.1⟩, ?_⟩
    rcases ports with normal | lower | zero
    · obtain ⟨u9, p9, match29, q16⟩ := normal
      exact Or.inl ⟨u9, p9, q16, match29.2, Or.inl ⟨p25two, match29.1⟩⟩
    · obtain ⟨_, u13, p3, a9, alpha1, beta0, delta0, low1, state29⟩ := lower
      exact Or.inr (Or.inl ⟨p25two, u13, p3, a9, alpha1, beta0, delta0, low1, state29⟩)
    · obtain ⟨_, u14, p4, match29⟩ := zero
      exact Or.inr (Or.inr ⟨p25two, u14, p4, match29⟩)
  · have match27 : Matched A V 27 3 := ⟨a3, al28⟩
    obtain ⟨room, p28, match28, state28, ports⟩ := same_eleven_one_successor_with_boundary
      A P U V W L 27 3 hA hP hU hT hR hQ hB hWV hLW (by omega)
      hGrowA hGrowP hAP hPU hcU hcT hcR hcQ hcB hcC hsmall a0 (Or.inl rfl) match27 p27 run27 hOne
    refine ⟨by omega, by omega, p28, match28.2, state28, Or.inr ⟨p25eleven, match28.1⟩, ?_⟩
    rcases ports with normal | lower | zero
    · obtain ⟨u9, p9, match29, q16⟩ := normal
      exact Or.inl ⟨u9, p9, q16, match29.2, Or.inr ⟨p25eleven, match29.1⟩⟩
    · have impossible := lower.1
      omega
    · have impossible := zero.1
      omega
'''
prefix='''import NormalMatchedOneSuccessor

namespace P196.Research.UniformOneBoundary
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.NinePhaseElevenPorts P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
headers=[room_header,wrapper_header,actual_header]
source=prefix+room_header+room_body+'\n'+wrapper_header+wrapper_body+'\n'+actual_header+actual_body+'\n'+''.join('#print axioms '+h.split()[1]+'\n' for h in headers)+'end P196.Research.UniformOneBoundary\n'
(R/'UniformOneBoundary.lean').write_text(source)
def frame(i):
 return '(Q U L '+i+' = 9 ∧ carry (Q U L) '+i+' = 0 ∧ carry (Q U L) (L - '+i+') = 1 ∧ nextColumns (Q U L) L '+i+' = 9 ∧ carry (nextColumns (Q U L) L) '+i+' = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) '+i+' = 0)'
def state(i,nums):
 u,t,r,ul,tl,rl,uh,th,rh=nums
 return '('+' ∧ '.join([f'U {i} = {u}',f'T U L {i} = {t}',f'R U L {i} = {r}',f'carry U {i} = {ul}',f'carry (T U L) {i} = {tl}',f'carry (R U L) {i} = {rl}',f'carry U (L - ({i} + 1)) = {uh}',f'carry (T U L) (L - ({i} + 1)) = {th}',f'carry (R U L) (L - ({i} + 1)) = {rh}',frame(i)])+')'
def match(i,b):return '(A '+i+' = '+b+' + 9 * carry A (V - '+i+') ∧ carry A ('+i+' + 1) = carry A (V - '+i+'))'
def expand(h):
 for i in ['i','(i + 1)','(i + 2)','28','29']:
  for nums in [[1,4,9,1,1,0,1,0,1],[13,7,14,0,0,0,1,0,1]]:
   h=h.replace('StateFrame U L '+i+' '+' '.join(map(str,nums)),state(i,nums))
  for b in ['(9 - base)','base','0']:
   h=h.replace('Matched A V '+i+' '+b,match(i,b))
  h=h.replace('Frame (Q U L) L '+i,frame(i))
 h=h.replace('RunFrame U L i',state('i',[9,9,9,1,1,0,0,0,1]))
 assert not any(x in h for x in ['StateFrame','RunFrame','Matched A','Frame (Q'])
 return h
audit='import UniformOneBoundary\nnamespace P196.Research.UniformOneBoundaryAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24 P196.Research.UniformOneBoundary\nset_option autoImplicit false\nset_option Elab.async false\n'
out={}
for h in headers:
 name=h.split()[1];args=[a for g in re.findall(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*) :',h) for a in g.split()]
 out[name]={'header':h,'argument_names':args,'literal_audit_header':expand(h)}
 audit+='\n'+expand(h).replace('theorem '+name,'example',1)+' := by\n  exact '+name+' '+' '.join(args)+'\n\n#print axioms '+name+'\n'
audit+='end P196.Research.UniformOneBoundaryAudit\n'
(R/'UniformOneBoundaryAudit.lean').write_text(audit)
(R/'PUBLIC_INTERFACES.json').write_text(json.dumps(out,ensure_ascii=False,indent=2)+'\n')
base=(prior/'verify_three_stages.py').read_text();tree=ast.parse(base);n=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects' for t in n.targets));deps=ast.literal_eval(n.value)
deps[str(prior/'NormalMatchedOneSuccessor.olean')]='1efa6282298b35b25aeea5e86472f3d0b40d50c8c7ab4c6c1d67bc7f2b63bce7'
base=base.replace(ast.get_source_segment(base,n),'dependency_objects = '+repr(deps)).replace("module = 'NormalMatchedOneSuccessor'","module = 'UniformOneBoundary'")
paths=sorted({str(Path(p).parent) for p in deps})
base=re.sub(r"env\['LEAN_PATH'\] = .*","env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(paths)+", str(foundation_root), str(runtime/'lean4/lib/lean')])",base)
(R/'verify_three_stages.py').write_text(base);(R/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
(R/'ORIGINAL49_INTERFACE_PRESERVATION.json').write_text(json.dumps({'original_source':'15ea64a76d9641bc547817268a071e334e83b16a','original_header':old_header,'original49_argument_names':entry_args,'new50_argument_names':out['same_u26_nine_u28_one_complete_successor']['argument_names'],'only_added_assumption':'hOne : U 28 = 1','added_width_assumptions':0,'width_conclusion':'30 ≤ V and32 ≤ L, derived from retainedA0=9 and actual matched carries'},ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'arguments':{k:len(v['argument_names']) for k,v in out.items()},'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode()),'dependencies':len(deps),'all_original49_retained':out['same_u26_nine_u28_one_complete_successor']['argument_names'][:-1]==entry_args}))
