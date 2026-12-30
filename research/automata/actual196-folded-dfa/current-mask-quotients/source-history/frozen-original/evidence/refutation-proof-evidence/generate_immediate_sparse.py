from pathlib import Path
import json,hashlib
R=Path('/tmp/p196-r532');E=R/'refutation-proof-evidence';O=R/'lean/P196/FoldedDFAMonitor'
source=json.loads((E/'generation.json').read_text())
def word(s):return [ord(c)-97 for c in s[:-1]],None if s[-1]=='A' else 2*(ord(s[-1])-66)
def lw(w):return '⟨['+','.join(map(str,w[0]))+'], '+('none' if w[1] is None else 'some '+str(w[1]))+'⟩'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
manifest={'scope':'Sparse exact-used-edge exclusions for31 new learned matrices, with arbitrary unlisted edges and final bits. Only95→126 new arithmetic;0→95 reused. Full-matrix Lean drafts are superseded.','cases':[]}
for case in source['cases']:
 i=case['round'];n=case['states'];p=Path(case['matrix']);assert sha(p)==case['matrix_sha256']
 lines=p.read_text().splitlines();rows=[list(map(int,l.split())) for l in lines[1:]];assert int(lines[0])==n
 initial=Path(str(p).replace('.saturated.dfa','.initial.dfa'));initial_rows=[list(map(int,l.split())) for l in initial.read_text().splitlines()[1:]]
 assert [r[1:] for r in rows]==[r[1:] for r in initial_rows]
 actual=word(case['actual']);bad=word(case['alias']);traces=[];edges={};bind={}
 for prefix in [actual[0],bad[0]]:
  q=0;trace=[]
  for x in prefix:
   target=rows[q][x+1];edges[q,x]=target;bind[q]={'line_number':q+2,'literal_row':rows[q],'raw_line':lines[q+1]};trace.append((x,target));q=target
  assert q==case['collision_state'];traces.append(trace)
 ed=sorted((s,x,t) for (s,x),t in edges.items());tr=lambda t:'['+','.join(f'({x},{q})' for x,q in t)+']'
 replacements={'ROUND':f'Round{i:03}','MATRIX_SHA':sha(p),'EDGE_DATA':'['+','.join('⟨'+','.join(map(str,e))+'⟩' for e in ed)+']','ACTUAL_WORD':lw(actual),'BAD_WORD':lw(bad),'LEFT_TRACE':tr(traces[0]),'RIGHT_TRACE':tr(traces[1]),'BAD_STEPS':'[]','STATE_COUNT':str(n)}
 text=(E/'sparse_template.lean.in').read_text().replace('import P196.FoldedDFAMonitor.CurrentMaskRefutationsSparse','import P196.FoldedDFAMonitor.CurrentMaskRefutationsOrbit126').replace('Fusion196.initial_accept M hc seed actual','CurrentMaskRefutations.actual_accepted M hc seed actual').replace('The terminating alias\nwas recorded numerically in historical round3 native searches; this file\nsupplies its finite Lean replay and the new learned-matrix exclusion.','The immediate forbidden alias is checked using the accepted original\nforbidden-pattern predicate; this file supplies the learned-matrix exclusion.')
 for k,v in replacements.items():text=text.replace(k,v)
 module=f'CurrentMaskRefutationsRound{i:03}';f=O/(module+'.lean');f.write_text(text)
 manifest['cases'].append(dict(case,lean_module='P196.FoldedDFAMonitor.'+module,lean_source_sha256=sha(f),initial_matrix_sha256=sha(initial),initial_saturated_transition_equality=True,edges=ed,source_row_bindings=bind,left_trace=traces[0],right_trace=traces[1]))
(E/'immediate_sparse_generation.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'generated':len(manifest['cases']),'edge_counts':[len(c['edges']) for c in manifest['cases']]}))
