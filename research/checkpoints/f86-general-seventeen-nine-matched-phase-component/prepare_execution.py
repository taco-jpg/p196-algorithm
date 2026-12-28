from pathlib import Path
import ast,re,json,hashlib
r=Path(__file__).resolve().parent;m='SeventeenNineMatchedPhase';parent=Path('/home/agent/uniform-seventeen-eight-matched-0001')
old=(parent/'FINAL_PROOF.lean.txt').read_text().split(' := by',1)[0];depth=0
for j,c in enumerate(old):
 if c=='(':depth+=1
 elif c==')':depth-=1
 elif c==':'and depth==0:params=old[:j];break
else:raise ValueError('colon')
fifteen=params.replace('same_seventeen_eight_matched_six_transition','same_fifteen_six_matched_three_impossible').replace('(hPi : P i = 8)','(hPi : P i = 6)').replace('(hMatch : Matched A V i 6)','(hMatch : Matched A V i 3)').replace('StateFrame U L i 17 16 14 1 1 0 1 1 1','StateFrame U L i 15 11 4 1 1 1 0 1 0')+': False'+(r/'FIFTEEN_OBSTRUCTION_BODY.lean.txt').read_text()
main=params.replace('same_seventeen_eight_matched_six_transition','same_seventeen_nine_matched_three_transition').replace('(hPi : P i = 8)','(hPi : P i = 9)').replace('(hPl : carry P i = 0)','(hPl : carry P i = 0)\n    (hPh : carry P (W - i) = 0)').replace('(hMatch : Matched A V i 6)','(hMatch : Matched A V i 3)').replace('StateFrame U L i 17 16 14 1 1 0 1 1 1','StateFrame U L i 17 16 14 1 1 1 1 1 0')+':\n'+(r/'FINAL_CONCLUSION.lean.txt').read_text().rstrip()+(r/'FINAL_BODY.lean.txt').read_text()
(r/'FIFTEEN_THEOREM.lean.txt').write_text(fifteen);(r/'FINAL_THEOREM.lean.txt').write_text(main)
(r/'HEADER_PROVENANCE.json').write_text(json.dumps({'source':'reference/Previous.lean','before':params,'fifteen_header':fifteen.split(' := by',1)[0],'main_header':main.split(' := by',1)[0],'qualification':'Existing SAME-history telescope reused with explicitly selected current P, matched base and StateFrame; only the main adds the actual reflected P cut already provided by the predecessor result. No public next-row membership assumption.'},indent=2)+'\n')
parts=['SOURCE_PREFIX.lean.txt','SCALARS.lean.txt','FUTURE_PROOF.lean.txt','FIFTEEN_THEOREM.lean.txt','FINAL_THEOREM.lean.txt','END.lean.txt']
(r/'END.lean.txt').write_text('#print axioms same_next_carries_111_reflected_110_rows\n#print axioms same_fifteen_six_matched_three_impossible\n#print axioms same_seventeen_nine_matched_three_transition\nend P196.Research.'+m+'\n')
s='\n\n'.join((r/p).read_text().rstrip()for p in parts)+'\n';(r/(m+'.lean')).write_text(s)
(r/'ASSEMBLY_RECIPE.json').write_text(json.dumps({'parts':parts,'separator':'\n\n','strip':'rstrip each; final LF'},indent=2)+'\n')
audit=(parent/'prepare_audit.py').read_text().replace('SeventeenEightMatchedTransition',m).replace('SeventeenEightNextRows','SeventeenNineNextRows');(r/'prepare_audit.py').write_text(audit)
driver=(parent/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));deps=ast.literal_eval(node.value)
p=parent/'SeventeenEightMatchedTransition.olean';deps[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
for p,h in deps.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
lines=driver.splitlines()
for i,l in enumerate(lines):
 if l.startswith('module = '):lines[i]='module = '+repr(m)
 if l.startswith('dependency_objects = '):lines[i]='dependency_objects = '+repr(deps)
 if l.startswith("env['LEAN_PATH'] = "):lines[i]="env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(list(dict.fromkeys(str(Path(p).parent)for p in deps)))+", str(foundation_root), str(runtime/'lean4/lib/lean')])"
(r/'verify_three_stages.py').write_text('\n'.join(lines)+'\n');(r/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'dependencies':len(deps)}))
