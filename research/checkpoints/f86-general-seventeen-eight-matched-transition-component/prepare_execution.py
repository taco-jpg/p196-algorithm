from pathlib import Path
import ast,re,json,hashlib
r=Path(__file__).resolve().parent;m='SeventeenEightMatchedTransition';parent=Path('/home/agent/uniform-sixteen-nine-matched-exit-0001')
parts=['SOURCE_PREFIX.lean.txt','SCALARS.lean.txt','FUTURE_PROOF.lean.txt','FINAL_PROOF.lean.txt','ADDITIONAL_SCALAR.lean.txt','ADDITIONAL_THEOREM.lean.txt','END.lean.txt']
(r/'END.lean.txt').write_text('#print axioms same_next_carries_111_reflected_111_rows\n#print axioms same_seventeen_eight_matched_six_transition\n#print axioms same_seventeen_eight_matched_six_excludes_fourteen\nend P196.Research.'+m+'\n')
s='\n\n'.join((r/p).read_text().rstrip()for p in parts)+'\n';(r/(m+'.lean')).write_text(s)
(r/'ASSEMBLY_RECIPE.json').write_text(json.dumps({'parts':parts,'separator':'\n\n','strip':'rstrip each; final LF'},indent=2)+'\n')
audit=(parent/'prepare_audit.py').read_text().replace('SixteenNineMatchedExitRestriction',m).replace('SixteenExitNextRows','SeventeenEightNextRows');(r/'prepare_audit.py').write_text(audit)
driver=(parent/'verify_three_stages.py').read_text();node=next(n for n in ast.parse(driver).body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id=='dependency_objects'for t in n.targets));deps=ast.literal_eval(node.value)
p=parent/'SixteenNineMatchedExitRestriction.olean';deps[str(p)]=hashlib.sha256(p.read_bytes()).hexdigest()
for p,h in deps.items():assert hashlib.sha256(Path(p).read_bytes()).hexdigest()==h
lines=driver.splitlines()
for i,l in enumerate(lines):
 if l.startswith('module = '):lines[i]='module = '+repr(m)
 if l.startswith('dependency_objects = '):lines[i]='dependency_objects = '+repr(deps)
 if l.startswith("env['LEAN_PATH'] = "):lines[i]="env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(list(dict.fromkeys(str(Path(p).parent)for p in deps)))+", str(foundation_root), str(runtime/'lean4/lib/lean')])"
(r/'verify_three_stages.py').write_text(('\n'.join(lines)+'\n').replace('len(groups)==4','len(groups)==6'));(r/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
print(json.dumps({'source_bytes':len(s.encode()),'dependencies':len(deps)}))
