from pathlib import Path
import ast,json,re,hashlib
r=Path(__file__).resolve().parent
module='SixteenNineMatchedExitRestriction'
f=r/'FINAL_PROOF.lean.txt'
s=f.read_text().replace('simpa only [HighExitBad,q,Nat.reduceEqDiff, false_and, false_or, true_and, not_or] using restriction','simpa [HighExitBad,q] using restriction')
f.write_text(s)
parts=json.loads((r/'ASSEMBLY_RECIPE.json').read_text())['parts']
(r/(module+'.lean')).write_text('\n\n'.join((r/p).read_text().rstrip() for p in parts)+'\n')
base=Path('/home/agent/uniform-zero-low-fourteen-transition-0001')
audit=(base/'prepare_audit.py').read_text().replace("module='ZeroLowFourteenTransition'",f"module='{module}'").replace('ZeroFourteenNextRows','SixteenExitNextRows').replace('P196.Research.ZeroLowFourteenTransition','P196.Research.SixteenNineMatchedExitRestriction')
(r/'prepare_audit.py').write_text(audit)
driver=(base/'verify_three_stages.py').read_text()
tree=ast.parse(driver)
deps=next(ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects' for t in n.targets))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
deps[str(base/'ZeroLowFourteenTransition.olean')]=sha(base/'ZeroLowFourteenTransition.olean')
other=Path('/workspace/scratch/root64-frame-high-exit-next-0001')
record=json.loads((other/'LEAN_VERIFICATION.json').read_text())
for p,b in record['dependency_objects_before'].items():
 if p in deps:assert deps[p]==b['sha256']
 deps[p]=b['sha256']
deps[str(other/'FrameHighExitNext.olean')]=sha(other/'FrameHighExitNext.olean')
for p,h in deps.items():assert sha(p)==h
lines=driver.splitlines()
for i,l in enumerate(lines):
 if l.startswith('dependency_objects = '):lines[i]='dependency_objects = '+repr(deps)
 if l.startswith("module = "):lines[i]="module = "+repr(module)
 if l.startswith("env['LEAN_PATH'] = "):lines[i]="env['LEAN_PATH'] = os.pathsep.join([str(root), *"+repr(list(dict.fromkeys(str(Path(p).parent) for p in deps)))+", str(foundation_root), str(runtime/'lean4/lib/lean')])"
driver='\n'.join(lines)+'\n'
driver=driver.replace('assert len(groups)==6','assert len(groups)==4')
(r/'verify_three_stages.py').write_text(driver)
(r/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
print(json.dumps({'dependencies':len(deps),'module':module}))
