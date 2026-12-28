from pathlib import Path
import hashlib,json,re,stat
ROOT=Path(__file__).resolve().parent
SRC=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/src/lean')
LIB=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean')
BASE=Path('/workspace/scratch/cap-complementary-literal51-projection-audit-only180/INPUT_BINDINGS.json')
def pin(path):
    size=path.stat().st_size;sha=hashlib.sha256();git=hashlib.sha1(b'blob '+str(size).encode()+b'\0')
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1048576),b''):sha.update(block);git.update(block)
    return {'bytes':size,'sha256':sha.hexdigest(),'git_blob_sha1':git.hexdigest(),'mode':'100644'}
def uncomment(s):
    out=[];i=0;depth=0;quoted=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i):depth+=1;out.extend('  ');i+=2
            elif s.startswith('-/',i):depth-=1;out.extend('  ');i+=2
            else:out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif quoted:
            out.append(s[i])
            if s[i]=='\\' and i+1<len(s):i+=1;out.append(s[i])
            elif s[i]=='"':quoted=False
            i+=1
        elif s.startswith('/-',i):depth=1;out.extend('  ');i+=2
        elif s.startswith('--',i):
            end=s.find('\n',i)
            if end<0:end=len(s)
            out.extend(' '*(end-i));i=end
        else:
            out.append(s[i])
            if s[i]=='"':quoted=True
            i+=1
    assert depth==0
    return ''.join(out)
def imports(s):
    out=[];prelude=False
    for line in uncomment(s).splitlines():
        line=line.strip()
        if not line:continue
        if line=='prelude':prelude=True;continue
        if line.startswith('import '):
            words=line[7:].split()
            assert words and all(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*',w) for w in words),line
            out.extend(words);continue
        break
    if not prelude:out.insert(0,'Init')
    return list(dict.fromkeys(out))
baseline=json.loads(BASE.read_text())
covered={x['path']:{k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']} for x in baseline['runtime_and_standard']}
covered.update({x['path']:x['binding'] for x in baseline['objects']})
graph={};todo=['Lean.Elab.Tactic.Basic','Lean.Elab.ElabRules']
while todo:
    name=todo.pop()
    if name in graph:continue
    src=SRC/(name.replace('.','/')+'.lean');obj=LIB/(name.replace('.','/')+'.olean')
    assert src.is_file() and obj.is_file(),name
    deps=imports(src.read_text())
    graph[name]={'module':name,'imports':deps,'source_path':str(src),'source_binding':pin(src),'object_path':str(obj)}
    todo.extend(deps)
additional=[];reused=[]
for name,row in sorted(graph.items()):
    obj=Path(row['object_path']);binding=pin(obj)
    assert stat.S_ISREG(obj.lstat().st_mode),obj
    item={'module':name,'path':str(obj),'binding':binding,'permissions':obj.stat().st_mode&0o777}
    if str(obj) in covered:
        assert covered[str(obj)]==binding,name;reused.append(item)
    else:additional.append(item)
report={'schema':1,'status':'PASS_READ_ONLY_DIAGNOSTIC_TACTIC_IMPORT_BINDINGS','explicit_diagnostic_imports':['Lean.Elab.Tactic.Basic','Lean.Elab.ElabRules'],'baseline_input_map':pin(BASE),'source_graph':list(graph.values()),'complete_module_count':len(graph),'existing_exact_runtime_entries':reused,'additional_runtime_objects':additional,'additional_count':len(additional),'additional_total_bytes':sum(x['binding']['bytes'] for x in additional),'native_calls':0,'source_compile_or_replay':0,'claim':'Exact read-only local source-derived import cone and physical object identities; not a claim of full5145 runtime equivalence or diagnostic execution.'}
(ROOT/'DIAGNOSTIC_TACTIC_RUNTIME.json').write_text(json.dumps(report,indent=2)+'\n')
support=['Lean/Elab/ElabRules.lean','Lean/Elab/Tactic/Basic.lean','Lean/CoreM.lean','Lean/Elab/Tactic/BuiltinTactic.lean']
rows=[]
for f in support:
    path=SRC/f;dest=ROOT/'syntax_reference'/f;dest.parent.mkdir(parents=True,exist_ok=True)
    assert not dest.exists();dest.write_bytes(path.read_bytes());rows.append({'file':'syntax_reference/'+f,'source_path':str(path),**pin(path)})
(ROOT/'SYNTAX_REFERENCE_BINDINGS.json').write_text(json.dumps({'schema':1,'files':rows,'native_calls':0,'qualification':'Local Lean4.19 implementation supplies command-elaboration, tactic execution and lifted IO syntax; the new marker declaration remains uncompiled until the reviewed diagnostic.'},indent=2)+'\n')
print(json.dumps({'status':report['status'],'modules':len(graph),'reused':len(reused),'additional':len(additional),'additional_bytes':report['additional_total_bytes'],'native_calls':0}),flush=True)
