from pathlib import Path
import hashlib,json,re
P=Path('/workspace/scratch/494839441414/frontier_selected16_inherited_late_providers')
O=Path('/dev/shm/root_late65_peer')
checks=[]
def ck(name,value):
    checks.append({'name':name,'pass':bool(value)})
    assert value,name
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
a=json.loads((P/'COMPLETE_CALLED_API.json').read_text())
s=(P/'Terminal22Selected16InheritedLate65.lean.txt').read_text()
ck('whole new source identity',pin(s)==a['own_source'])
called=Path(a['called_source']['path']).read_text()
tree=Path(a['tree_source']['path']).read_text()
ck('whole called source identity',pin(called)==a['called_source']['pin'])
ck('whole tree source identity',pin(tree)==a['tree_source']['pin'])
ck('complete called theorem body',a['called_full_declaration'] in called)
ck('full called theorem span pin',pin(a['called_full_declaration'])==a['called_full_declaration_pin'])
rows=a['two_exact_literal_rows']
ck('exact two declared rows',rows==[[12,10,7,11,14,10,2],[12,10,7,14,16,12,11]])
body=tree.split('def tree53 : PrefixTree :=\n',1)[1].split('\ndef at53',1)[0]
literal_rows=[json.loads(m) for m in re.findall(r'\[\d+(?:,\d+)*\]',body)]
for row in rows:
    ck('literal node '+str(row),row in literal_rows)
ck('target membership definition','def at53 : List (List Nat) := members tree53' in tree)
ck('exact actual endpoint use','width rows hc b hb hw7 (stopped53_subset _ h)' in s)
ck('same phase53 depth7','(rows.getD (b+53) []).take 7∉stopped53' in s)
ck('no proof holes or extra axioms',not re.search(r'\b(sorry|admit|axiom|native_decide)\b',re.sub(r'^#print axioms.*$','',s,flags=re.M)))
ck('two public prints',re.findall(r'^#print axioms (\S+)$',s,re.M)==['stopped53_subset','caps_excludes_stopped53'])
out={'schema':'p196-two-inherited-late65-independent-source-comparison-v1','checks_passed':len(checks),'checks':checks,'source':a['own_source'],'called_source':a['called_source']['pin'],'tree_source':a['tree_source']['pin'],'literal_rows':rows,'tree_literal_count':len(literal_rows),'Lean_invocations':0,'model_or_query_calls':0}
(O/'COMPARISON.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'literal_rows':len(rows),'tree_rows':len(literal_rows)}))
