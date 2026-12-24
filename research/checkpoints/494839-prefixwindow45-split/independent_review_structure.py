"""Independent text and module-boundary review; no Lean/predicate execution."""
from pathlib import Path
import hashlib, json, re

src = Path('/workspace/scratch/494839441414/p196_prefixwindow45_split_design')
out = Path(__file__).resolve().parent
H = lambda b: hashlib.sha256(b if isinstance(b, bytes) else b.encode()).hexdigest()
original = (src/'original/PrefixWindow45.lean.txt').read_text()
assert H(original) == '3c80d653b7de6391fc85e395b9c56c25c4807584fb584276161e798a77097d12'
paths = sorted((src/'candidate/P196/W20ScalarT240').glob('*.lean.txt'))
assert len(paths) == 7
texts = {p.name.removesuffix('.lean.txt'):p.read_text() for p in paths}
base = 'P196.W20ScalarT240.'
facade = 'PrefixWindow45'
data = facade+'Data'
groups = {
 'checked45_4': 'PrefixWindow45Phase45Head4',
 'checked45_9': 'PrefixWindow45Phase45Head9',
 'checked46_9': 'PrefixWindow45Phase46',
 'checked47_13': 'PrefixWindow45Phase47',
 'checked48_7': 'PrefixWindow45Phase48',
}
assert set(texts) == {facade,data,*groups.values()}
def without_comments(text):
    # No nested comments occur in these exact sources.
    old = None
    while old != text:
        old = text
        text = re.sub(r'/\-(?:(?!/\-|\-/).)*\-/','',text,flags=re.S)
    assert '/-' not in text and '-/' not in text
    return re.sub(r'--[^\n]*','',text)
def decls(text):
    text = without_comments(text)
    matches = list(re.finditer(r'^(private )?(def|theorem) ([A-Za-z0-9_]+)\b',text,re.M))
    answer = {}
    for i,m in enumerate(matches):
        end = matches[i+1].start() if i+1<len(matches) else len(text)
        chunk = text[m.start():end]
        chunk = re.split(r'^#print axioms|^end W20ScalarT240\.PrefixWindow45',chunk,maxsplit=1,flags=re.M)[0].strip()
        key=m.group(3)
        assert key not in answer
        answer[key]={'private':bool(m.group(1)),'kind':m.group(2),'text':chunk}
    return answer
old=decls(original)
new={}
locations={}
for module,text in texts.items():
    for name,value in decls(text).items():
        assert name not in new, ('duplicate declaration',name)
        new[name]=value
        locations[name]=module
assert set(old)==set(new)
visibility_changes=[]
for name,a in old.items():
    b=new[name]
    assert a['kind']==b['kind']
    if name in groups:
        assert a['private'] and not b['private']
        assert b['text']==a['text'].removeprefix('private '), name
        assert locations[name]==groups[name]
        visibility_changes.append(name)
    else:
        assert a==b, name
leaves=sorted(n for n in old if re.fullmatch(r'checked(?:45_[49]|46_9|47_13|48_7)_a\d{2}',n))
assert len(leaves)==95
for aggregate,module in groups.items():
    expected={f'{aggregate}_a{i:02d}' for i in range(19)}
    assert {n for n in leaves if locations[n]==module}==expected
    assert all(new[n]['private'] for n in expected)
public=sorted(n for n,d in old.items() if d['kind']=='theorem' and not d['private'])
assert len(public)==10
assert all(locations[n]==facade for n in public)
definitions=sorted(n for n,d in old.items() if d['kind']=='def')
assert len(definitions)==11
assert all(locations[n]==data for n in definitions)
private_cross_refs=[]
for n,d in new.items():
    if d['private']:
        for m,t in texts.items():
            if m!=locations[n] and re.search(r'\b'+re.escape(n)+r'\b',without_comments(t)):
                private_cross_refs.append({'declaration':n,'source':locations[n],'reference_module':m})
assert not private_cross_refs,private_cross_refs
imports={}
for m,t in texts.items():
    clean=without_comments(t)
    imports[m]=re.findall(r'^import ([\w.]+)$',clean,re.M)
    assert re.findall(r'^namespace (.*)$',clean,re.M)==['W20ScalarT240.PrefixWindow45']
    assert re.findall(r'^end (.*)$',clean,re.M)==['W20ScalarT240.PrefixWindow45']
    assert re.findall(r'^set_option (.*)$',clean,re.M)==[
      'autoImplicit false','Elab.async false','maxHeartbeats 12000000','maxRecDepth 100000']
assert imports[data]==[base+'ExceptionalPrefix']
for m in groups.values():
    assert imports[m]==[base+data]
assert imports[facade]==[base+m for m in groups.values()]
names=[base+m for m in texts]
proper_prefix_pairs=[(a,b) for a in names for b in names if a!=b and b.split('.')[:len(a.split('.'))]==a.split('.')]
assert not proper_prefix_pairs
seen=set()
def visit(m,stack=()):
    assert m not in stack,('cycle',stack,m)
    if m in seen:return
    seen.add(m)
    for dependency in imports[m]:
        if dependency.removeprefix(base) in texts:
            visit(dependency.removeprefix(base),stack+(m,))
visit(facade)
assert seen==set(texts)
old_prints=re.findall(r'^#print axioms (.*)$',original,re.M)
assert re.findall(r'^#print axioms (.*)$',texts[facade],re.M)==old_prints
assert len(old_prints)==10
assert original.count('by decide +kernel')==sum(t.count('by decide +kernel') for t in texts.values())==101
manifest=json.loads((src/'MANIFEST.json').read_text())
files={}
for m,t in texts.items():
    p='candidate/P196/W20ScalarT240/'+m+'.lean.txt'
    expected=manifest['files'][p]
    assert H(t)==expected['sha256']
    assert len(t.encode())==expected['bytes']
    files[base+m]={'sha256':H(t),'bytes':len(t.encode()),'kernel_decide_blocks':t.count('by decide +kernel'),'imports':imports[m]}
r={
 'schema':1,
 'result':'STATIC_STRUCTURAL_PASS_NOT_LEAN_OR_RESOURCE_VERDICT',
 'original':{'git_blob':'c784949c725b1b9cf1ed47479e3fc56bda45e789','sha256':H(original),'bytes':len(original.encode())},
 'candidate_index_git_blob':'aa242442c948d2f4f856385c36d72ded92e71164',
 'candidate_manifest_git_blob':'8809e9f0b8d470620b767e7eb3c01ac8453793af',
 'candidate_manifest_sha256':H((src/'MANIFEST.json').read_bytes()),
 'declarations_preserved':len(old),
 'definition_count':len(definitions),'definitions':definitions,
 'private_leaf_count':len(leaves),
 'public_theorem_count':len(public),'original_public_theorems':public,
 'exact_visibility_changes':sorted(visibility_changes),
 'other_statements_and_bodies_changed':0,
 'private_cross_module_references':private_cross_refs,
 'module_name_proper_prefix_pairs':proper_prefix_pairs,
 'dependency_graph_acyclic':True,
 'all_support_modules_reachable_from_original_facade':True,
 'unchanged_public_axiom_prints':old_prints,
 'closed_decide_kernel_blocks_original_and_total':101,
 'files':files,
 'checker_reference':{
  'repository':'leanprover/lean4checker','ref':'v4.19.0','path':'Main.lean',
  'git_blob':'c7a73b69eb03b5d710975104fc8e0c98d99c7964',
  'module_selection':'target.isPrefixOf m on Lean.Name (line 85)',
  'replay_scope':'replayFromImports imports dependencies then replays mod.constNames/mod.constants (lines 14-27)',
  'conclusion':'Flat sibling module names do not make the facade target select the six support modules by proper module prefix.'
 },
 'budget_reference':{
  'repository_agents_git_blob':'526b15c0b51a0ef963b277b31cdbce192c4a4da1',
  'per_file_memory_gib':8,'per_file_minutes':20,
  'compile_or_replay_measurement_performed':False,
  'resource_compliance_proved':False
 },
 'limitations':[
  'Source relocation changes defining modules, private generated names, object files and dependency keys; old monolithic acceptance is not acceptance of this candidate.',
  'All six support modules, changed facade and affected importer closure require the canonical source-bound build, official replay and axiom audits.',
  'No compile or per-file runtime/memory verdict is inferred from preserving proof bodies or dividing their source.',
  'No finite predicate, mathematical census, native query, solver, propagation, or constructor mutation was executed.'
 ],
 'source_edits_performed':False,
 'finite_predicates_executed':0,
 'lean_processes_started':0
}
out.mkdir(parents=True,exist_ok=True)
receipt=json.dumps(r,indent=2,ensure_ascii=False)+'\n'
(out/'REVIEW.json').write_text(receipt)
print(json.dumps({'result':r['result'],'declarations_preserved':len(old),'private_leaves':len(leaves),'public_theorems':len(public),'definitions':len(definitions),'private_visibility_changes':len(visibility_changes),'review_sha256':H(receipt),'review_bytes':len(receipt.encode()),'review_path':str(out/'REVIEW.json')},indent=2))

