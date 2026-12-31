from pathlib import Path
import hashlib,json,re
W=Path(__file__).resolve().parent
I=W/'input'
checks=[]
def need(name,ok,detail=None):
    checks.append({'name':name,'passed':bool(ok),'detail':detail})
    if not ok: raise AssertionError(name)
def pin(p):
    b=p.read_bytes()
    return {'path':str(p),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def exact(p,e):
    q=pin(p)
    return all(q[k]==e[k] for k in ('bytes','sha256','git_blob'))
def normal(s):return re.sub(r'\s+','',s)
m=json.loads((I/'packet_map.json').read_text())
p=json.loads((I/'dependency_plan.json').read_text())
s=(I/'BSixNineEdgeReturn.lean').read_text()
a=(I/'BSixNineEdgeReturn.full3.audit.lean').read_text()
for e in m['files']:need('packet:'+e['path'],exact(I/e['path'],e),e)
need('map_count',len(m['files'])==m['body_count']==34)
need('map_total',sum(e['bytes'] for e in m['files'])==m['total_bytes'])
need('source_identity',exact(I/'BSixNineEdgeReturn.lean',m['source']))
need('audit_identity',exact(I/'BSixNineEdgeReturn.full3.audit.lean',m['audit']))
loc=json.loads((W/'provider_source_materialization.json').read_text())
need('all132_source_locations',not loc['missing'] and len(loc['providers'])==132)
for e in loc['providers']:
    q=Path(e['path']);v=p['providers'][e['module']]
    need('provider_source:'+e['module'],exact(q,v['source']),{'path':str(q),'git_blob':v['source']['git_blob']})
    imports=re.findall(r'(?m)^import\s+([^\n]+)',q.read_text())
    need('provider_imports:'+e['module'],imports==v['imports']==e['imports'],imports)
need('target_imports',re.findall(r'(?m)^import\s+([^\n]+)',s)==p['imports'])
seen=set();active=set();order=[];roots=set()
def visit(n):
    if not n.startswith('P196.'):
        roots.add(n);assert n in ('Lean','Std');return
    if n in seen:return
    assert n in p['providers'] and n not in active,n
    active.add(n)
    for x in p['providers'][n]['imports']:visit(x)
    active.remove(n);seen.add(n);order.append(n)
for x in p['imports']:visit(x)
need('complete132_133_graph',seen==set(p['providers']) and len(seen)==p['provider_count']==132 and p['p196_graph_nodes']==133)
need('standard_roots',sorted(roots)==p['standard_roots']==['Lean','Std'])
listed=p['topological_order']+[p['module']];index={n:i for i,n in enumerate(listed)}
need('full_graph_topological_order',len(listed)==133 and set(listed)==seen|{p['module']} and all(index[d]<index[n] for n,v in p['providers'].items() for d in v['imports'] if d.startswith('P196.')) and all(index[d]<index[p['module']] for d in p['imports'] if d.startswith('P196.')))
old=json.loads(Path('/workspace/library-files/p196-root95-seven-eleven-tightening-repair-v2-5c8c105226cc/dependency_plan.json').read_text())
need('literal_inherited128_records',len(old['providers'])==128 and all(p['providers'][n]==v for n,v in old['providers'].items()))
need('four_added_accepted_providers',set(p['providers'])-set(old['providers'])==set(p['added_to_parent128']) and len(p['added_to_parent128'])==4)
helpers=json.loads((I/'literal_helpers.json').read_text());donor=(I/'reference/BFifteenTwelveNineReturn.lean').read_text()
need('exact_nine_zero_credit_helpers',len(helpers)==9 and all(h['body'] in donor and h['body'] in s and h['new_credit']==0 and h['donor']=='bbc4828a1729530db267dcb6b282e61c9a0d25e4' for h in helpers))
for e in json.loads((I/'accepted_api_bindings.json').read_text()):
    q=I/e['source_reference']['path']
    need('complete_api_header:'+e['name'],normal(e['header']) in normal(q.read_text()),e['header'])
names=['previous_seven_sixteen_eight','previous_fifteen_twelve_edge','previous_six_nine_eleven_or_twelve']
defs=['SevenSixteenEightAt','FifteenTwelveEdgeAt','SixNineEdgeAt']
need('only_three_public_theorems',re.findall(r'(?m)^theorem (\w+)',s)==names)
need('only_three_public_predicates',re.findall(r'(?m)^def (\w+)',s)==defs)
need('six_exact_source_audit_endpoints',re.findall(r'(?m)^#print axioms (.+)$',s)==re.findall(r'(?m)^#print axioms (.+)$',a)==['Direct196Overflow.BSixNineEdgeReturn.'+x for x in names+defs])
need('three_expanded_theorem_assertions',len(re.findall(r'(?m)^example : ∀',a))==3 and all((':=\n  Direct196Overflow.BSixNineEdgeReturn.'+n) in a for n in names))
need('three_definition_signatures',len(re.findall(r'(?m)^#check \(Direct196Overflow.BSixNineEdgeReturn.',a))==3)
for n in defs:
    start=s.index('def '+n);end=s.find('\n\n',start)
    block=s[start:end];body=block.split(': Prop :=',1)[1].strip()
    need('literal_predicate_body:'+n,normal(body) in normal(a) and ('Direct196Overflow.BSixNineEdgeReturn.'+n) in a)
need('three_predicate_equalities',a.count(') := rfl')==3)
need('no_hidden_namespace_variables',not re.search(r'(?m)^\s*(variable|axiom|opaque|unsafe)\b',s))
need('no_admissions_or_native_decide',not re.search(r'\b(sorry|admit|native_decide)\b',s+a))
need('no_linter_suppression',not re.search(r'set_option\s+(?:linter\.|warningAsError\s+false)',s+a))
need('private_profile_uses_two_official_names','mkPrivateNameCore `P196.Direct196Overflow.BSixNineThirdBound\n    `Direct196Overflow.BSixNineThirdBound.six_nine_nongrowing_profile' in s)
alpha=json.loads((I/'preseal_private_alpha.json').read_text());original=(I/'history/first_assembly.BSixNineEdgeReturn.lean').read_text();forward=original
for x,y in alpha['edits']:need('alpha_unique_old:'+x,forward.count(x)==1);forward=forward.replace(x,y)
need('complete_alpha_forward',forward==s)
back=s
for x,y in reversed(alpha['edits']):back=back.replace(y,x)
need('complete_alpha_inverse',back==original)
need('author_report_only',json.loads((I/'author_report.json').read_text()).get('independent',False) is not True)
scopes=[
 'Each public theorem keeps its original actual canonical row and width>=5 entry; the family cases add only their supplied binary v.',
 'Every previous_columns call retains the SAME witness, exact natural clock, own width and full forward column map.',
 'Nongrowing69 is excluded using the existing profile and actual34-high theorem at the derived SAME width, without reselecting a row.',
 'Growing69 p0 uses accepted153-third<=6 on the SAME source at its original width>=4 guard.',
 'Growing69 z0 derives SAME15128; reflection supplies width>=5 before accepted1512-gap is used.',
 'The surviving growing source is1512[17+v] with physical low111 and first two far11; its next far f stays explicit.',
 'The output18 case uses the new closed NgCell argument, not the existing inverse restricted to1..17 excluding9.',
 '7168 consumes the accepted seven-high growing predecessor with second16 and its exact own width>=5 guard.',
 '7168 inverse has low111 and far100; no7169 free-third-carry substitution is made.',
 'The SAME16189 fourth<=9 follows from its physical reverse third port0; fourth equivalence is exact.',
 'Source width6 reflects third9 to fourth9; its width7 image then violates its own central parity.',
 'When that fourth is9, source width7 violates the source own center; no new entry width premise is introduced.',
 'The complete accepted1618 predicate is attached to the SAME selected source, with no loss of its older alternatives.',
 'For151217 the coupled nongrowing fourth cell forces SAME7168fourth9/far4zero and current fourth18.',
 'The next growing step forces physical f1 and6911fourth17;6912 retains its weaker fourth>=8 consequence.',
 'The final widths>=9 and v0width>=10 use the actual two growth differences; the clock>=7 uses the retained old1618 age.',
 'No claim that894 must be nongrowing, no occurrence claim, no total6911/6912 exclusion, and no P196 verdict is made.',
 'Historical three-gate supplier qualifications and Gap accepted-prefix boundary remain literal; no provider native action is run.'
]
finding={'id':'DEDUP-1','status':'OPEN_AUTHOR_SELECTION_PENDING','kind':'REUSE_REQUIREMENT','statement':'The nine literal private helper proof/definition copies should be replaced by direct references to the already imported accepted15129 module, preserving every public type and the full audit. This is not a mathematical counterexample or a native failure.','author_notified':True}
report={'schema':'p196.six-nine-edge.independent-source-review.v1','reviewer':'/root','source_author':'/root/issue_frontier','role_disclosure':'Root suggested the two central-parity width deductions before source assembly, but authored neither this source nor its selected private alpha edits. This is a separate complete source/API review.','status':'SOURCE_API_REVIEW_WITH_DEDUP_FINDING_NATIVE_UNCALLED','source':pin(I/'BSixNineEdgeReturn.lean'),'audit':pin(I/'BSixNineEdgeReturn.full3.audit.lean'),'packet_map':pin(I/'packet_map.json'),'dependency_plan':pin(I/'dependency_plan.json'),'checks':checks,'passed':len(checks),'failed':0,'mathematical_scope_assessments':scopes,'findings':[finding],'native_actions':0,'provider_object_reads':0,'accepted_dependency_rebuilds':0,'accepted_dependency_replays':0,'p196_status':'UNDECIDED'}
(W/'review_original.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'passed':len(checks),'failed':0,'scope_assessments':len(scopes),'findings':[finding['id']],'status':report['status']},sort_keys=True))
