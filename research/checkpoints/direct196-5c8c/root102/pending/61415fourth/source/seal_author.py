"""Read-only text/API/identity checks. This never invokes Lean or reads objects."""
from pathlib import Path
import hashlib,json,re

ROOT=Path(__file__).resolve().parent
NS='Direct196Overflow.BSixFourteenFifteenFourth'
MODULE='P196.'+NS
SOURCE='BSixFourteenFifteenFourth.lean'
AUDIT='BSixFourteenFifteenFourth.full6.audit.lean'
def read(p):return (ROOT/p).read_text()
def data(p):return json.loads(read(p))
def ident(b):
    if isinstance(b,str):b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def write(p,obj):
    (ROOT/p).write_text(json.dumps(obj,indent=2,ensure_ascii=False)+'\n')
def same(a,b):
    return (a['bytes'],a['sha256'],a.get('git_blob',a.get('blob')))==(b['bytes'],b['sha256'],b.get('git_blob',b.get('blob')))
def declaration(s,name,kind):
    start=s.index(kind+' '+name)
    m=re.search(r'^(?:private theorem|private def|theorem|def|end |#print|/--)',s[start+1:],re.M)
    return s[start:start+1+m.start() if m else len(s)].rstrip()

checks=[]
def check(name,ok,evidence=None):
    checks.append({'name':name,'pass':bool(ok),'evidence':evidence})
    if not ok:raise AssertionError(name)

s=read(SOURCE);a=read(AUDIT);types=data('public_types.json');plan=data('dependency_plan.json')
inverse=data('definition_inverse.json');observations=data('provider_source_observations.json')
check('selected source exact published identity',ident(s)=={'bytes':18426,'sha256':'bc368d639c75e49463b8314c85fd192e912e362a0c5cc5236861392bef1f7987','git_blob':'bdf922068a9a92f43fce354e9b03fa05fa4857c3'})
check('selected audit exact published identity',ident(a)=={'bytes':7032,'sha256':'871f0fbeacce31a3b5b1642c908e9219df650c47377a49c7e414fa8d1b75dc49','git_blob':'bec184e2fbdaf9b1c13cc4e71a1fa55701c049ce'})
check('six actual public theorems',len(re.findall(r'^theorem ',s,re.M))==6)
check('two actual public predicates',len(re.findall(r'^def ',s,re.M))==2)
check('eight source axiom prints',len(re.findall(r'^#print axioms ',s,re.M))==8)
check('eight complete audit axiom prints',len(re.findall(r'^#print axioms ',a,re.M))==8)
check('eight typed audit examples',len(re.findall(r'^example ',a,re.M))==8)
check('two anonymous definition signatures',len(re.findall(r'^#check ',a,re.M))==2 and ' : ∀ ' not in a)
check('no unavailable by_contra',not re.search(r'\bby_contra\b',s))
check('no admission or new axiom',not re.search(r'\b(sorry|admit|native_decide)\b|^axiom\s',s,re.M))
check('no new previous_columns selection',not re.search(r'\bprevious_columns\b',s))
check('no accepted inverse redefinition','private theorem nongrowing_eighteen_source' not in s and 'private theorem strengthen_seven_fourteen_seven' not in s)
check('exact imports',re.findall(r'^import (\S+)',s,re.M)==plan['target']['imports'])
check('audit imports only target',re.findall(r'^import (\S+)',a,re.M)==[MODULE])
for x in types['theorems']:
    name=x['name'].split('.')[-1]
    block=declaration(s,name,'theorem')
    header=block[len('theorem '+name):block.index(':= by')].strip()
    check('full public type '+name,header==x['full_header'] and ident(header)==x['pin'])
    expected='example '+header+' :=\n  '+x['name']+' '+' '.join(x['arguments'])
    check('complete typed audit '+name,expected in a)
    check('source and audit print '+name,s.count('#print axioms '+x['name']+'\n')==1 and a.count('#print axioms '+x['name']+'\n')==1)
for x in types['definitions']:
    name=x['name'].split('.')[-1];block=declaration(s,name,'def')
    signature,body=block[len('def '+name):].split(': Prop :=',1)
    check('complete predicate body '+name,signature.strip()==x['signature'] and body.strip()==x['full_body'] and ident(body.strip())==x['pin'])
    check('complete rfl audit body '+name,'('+x['full_body']+') := rfl' in a)
    check('anonymous signature '+name,'#check ('+x['name']+' : '+x['arrow']+')' in a)
for row,ref in zip(inverse['rows'],['reference/old7147refinement/source.lean','reference/61415/source.lean']):
    old=declaration(read(ref),row['parent'],'def')
    new=declaration(s,row['new'],'def')
    check('literal old definition '+row['parent'],old==row['parent_definition'])
    check('same existential whole body '+row['new'],new.count(row['parent_existential_body'])==1 and ident(row['parent_existential_body'])==row['body_pin'])
    check('whole parent conjunct '+row['new'],row['parent'] in new.split('∃',1)[0])
check('free E18 reflected bit retained','(columnSum d n 3=9 ∧ columnSum r R 3=18 ∧ w=1 ∧ l=1)' in s)
check('both neutral-nine residual cases retained','w=0 ∧ l=0 ∧ c=0' in s and 'w=1 ∧ l=0 ∧ c=1' in s)
check('new15816 exact far-one retained','NoOverflow [15,8,16,columnSum d n 3]' in s and 'carry (columnSum r R) (R-3)=1' in declaration(s,'FifteenEightSevenFourthAt','def'))
check('old15815 is never substituted','NoOverflow [15,8,15' not in s)
check('standalone actual entrance only room4 canonical head4','(room : 4≤n)' in types['theorems'][1]['full_header'] and '(head : wordPrefix (columnSum d n) 4=[16,16,9,18]) : False' in types['theorems'][1]['full_header'])
check('final original entrance and whole old return',types['theorems'][-1]['arguments']==['t','n','d','room','can','head'] and 'SixFourteenFifteenEarlierAt t n d ∧ columnSum d n 3≤9' in types['theorems'][-1]['full_header'])

aliases=[]
for alias,module,qualified,ref,decl in [
 ('acceptedFourthEighteenSource','P196.Actual196FourteenSourceEighteenBranch','Actual196FourteenSourceEighteenBranch.nongrowing_eighteen_source','reference/eighteen/source.lean','nongrowing_eighteen_source'),
 ('acceptedFourthSevenRefinement','P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn','Direct196Overflow.BFifteenEightSixteenSixteenReturn.strengthen_seven_fourteen_seven','reference/old7147refinement/source.lean','strengthen_seven_fourteen_seven')]:
    donor=read(ref);block=declaration(donor,decl,'private theorem');header=block[:block.index(':= by')].strip()
    exact='macro "'+alias+'" : term =>\n  pure (mkIdent (mkPrivateNameCore\n    `'+module+'\n    `'+qualified+'))'
    check('exact accepted private alias '+alias,exact in s)
    check('actual donor namespace '+alias,'namespace '+qualified.rsplit('.',1)[0] in donor)
    check('actual accepted donor source identity '+alias,same(ident(donor),plan['providers'][module]['source']))
    check('helper proof not copied '+alias,block not in s)
    aliases.append({'alias':alias,'module_name':module,'private_declaration_name':qualified,'reference':ref,'source_pin':ident(donor),'full_private_header':header,'private_block_pin':ident(block),'new_proof_credit':0,'mechanism':'Lean.mkPrivateNameCore with exact module and declaration names'})

base=data('reference/old7147refinement/providers129.json')['providers']
parent=data('reference/61415/dependency_plan.json')['providers']
check('131 accepted provider records',len(plan['providers'])==131)
check('one pending61415 parent',list(plan['pending_parents'])==['P196.Direct196Overflow.BSixFourteenFifteenReturn'])
check('pending parent not accepted','P196.Direct196Overflow.BSixFourteenFifteenReturn' not in plan['providers'])
check('133 exact P196 graph nodes',len(plan['graph'])==133 and plan['p196_node_count']==133)
for module,row in base.items():
    check('literal base provider '+module,plan['providers'][module]==row)
overlap=set(base)&set(parent)
check('98 exact overlap modules',len(overlap)==98 and set(plan['merge']['overlap_modules'])==overlap)
for module in sorted(overlap):
    check('overlap source and object metadata '+module,same(base[module]['source'],parent[module]['source']) and same(base[module]['object'],parent[module]['object']))
for module,row in plan['providers'].items():
    obs=observations[module];b=Path(obs['actual_source']['path']).read_bytes()
    check('actual source bytes '+module,same(ident(b),row['source']) and ident(b)=={k:obs['actual_source'][k] for k in ['bytes','sha256','git_blob']})
    imports=re.findall(r'^import (\S+)',b.decode(),re.M)
    check('actual import edges '+module,imports==row['imports']==plan['graph'][module] and obs['object_bytes_read'] is False)
seen=set();active=set();roots=set();order=[]
def visit(module):
    if not module.startswith('P196.'):
        roots.add(module);return
    assert module in plan['graph']
    if module in seen:return
    assert module not in active
    active.add(module)
    for dep in plan['graph'][module]:visit(dep)
    active.remove(module);seen.add(module);order.append(module)
visit(MODULE)
check('complete minimal DAG',seen==set(plan['graph']) and order==plan['topological_order'])
check('Lean Std only standard roots',roots=={'Lean','Std'} and sorted(roots)==plan['standard_roots'])
check('literal original runtime and limits',all(plan[k]==data('reference/old7147refinement/providers129.json')[k] for k in ['runtime','limits','allowed_axioms']))
check('1200s 8GiB one thread',plan['limits']=={'seconds_per_action':1200,'address_space_bytes':8589934592,'threads':1})
outcome=data('reference/old7147refinement/outcome.json');registry=data('reference/old7147refinement/accepted.json')
oldmod='P196.Direct196Overflow.BFifteenEightSixteenSixteenReturn'
check('old composer original four actions',len(outcome['actions'])==4 and all(x['exit_code']==0 and x['status']=='passed' for x in outcome['actions']))
check('old composer full original registry literal',plan['providers'][oldmod]['evidence']['original_registry_record']==registry[oldmod])
check('old composer actual source and audit',same(ident(read('reference/old7147refinement/source.lean')),registry[oldmod]['source']) and same(ident(read('reference/old7147refinement/audit.lean')),registry[oldmod]['audit']))
check('no qualification upgrade',plan['merge']['original_records_are_not_upgraded'] is True and all(plan[k]==0 for k in ['new_native_actions','provider_rebuilds','provider_replays','provider_object_reads','provider_restorations']))

assessments=[
 {'topic':'actual1616918 exclusion','result':'The supplied1616 fourth cell has low0, reverse1 and output18. Exact accepted eighteen inverse returns source19, contradicting admissible source<=18.'},
 {'topic':'width4 boundary','result':'Current width4 reflection makes second16 equal third9. Thus the standalone room4 endpoint derives the old room5 requirement without an age premise.'},
 {'topic':'conditional7147 lower fourth','result':'Use current canonical admissibility and the reflected transition at3 with retained far3=1 and next bit<=1; this gives fourth>=9 on that SAME current row.'},
 {'topic':'high source bit removal','result':'v1 forces w1. Fourth residue forces E8 or18; reverse1 excludes8; same1616 history excludes18. No canonical witness is reselected.'},
 {'topic':'three residual cases','result':'v0 with forward l=E/10, reverse carry(E,c)=w and D=E%10+w retains E9,w0,c0; E18,w1,c free; E9,w1,c1. No finite transition enumeration was used.'},
 {'topic':'old tuple preservation','result':'Each new predicate includes the whole parent as first conjunct and the literal original existential body on exactly the same bound names.'},
 {'topic':'distinct physical reflected bits','result':'The c at16160 and the c at incoming7147-to15816 belong to different rows. The source never equates them; E18 keeps the first free.'},
 {'topic':'15816 fourth','result':'The retained NG reverse1 on source D9 or10 yields current9 or0/1, preserving the new far3=1 history rather than the old15815 history.'},
 {'topic':'377 contribution','result':'Its supplied growing fourth is a digit plus residue(3+9j+f)<=4, hence<=13. Reverse1 into61415 then gives output<=9, including neutral9.'},
 {'topic':'15816 contribution','result':'Current fourth0/1/9 gives next residue<=2; retained delay16+f gives residue<=7, so61415 fourth<=9.'},
 {'topic':'dependency distinction','result':'The129 original accepted rows are literal; accepted61414 and accepted composer supply the other two. New61415 stays separately pending. No source-only row is promoted.'},
 {'topic':'remaining problem','result':'Source16160 fourth9/18 remains. No occurrence, full61415 exclusion, decreasing recurrence, or repeated width amplification is claimed.'}
]
write('api_provenance.json',{'schema':'p196.same-fourth.api-provenance.v1','status':'AUTHOR_SOURCE_ONLY','aliases':aliases,'literal_helper_proof_copies':0,'new_proof_credit_for_donors':0,'accepted_foundations':['BSixteenSixteenReturn','BSixteenSevenZero','BFifteenEightFamilyReturn','BSixFourteenFourteenReturn','BFifteenEightSixteenSixteenReturn','Actual196FourteenSourceEighteenBranch'],'pending_parent':'BSixFourteenFifteenReturn','native_actions':0})
write('author_checks.json',{'schema':'p196.same-fourth.author-checks.v1','status':'PASS_AUTHOR_STATIC_CHECKS_NATIVE_PENDING','checks':checks,'passed':sum(x['pass'] for x in checks),'failed':sum(not x['pass'] for x in checks),'mathematical_assessments':assessments,'assessment_count':len(assessments),'independent_peer':False,'native_actions':0,'transition_queries':0,'provider_replay':0,'provider_object_bytes_read':0})
write('native_order.json',{'status':'SOURCE_ONLY_NO_EXECUTION_AUTHORITY','accepted_provider_count':131,'pending_prerequisite':['P196.Direct196Overflow.BSixFourteenFifteenReturn'],'new_targets':[MODULE],'full_theorem_assertions':6,'complete_definition_bodies':2,'axiom_endpoints':8,'root_owns_native':True,'historical_supplier_qualifications':'Unchanged; no proof replay or gate upgrade.'})
write('STATUS.json',{'status':'SOURCE_ONLY_UNCOMPILED','source':ident(s),'audit':ident(a),'author_checks_passed':len(checks),'author_checks_failed':0,'assessments':len(assessments),'independent_peer':'PENDING','native':'NOT_INVOKED','pending_parent':'BSixFourteenFifteenReturn at author freeze','new_result':'SAME7147 low3=0/far3=1 forces selected v=0; exact3 residual fourth/port cases; SAME15816 fourth0/1/9; generic61415 fourth<=9.','unresolved':'SAME16160 fourth9/18; no complete exclusion or recurrence.','frozen_boundary_packet':'c677bcfe89732e0bc7feb7a46fbb3b36d27a8f1e; not modified or imported','issue_coordination':{'issue':505,'own_comment':8187323427,'prior_body_blob':'38e17474a9c3385975f04f1baf5661ea1e208692','update_observed':'2026-12-29T13:47:52Z','bounded_dedup':'Two exact-name default-branch searches returned0; latest50 comments inspected for exact overlap. This is not exhaustive.'},'prohibitions_observed':{'native':0,'checker':0,'transition_query':0,'provider_rebuild':0,'provider_replay':0,'object_byte_read':0,'restoration':0}})
print(json.dumps({'passed':len(checks),'failed':0,'assessments':len(assessments),'source':ident(s),'audit':ident(a),'provider_count':131,'nodes':133},indent=2))
