from pathlib import Path
import ast, hashlib, json, re

ROOT = Path('/workspace/scratch/ab208c869d0b')
p = json.loads((ROOT/'support_review_packets/q1127161717_ready_local.json').read_text())
f = p['files']
base = ROOT/'research_cache/q1127161714_r2_gate_ready/research/checkpoints/serotine91-q1127161714-obstruction-verification-20261224'
out = ROOT/'research_cache/q1127161717_root_review'
out.mkdir(exist_ok=True)
checks = []
def ck(name, value, detail=None):
    row={'check':name,'pass':bool(value)}
    if detail is not None: row['detail']=detail
    checks.append(row)
def pin(s):
    b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def positions(s,v):
    return [m.start() for m in re.finditer(re.escape(v),s)]

oldmodule='Q1127161714FourStepObstruction'
newmodule='Q1127161717ZeroZeroObstruction'
olddir='q1127161714-obstruction'
newdir='q1127161717-zero-zero'
olddriver='q1127161714_gate.py'
newdriver='q1127161717_zero_zero_gate.py'
oldscope='Two statements use the SAME admissible or supplied canonical Q row with first-six [11,2,7,16,17,14] and actual growth/nongrowth/nongrowth carries. The third successor has first-five [9,9,9,9,4] and sixth15..18; the fourth numeric iterate is not a palindrome. No fourth carry, age, first-hit, replacement row, or claim that an earlier current6/14 case forces Q sixth14 is added.'
newscope='Two complete physical and canonical endpoints for the SAME supplied folded row with width at least8 and exact prefix [11,2,7,16,17,17,0,0], under one growth followed by two nongrowth transitions. The third represented row has outer coefficient9 and coefficient15 at index6; the fourth numeric iterate is not a palindrome. The endpoints retain every supplied-row and transition premise, with no added age or first-hit assumption.'
expected={
 'prepare':[(oldmodule,newmodule,1),(olddir,newdir,4),(olddriver,newdriver,1),('Q1127161714_OBSTRUCTION','Q1127161717_ZERO_ZERO',1),('Q1127161714','Q1127161717',3),('f3ad4e2dabbfc046f965cd887daaeb5fed479b06','ebc8af57d149f09f2f5560906351d963784011b8',1),('b1c6e579780d6feb45f58a80f130d5df0f65a323de244510c5d31ef57ab1106d','fe6f190a394ac54e2bbec7e2624fb92b9c6ee43f9823095a719e423093fa304d',1)],
 'driver':[(oldmodule,newmodule,1),(olddir,newdir,1),(olddriver,newdriver,1),('q1127161714_obstruction','q1127161717_zero_zero',1),('Q1127161714','Q1127161717',2),(oldscope,newscope,2)],
 'publisher':[(oldmodule,newmodule,2),(olddir,newdir,7),(olddriver,newdriver,2),('q1127161714_obstruction','q1127161717_zero_zero',1),('Q1127161714','Q1127161717',2),(oldscope,newscope,1)],
 'workflow':[(olddir,newdir,25),(olddriver,newdriver,2),('Serotine91 Q1127161714 obstruction','Serotine91 Q1127161717 zero-zero obstruction',1),('Prepare frozen Q1127161714 source with one accepted Foundation import','Prepare frozen Q1127161717 source with one accepted Foundation import',1)]}
delta=json.loads(f['controller_delta.json'])
paths={'prepare':('prepare_packet.py','prepare_packet.py'),'driver':(olddriver,newdriver),'publisher':('publish_evidence.py','publish_evidence.py'),'workflow':('workflow.template.yml','workflow.template.yml')}
transform_evidence={}
for label,(bn,nn) in paths.items():
    raw=(base/bn).read_text(); s=raw; steps=[]
    declared=delta['exact_transformations'][label]
    ck(label+' declared transformations',[(d['before'],d['after'],d['count']) for d in declared]==expected[label])
    for j,(a,b,c) in enumerate(expected[label]):
        before=positions(s,a);ck(f'{label} transformation {j+1} occurrence count',len(before)==c)
        ck(f'{label} transformation {j+1} original positions',before==declared[j]['before_positions'])
        computed=[];offset=0
        for k in before: computed.append(k+offset);offset+=len(b)-len(a)
        s=s.replace(a,b)
        ck(f'{label} transformation {j+1} replacement positions',computed==declared[j]['after_positions'])
        steps.append({'before':a,'after':b,'count':c,'before_positions':before,'after_positions':computed})
    ck(label+' entire transformed bytes match',s==f[nn])
    back=s
    for d in reversed(steps):
        for pos in reversed(d['after_positions']):
            ck(f'{label} reverse span {pos}',back[pos:pos+len(d['after'])]==d['after'])
            back=back[:pos]+d['before']+back[pos+len(d['after']):]
    ck(label+' exact positional inverse',back==raw)
    transform_evidence[label]={'baseline':pin(raw),'candidate':pin(f[nn]),'steps':steps}
    if label!='workflow':
        ck(label+' transformed AST exact',ast.dump(ast.parse(s))==ast.dump(ast.parse(f[nn])))

for n,h in [('successor_gate.py','a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6'),('lean_source.py','95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764'),('consumer_runtime_hydrate.py','801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867')]:
    ck(n+' exact baseline',f[n]==(base/n).read_text());ck(n+' immutable hash',pin(f[n])['sha256']==h)
    ast.parse(f[n])
stage_tree=ast.parse(f['successor_gate.py'])
stage=next(n for n in stage_tree.body if isinstance(n,ast.FunctionDef) and n.name=='run_stage')
stage_text='\n'.join(f['successor_gate.py'].splitlines()[stage.lineno-1:stage.end_lineno])+'\n'
ck('run_stage exact 2118-byte original helper',pin(stage_text)['bytes']==2118 and pin(stage_text)['sha256']=='a2473362d6099c0639a54fb064897496d54adc9ef6213648df9156270751dcb2')
for label,names in [('prepare',['require','digest','file_bytes','safe_path','save','git_file','restore_original73','main']),('driver',['digest','load','expected_audit']),('publisher',['require','sha','git','copy','copy_tree','load'])]:
    fn=paths[label][1];nodes={n.name:n for n in ast.parse(f[fn]).body if isinstance(n,ast.FunctionDef)}
    for name in names: ck(label+' retained function '+name,name in nodes)

i=json.loads(f['input.json']);bi=json.loads((base/'input.json').read_text())
preserved=['state','original_report','original73','toolchain','checker_commit','runtime','runtime_artifact','allowed_axioms','dependency_compilations','dependency_replays','accepted_model','dependencies','expected_foundation_dependencies']
ck('exact thirteen-section inventory',delta['unchanged_input_sections']==preserved)
for k in preserved:ck('preserved input '+k,i[k]==bi[k])
ck('single accepted Foundation import',list(i['dependencies'])==['P196.Foundations.LychrelDigitSums'])
fd=i['dependencies']['P196.Foundations.LychrelDigitSums']
for key,h in [('source_sha256','ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'),('object_sha256','a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'),('trace_sha256','9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea'),('accepted_key','24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7')]:ck('Foundation '+key,fd[key]==h)
ck('old native zero',i['dependency_compilations']==i['dependency_replays']==0)
ck('Lean4.19 exact',i['toolchain']=='leanprover/lean4:v4.19.0')
ck('checker exact',i['checker_commit']=='e11f65c651edd58d68ba260015d2bfde5102cd7f')
ck('runtime artifact exact',i['runtime_artifact']['id']==17786433755 and i['runtime_artifact']['bytes']==563141676 and i['runtime_artifact']['sha256']=='5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8')
ck('allowed axiom inventory',i['allowed_axioms']==['propext','Classical.choice','Quot.sound'])
ck('original Q14 acceptance preserved',pin(f['original-intakes/q1127161714-r2-baseline.json'])['sha256']=='b69516eb5f7a19ae27b4a36534ab952abaa75ca227b157333335056d80e69e7e')
ledger=json.loads(f['original-intakes/q1127161714-r2-baseline.json'])
ck('baseline genuine accepted carrier',ledger['actual_acceptance']['carrier']=='203eae5422314b8267bc4c6931d6b1b6d7dec462')

m=i['modules'][0];meta=json.loads(f['owner-endpoints.json'])
ck('one module and two full endpoints',len(i['modules'])==1 and len(m['endpoints'])==len(m['type_examples'])==2)
for key in ['module','endpoints','type_examples','audit_header','audit_layout']:ck('input complete metadata '+key,m[key]==meta[key])
original=ROOT/'research_cache/q17_zero_zero/revisions/r1'
ck('source exact independent author record',f[m['source']['path']]==(original/'Q1127161717ZeroZeroObstruction.r1.lean.txt').read_text())
ck('audit exact independent author record',f[m['audit_path']]==(original/'ImportedAudit.lean.txt').read_text())
ck('metadata exact independent author record',f['owner-endpoints.json']==(original/'ENDPOINTS.json').read_text())
source=f[m['source']['path']];audit=f[m['audit_path']]
ck('reviewed source fe6f',pin(source)['bytes']==14797 and pin(source)['sha256']=='fe6f190a394ac54e2bbec7e2624fb92b9c6ee43f9823095a719e423093fa304d')
ck('reviewed full2 audit2458',pin(audit)['bytes']==1604 and pin(audit)['sha256']=='2458c6390d1db9764325c946f57bffb9e6b32fa409bd546c40fc72cd2c70b7bc')
rebuilt=m['audit_header']+'\n\n'.join(x.rstrip() for x in m['type_examples'])+'\n\n'+'\n'.join('#print axioms '+x for x in m['endpoints'])+'\n'
ck('full2 audit exact regeneration',rebuilt==audit)
ck('source no proof holes',not re.search(r'\b(sorry|admit|axiom)\b',source))
ck('source import exact sole Foundation',re.findall(r'^import (.+)$',source,re.M)==['P196.Foundations.LychrelDigitSums'])
review=json.loads(f['source-review.json']);rp=review['local_review_path'];desc=review['review_artifact'];rr=f[rp]
ck('review actual content hash',pin(rr)=={k:desc[k] for k in ['bytes','sha256','git_blob']})
ck('review immutable commit and path',desc['commit']=='c301542a9e2699b522480573337cd3b0ab29a229' and desc['path']=='research/checkpoints/serotine91-q1127161717-zero-zero-20261224/revisions/r1/reviews/support_source_review.json')
ck('independent reviewer separate from source author',review['reviewers']==['support_witness_lean'] and review['source_authorship']=='root' and review['controller_authorship']=='verification_route')
ck('three source-review records exact',review==i['source_review']==m['source_review'])
ck('scope full2 new3 old0 closure2',i['scope']==p['scope'] and [i['scope'][k] for k in ['new_module_count','new_endpoint_count','new_native_processes','old_module_count','old_native_processes','project_import_closure_count']]==[1,2,3,1,0,2])
manifest=json.loads(f['payload_manifest.json'])
ck('manifest complete21 nonself files',set(manifest['files'])==set(f)-{'payload_manifest.json'} and len(f)==22)
for n,desc in manifest['files'].items():ck('manifest '+n,{k:pin(f[n])[k] for k in ['bytes','sha256']}==desc)
for name,key in [('input.json','input_pin'),('payload_manifest.json','manifest_pin')]:ck(key,pin(f[name])==p[key])
ck('workflow_pin',pin(p['workflow'])==p['workflow_pin'])
template=f['workflow.template.yml'];mh=pin(f['payload_manifest.json'])['sha256']
ck('workflow exact one manifest substitution',template.count('__PAYLOAD_MANIFEST_SHA256__')==1 and template.replace('__PAYLOAD_MANIFEST_SHA256__',mh)==p['workflow'])
ck('branch exact',p['branch']=='research/serotine91-q1127161717-zero-zero-verify-20261224' and i['branch']==p['branch'])
ck('primary genuine Q14',p['suggested_primary_parent']=='203eae5422314b8267bc4c6931d6b1b6d7dec462')
ck('no review native/ref',p['native_executions']==p['ref_mutations']==0)
report={'schema':'p196-q17-root-independent-controller-review-v1','status':'PASS_STATIC_LOCAL' if all(x['pass'] for x in checks) else 'FAIL_STATIC_LOCAL','reviewer':'root','controller_author':'verification_route','source_author':'root','source_review_independence':'Support independently reviewed the exact source; root independently reviews Verifier controller only.','candidate':'b170159482e9af0168bb26e6ce2d6b4ef2fbb4fe','required_primary_parent':p['suggested_primary_parent'],'directory':p['directory'],'scope':p['scope'],'source':pin(source),'audit':pin(audit),'input':pin(f['input.json']),'manifest':pin(f['payload_manifest.json']),'workflow':pin(p['workflow']),'baseline_review':{'path':'research_cache/q1127161714_r2/root_controller_review.json',**pin((ROOT/'research_cache/q1127161714_r2/root_controller_review.json').read_text())},'transform_evidence':transform_evidence,'actual_execution_helper':p['actual_execution_helper'],'files':{n:pin(s) for n,s in f.items()},'checks':checks,'check_count':len(checks),'native_executions':0,'ref_mutations':0,'limitation':'Static controller review only; no claim that unexecuted Q17 source compiles. Immutable candidate tree binding and fresh activation guards follow separately.'}
s=json.dumps(report,indent=2,ensure_ascii=False)+'\n';(out/'LOCAL_REVIEW.json').write_text(s)
print(json.dumps({'status':report['status'],'checks':len(checks),'failed':[x for x in checks if not x['pass']],'report':pin(s)},indent=2))
