import copy,importlib.util,json,re
from pathlib import Path

ROOT=Path('/workspace/scratch/494839441414')
HERE=Path(__file__).resolve().parent
LOGICAL=ROOT/'semantic_pending/phase65_thirteen_next'
OUT=HERE/'packet';OUT.mkdir(exist_ok=True)
spec=importlib.util.spec_from_file_location('bindings',ROOT/'semantic_pending/phase57_seven_fourth_fifth/row_carry_repair/BINDING_HELPERS.py')
m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
pin,parse=m.pin,m.parse
whole={};records={}
for path in ['semantic_pending/phase65_thirteen_four_fourth/packet/COMPLETE_API.json',
             'semantic_pending/phase73_pair_from72/packet/COMPLETE_API.json']:
    api=json.loads((ROOT/path).read_text())
    for w in api['whole_sources']:whole[w['module']]=copy.deepcopy(w)
    for r in api['own_declarations']+api['called_declarations']:records[(r['module'],r['name'])]=copy.deepcopy(r)
checks=[]
def check(name,ok):
    assert ok,name
    checks.append({'check':name,'status':'PASS'})
def logical(p):return str(LOGICAL/p.relative_to(HERE))
def save(name,text):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():assert p.read_text()==text
    else:p.write_text(text)
    return {'path':logical(p),**pin(text)}
def write(name,obj):return save(name,json.dumps(obj,indent=2,ensure_ascii=False)+'\n')

own=[];subjects=[]
for order,leaf in enumerate(['Terminal65ThirteenNextAlgebra','Terminal65ThirteenNextActual']):
    mod='P196.W20ScalarT240.'+leaf;p=HERE/'source/P196/W20ScalarT240'/(leaf+'.lean');text=p.read_text()
    ns,rs=parse(text,mod,logical(p));own.extend(rs)
    subjects.append({'order':order,'module':mod,'namespace':ns,'path':logical(p),
      'source_root':str(LOGICAL/'source'),'source':pin(text),
      'imports':re.findall(r'^import .+$',text,re.M),'options':re.findall(r'^set_option .+$',text,re.M),
      'audit_selectors':[ns+'.'+x for x in re.findall(r'^#print axioms (\S+)',text,re.M)],
      'status':'NEVER_INVOKED_AT_AUTHOR_SEAL'})
    whole[mod]={'module':mod,'path':logical(p),'source':pin(text),'text':text}
    for r in rs:records[(mod,r['name'])]=r
    check('no_admission_or_oracle:'+leaf,not re.search(r'\b(?:sorry|admit|native_decide|Classical\.propDecidable)\b',text))
foundation={
 'Terminal76BoundaryAlgebra':['step'],
 'Spec':['capsB','edgeB','norm','advance','scalarCarry'],
 'ColumnNormalization':['highCarryAt','highCarryAt_eq','edge_ports'],
 'ActualPrefixForward':['forwardPrefix','partial_edge_forward'],
 'ExceptionalPrefix':['partialRaw','partialEdgeB'],
 'PrefixPhysical':['edge_partial_prefix'],
 'PrefixTransport':['partialEdgeB_add80','partialEdgeB_add160'],
 'WidthFive':['caps_width_five'],
 'Terminal65ThirdAlgebra':['Selection'],
 'Terminal65ThirdActual':['ActualProfile','caps_phase65_third_profile'],
 'Terminal69ThirdAlgebra':['Profile','selected_values'],
 'Terminal69ThirdActual':['ActualProfile','caps_phase69_third_profile','caps_phase69_third_values'],
}
called=[]
for leaf,names in foundation.items():
    mod='P196.W20ScalarT240.'+leaf
    for name in names:
        check('called_available:'+leaf+':'+name,(mod,name) in records)
        called.append(records[(mod,name)])
actual={r['name']:r for r in own if r['module'].endswith('Actual')}
for name in ['actual_edge','phase_lt','phase_facts','shifted_checker','actual_forward','take_value','take_succ_getD','actual_cut']:
    check('exact_accepted306_helper:'+name,actual[name]['full']==records[('P196.W20ScalarT240.Terminal65ThirteenFourFourthActual',name)]['full'])
check('current_verified69_provider',whole['P196.W20ScalarT240.Terminal69ThirdActual']['source']['git_blob']=='9322d488e52d4d858b3c7bd6e19b1c29ff703062')
check('no_unverified73_dependency','Terminal73IncomingPair' not in whole[subjects[1]['module']]['text'])
check('seven_audits',sum(len(s['audit_selectors']) for s in subjects)==7)
for phase,cut in [(65,'acut'),(66,'bcut'),(67,'ccut'),(68,'dcut')]:
    check('distinct_actual_cut:'+str(phase),f'(rows.getD (base+{phase}) []) (scalarCarry (base+{phase})) 4' in whole[subjects[1]['module']]['text'])
check('full_prior65','Terminal65Third.ActualProfile rows base y v A B C D' in whole[subjects[1]['module']]['text'])
check('full_later69','Terminal69Third.ActualProfile rows base u z E F G H' in whole[subjects[1]['module']]['text'])

history=[]
oldroot=ROOT/'semantic_pending/phase65_thirteen_next_excluded'
for name,sha in [('Terminal65ThirteenNextExcludedAlgebra.lean','d39a8750e1375fe1430d6b3c931117afba3057cb'),
                 ('Terminal65ThirteenNextExcludedActual.lean','02907ea2dd92eeea4d547e6d78b0c6d947efe6fb')]:
    p=oldroot/'source/P196/W20ScalarT240'/name;text=p.read_text()
    check('withdrawn_original_exact:'+name,pin(text)['git_blob']==sha)
    history.append(save('history/'+name+'.txt',text))
for name in ['pure.lean.txt','actual_body.lean.txt','build_sources.py']:
    history.append(save('history/'+name,(oldroot/name).read_text()))
correction=write('CORRECTION.json',{
 'predecessor_status':'WITHDRAWN_SOURCE_ONLY_NEVER_INVOKED','preserved':history,
 'not_statement_preserving':True,
 'counterexample':{'Q65':[5,13,8,10],'actual_candidate_cut4s':[0,0,0,1],
    'Q66':[11,6,18,0],'Q67':[11,8,15,9],'Q68':[3,18,10,9],'Q69':[12,10,1]},
 'qualification':'Literal relaxed scalar witness only, not a complete actual caps witness.',
 'retracted':'Blanket Q65third8 exclusion and its asserted69third in8/9/10 image.',
 'replacement':'New69 cover yields a full conditional surviving65-eight profile. The65-six/fourth9 exclusion is separate.',
 'dedicated_new_certificate':'W20ScalarT240.Terminal65ThirteenNext.withdrawn_eight_counterexample',
 'accepted_classifier_replays':0,'author_native_invocations':0})

accepted_files=[];accepted_originals=[]
for sub,sha in [('phase69_third_algebra_first','8fa14373552435170545678abdd514339a28519d'),
                ('phase73_pair_from72_algebra_first','ff208f811630ca78543813235ea6a7f596be4774'),
                ('phase73_pair_from72_actual_first','b825a2f1807d1db04e2bd2e3a1f4914305aee133'),
                ('phase69_third_actual_verified_supplier_first','9322d488e52d4d858b3c7bd6e19b1c29ff703062')]:
    run=ROOT/'root_pending/checkpoint310/native'/sub
    receipt=json.loads((run/'RECEIPT.json').read_text())
    check('genuine_parent:'+sub,receipt['status']=='PASS' and receipt['source_git_blob']==sha)
    stdout=(run/'STDOUT.txt').read_text()
    check('clean_parent:'+sub,'sorryAx' not in stdout)
    audit_matches=re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",stdout,re.S)
    check('parent_audit_count:'+sub,len(audit_matches)==receipt['axiom_prints'])
    for name,axioms in audit_matches:
        check('parent_axioms:'+name,set(x.strip() for x in axioms.split(',') if x.strip())<={'propext','Classical.choice','Quot.sound'})
    exact=[]
    for name in ['RECEIPT.json','STDOUT.txt','STDERR.txt']:
        entry=save('accepted310/'+sub+'/'+name,(run/name).read_text());exact.append(entry);accepted_files.append(entry)
    accepted_originals.append({'run':str(run),'module':receipt['module'],'source_git_blob':sha,
      'status':'PASS','elapsed_seconds':receipt['elapsed_seconds'],'complete_clean_audits':len(audit_matches),
      'raw_identity_from_receipt_only':{'bytes':receipt['object_bytes'],'sha256':receipt['object_sha256']},'exact_files':exact})
adoption=write('ACCEPTED_PARENTS.json',{'originals':accepted_originals,
 'total_modules':4,'total_clean_audits':11,'object_bytes_not_read_or_exported':True,
 'old69_actual9e69':'NEVER_INVOKED_PRECHECK_BLOCKED','old73b894':'SOURCE_ONLY_NOT_RESTORED',
 'author_native_invocations':0,'accepted_replays':0})
used={r['module'] for r in own+called}
wholes=[whole[k] for k in sorted(used)]
for r in own+called:
    w=whole[r['module']]
    check('source:'+r['source_scoped_id'],r['source']==w['source'])
    check('span:'+r['source_scoped_id'],w['text'][r['span']['char_start']:r['span']['char_end']]==r['full'])
    for field in ['full','type','body']:check('pin:'+r['source_scoped_id']+':'+field,pin(r[field])==r[field+'_pin'])
for w in wholes:check('whole:'+w['module'],pin(w['text'])==w['source'])
api=write('COMPLETE_API.json',{'schema':'complete-lean-source-interface/v1','subjects':subjects,
 'own_declarations':own,'called_declarations':called,'whole_sources':wholes,
 'author_native_invocations':0,'author_numerical_queries':0,'accepted_replays':0})
imports=[]
for leaf in ['Terminal76BoundaryAlgebra','Terminal65ThirdAlgebra','Terminal65ThirdActual','Terminal69ThirdAlgebra','Terminal69ThirdActual']:
    w=whole['P196.W20ScalarT240.'+leaf]
    imports.append({'module':w['module'],'path':w['path'],'source':w['source'],'status':'ACCEPTED_REUSE_ONLY'})
projection=write('NATIVE_PROJECTION.json',{'schema':'ordered-new-lean-originals/v1','subjects':subjects,
 'accepted_imports':imports,'new_internal_edges':[{'provider':subjects[0]['module'],'consumer':subjects[1]['module']}],
 'accepted_parent_originals':adoption,'first_native_owner':'/root','expected_new_subjects':2,'expected_audit_selectors':7,
 'limits':{'wall_seconds':1200,'address_space_bytes':6442450944,'threads':1,'maxHeartbeats':8000000,'maxRecDepth':100000},
 'complete_api':api,'status':'NEVER_INVOKED_AT_AUTHOR_SEAL'})
contract=write('CONTRACT.json',{
 'caller_eight':'Original SAME caps/rows/base plus Q65.take3=[5,13,8]; width4 is internal.',
 'surviving_source':'(Q65fourth,H65cut4,H66cut4)=(9,1,1) or(10,0,any); the second branch retains its actual free H66cut4.',
 'eight_carries':'H67cut4=0,H68cut4=1,H69cut3=0,H71cut3=0.',
 'eight_rows':'Q66=[11,6,18,9] or[11,6,18,0], correlated with the source; Q67=[11,8,15,9],Q68=[3,18,10,9],Q69=[12,10,1].',
 'caller_six_nine':'Original SAME caps/rows/base plus Q65.take4=[5,13,6,9] implies False; no extra width/carry premise.',
 'six_nine_reason':'The old65 cut3zero and four actual65..68 cut4s give Q69=[12,10,8+H67cut4], disjoint from the accepted69 third cover.',
 'retention':'Full accepted65 Third.ActualProfile and actual65..69 prefixes/cut4s; the eight profile also retains full accepted69 Third.ActualProfile.',
 'finite_scope':'New304-cell conditional EightProfile implication, new16-cell six-nine image, and one literal withdrawn-counterexample check. No numerical diagnostic or accepted classifier replay.',
 'status':'SOURCE_ONLY_PENDING_ROOT_FIRST_ORIGINALS','whole65_eight_exclusion_claimed':False,'whole_caps_verdict':False})
static=write('CHECKS.json',{'passed':len(checks),'failed':0,'checks':checks,
 'qualification':'Static exact-source/interface comparison and retained native-log authentication only; no compiler or numerical evaluation.'})
counts={'own':len(own),'called':len(called),'whole':len(wholes),'audits':7,'checks':len(checks)}
handoff=write('HANDOFF.json',{'status':'SOURCE_ONLY_NATIVE_PENDING','subjects':subjects,'complete_api':api,
 'native_projection':projection,'contract':contract,'checks':static,'correction':correction,'accepted_parent_originals':adoption,
 'first_native_owner':'/root','counts':counts,
 'public_contracts':[{'name':r['qualified_name'],'type':r['type'],'type_pin':r['type_pin']} for r in own if r['visibility']=='public'],
 'author_native_invocations':0,'author_numerical_queries':0})
files=[{'path':s['path'],**s['source']} for s in subjects]
files += [{'path':logical(p),**pin(p.read_text())} for p in [HERE/'build_sources.py',HERE/'pure.lean.txt',HERE/'actual_public.lean.txt',Path(__file__)]]
files += history+accepted_files+[correction,adoption,api,projection,contract,static,handoff]
index=write('INDEX.json',{'schema':'exact-packet-index/v1','files':files,'handoff':handoff,'status':'SOURCE_ONLY_NATIVE_PENDING'})
print(json.dumps({'subjects':subjects,'api':api,'projection':projection,'handoff':handoff,'index':index,'adoption':adoption,'counts':counts}))
