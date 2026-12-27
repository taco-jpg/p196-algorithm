"""Complete source/provenance metadata without native or provider execution."""
from pathlib import Path
import hashlib
import json
import re
import copy

R = Path(__file__).resolve().parent
P = R / 'packet'
BASE = Path('/home/agent/eight_carry_gate_0001/guarded_packet')
REPO = 'taco-jpg/p196-algorithm'
ACCEPT = 'af3220fe271042667bcbff42508af6da46e621b4'
EARLY = 'a9e584371f8e89ca256875642735c2d0ca182836'
PACKETROOT = 'research/checkpoints/f86-ten-eight-ninth-compatibility-source-20261225'
EIGHT = 'P196.Actual196NongrowthAdjacency.OuterElevenTenNinthEightContinuation'
MOD = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEighthNinthCompatibility'
ENDPOINT = MOD + '.actual196_0001000_ten_eighth_ninth_compatibility'
checks = []

def chk(name, ok, detail=None):
    checks.append({'check':name,'passed':bool(ok),'detail':detail})
    assert ok, (name, detail)

def pin(data):
    if isinstance(data,str): data=data.encode()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
            'mode':'100644'}

def put(path, data):
    q=P/path;q.parent.mkdir(parents=True,exist_ok=True)
    if isinstance(data,bytes): q.write_bytes(data)
    else:q.write_text(data)

def dump(path,obj): put(path,json.dumps(obj,indent=2,ensure_ascii=False)+'\n')

def imports(text):
    # Only source headers are used; all selected sources have ordinary imports.
    lines=[]
    for line in text.splitlines():
        if line.startswith('import '): lines.extend(line[7:].split())
    return lines

ev=json.loads((R/'accepted_evidence_retained.json').read_text())
side=json.loads((R/'accepted_sidecars_retained.json').read_text())
outcome=json.loads(ev['outcome']['body'])
run_key='r64-ten-eight-carry-proof-repair-native/evidence/run.json'
run=json.loads(ev['texts'][run_key]['body'])
export_key='r64-ten-eight-carry-proof-repair-native-export-manifest.json'
export=json.loads(ev['texts'][export_key]['body'])
original_root=ev['original_root']+'/original'
tree={r['path']:r for r in ev['original_tree']['tree'] if r['type']=='blob'}
source_key='r64-ten-eight-carry-proof-repair-native/lean/'+EIGHT.replace('.','/')+'.lean'
audit_key='r64-ten-eight-carry-proof-repair-native/lean/Audits/OuterElevenTenNinthEightContinuation.lean'
object_key='r64-ten-eight-carry-proof-repair-native/objects/'+EIGHT.replace('.','/')+'.olean'
source_text=ev['texts'][source_key]['body']
audit_text=ev['texts'][audit_key]['body']
target=run['targets'][0]
chk('genuine_original_status',outcome['status']=='ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT' and run['status']=='passed')
chk('one_original_target',len(run['targets'])==1 and target['module']==EIGHT and target['status']=='passed')
chk('three_original_stages',len(run['stages'])==3 and [s['stage'] for s in run['stages']]==['compile','official_replay','imported_audit'])
chk('three_original_pass',all(s['status']=='passed' and s['returncode']==0 for s in run['stages']))
chk('original_nulls',target['trace_sha256'] is None and target['canonical_replay_key'] is None)
chk('no_original_old_reexecution',run['old_source_compilations']==0 and run['old_replays']==0)
chk('original_source_binding',pin(source_text)['sha256']==target['source_sha256']==outcome['source']['sha256'])
chk('original_audit_binding',pin(audit_text)['sha256']==target['audit_sha256']==outcome['audit']['sha256'])
chk('original_object_binding',target['object_sha256']==outcome['object']['sha256']==export['members'][object_key]['sha256'])
chk('raw_object_Git_binding',tree[object_key]['sha']==outcome['object']['hosted_git_blob'] and tree[object_key]['size']==outcome['object']['bytes'])
expanded_eight='''((columnSum d L 7 = 4 ∧
            (Q (columnSum d L) L 6 = 9 ∨ Q (columnSum d L) L 6 = 10)) ∨
          (columnSum d L 7 = 6 ∧ Q (columnSum d L) L 6 = 9) ∨
          (columnSum d L 7 = 7 ∧
            (Q (columnSum d L) L 6 = 9 ∨ Q (columnSum d L) L 6 = 10)) ∨
          (columnSum d L 7 = 8 ∧ Q (columnSum d L) L 6 = 10) ∨
          (columnSum d L 7 = 9 ∧
            (Q (columnSum d L) L 6 = 10 ∨ Q (columnSum d L) L 6 = 14)) ∨
          ((columnSum d L 7 = 10 ∨ columnSum d L 7 = 11) ∧
            Q (columnSum d L) L 6 = 11))'''
chk('original_full_type_exact_named_predicate_expansion',outcome['literal_type'].replace('EightNextCases (columnSum d L 7) (Q (columnSum d L) L 6)',expanded_eight)==outcome['audit_literal_type'] and outcome['original_binders']==17 and outcome['original_premises']==14)
chk('original_literal_type_hashes',pin(outcome['literal_type'])['sha256']==outcome['literal_type_sha256'] and pin(outcome['audit_literal_type'])['sha256']==outcome['audit_literal_type_sha256'])
chk('original_axioms',set(target['endpoint_axioms'][outcome['endpoint']])=={'propext','Classical.choice','Quot.sound'})
for i,stage in enumerate(run['stages']):
    p=stage['postcheck']
    chk(f'stage_{i}_old41_preservation',p['status']=='passed' and p['accepted_import_count']==41 and p['restored_objects']['status']=='passed')
    chk(f'stage_{i}_runtime',p['runtime']['status']=='passed' and p['runtime']['actual_entries']==5151 and not p['runtime']['changed'] and not p['runtime']['missing'] and not p['runtime']['extra'])
    key='r64-ten-eight-carry-proof-repair-native/evidence/'+Path(stage['log']).name
    chk(f'stage_{i}_full_log',pin(ev['texts'][key]['body'])['sha256']==stage['log_sha256'])
    chk(f'stage_{i}_same_object',p['new_object_hashes'][EIGHT.replace('.','/')+'.olean']==target['object_sha256'])
for key,v in ev['texts'].items():
    chk('original_full_text_'+key,pin(v['body'])['git_blob']==tree[key]['sha'] and pin(v['body'])['bytes']==tree[key]['size'])
    if key!=export_key:
        chk('original_export_'+key,pin(v['body'])['sha256']==export['members'][key]['sha256'] and pin(v['body'])['bytes']==export['members'][key]['bytes'])
    put('accepted_eight/original/'+key,v['body'])
put('accepted_eight/OUTCOME.json',ev['outcome']['body'])
for path,obj in side.items():
    chk('original_sidecar_'+path,pin(obj['content'])['git_blob']==obj['sha'])
    put('accepted_eight/'+path,obj['content'])
dump('accepted_eight/HOSTED_ORIGINAL_TREE.json',ev['original_tree'])

oldbytes=(BASE/'accepted_imports.json').read_bytes()
old=json.loads(oldbytes)
put('authority/ORIGINAL41_ACCEPTED_INPUTS.json',oldbytes)
put('authority/ORIGINAL41_HANDOFF.json',(BASE/'ACCEPTED41_HANDOFF.json').read_bytes())
put('authority/ORIGINAL41_SOURCE_CLOSURE.json',(BASE/'EXACT_SOURCE_CLOSURE.json').read_bytes())
chk('original41_manifest_known_identity',pin(oldbytes)['sha256']=='848dee6c388001cc49caaf68ef8e8be3d79bdec5ca7384c0d0c1ad6423902f93')
chk('original41_count',len(old['imports'])==41)
locs=json.loads((R/'original41_source_locations.json').read_text())
missing=json.loads((R/'two_retained_source_texts.json').read_text())
bodymap={}
source_records=[]
for row in old['imports']:
    mod=row['module']
    if mod in locs:b=Path(locs[mod]).read_bytes()
    else:b=missing[mod.split('.')[-1]].encode()
    chk('source_identity_'+mod,pin(b)['sha256']==row['source']['sha256'] and len(b)==row['source']['bytes'])
    chk('source_imports_'+mod,imports(b.decode())==row['imports'],{'actual':imports(b.decode()),'expected':row['imports']})
    bodymap[mod]=b.decode()
    dest='reference/accepted_sources/'+mod.replace('.','/')+'.lean.txt'
    put(dest,b)
    source_records.append({'module':mod,'file':dest,**pin(b),'original_provider':copy.deepcopy(row['source'])})
bodymap[EIGHT]=source_text
dest='reference/accepted_sources/'+EIGHT.replace('.','/')+'.lean.txt'
put(dest,source_text)
source_records.append({'module':EIGHT,'file':dest,**pin(source_text),'original_provider':{'commit':ACCEPT,'path':original_root+'/'+source_key}})

def repo_spec(key, sha, size):
    return {'kind':'repository_file','repository':REPO,'commit':ACCEPT,
            'path':original_root+'/'+key,'bytes':size,'sha256':sha,
            'git_blob':tree[key]['sha'],'original_mode':None}

newrow={
 'module':EIGHT,'imports':imports(source_text),
 'source':repo_spec(source_key,target['source_sha256'],len(source_text.encode())),
 'object':repo_spec(object_key,target['object_sha256'],outcome['object']['bytes']),
 'original_acceptance':{
    'cohort':'ROOT64_ORIGINAL_EIGHT_CONTINUATION',
    'original_evidence_commit':ACCEPT,'original_evidence_root':ev['original_root'],
    'original':copy.deepcopy(outcome['original']),
    'original_target':copy.deepcopy(target),
    'original_run_record':{'commit':ACCEPT,'path':original_root+'/'+run_key,**pin(ev['texts'][run_key]['body'])},
    'original_outcome_record':{'commit':ACCEPT,'path':ev['original_root']+'/OUTCOME.json',**pin(ev['outcome']['body'])},
    'original_export_manifest':{'commit':ACCEPT,'path':original_root+'/'+export_key,**pin(ev['texts'][export_key]['body'])},
    'original_stage_records':copy.deepcopy(run['stages']),
    'literal_type':outcome['literal_type'],'literal_type_sha256':outcome['literal_type_sha256'],
    'audit_literal_type':outcome['audit_literal_type'],'audit_literal_type_sha256':outcome['audit_literal_type_sha256'],
    'audit':{'commit':ACCEPT,'path':original_root+'/'+audit_key,**pin(audit_text)},
    'original_provider_replay_key':None,'trace_provider':None,
    'original_canonical_replay_key':None,'original_trace_sha256':None,
    'original_source_mode':None,'original_object_mode':None,
    'mode_qualification':'Hosted Git blobs are 100644. The retained original ZIP census/export does not attest filesystem permission modes; original modes remain unknown.',
    'new_ledger_membership':False,'current_reuse_only':True,
    'old_inputs_runtime_postchecks':'Three original stage records passed all41 preserved inputs and the exact5151-entry runtime; reused as original authority, no fresh old-binary audit.'
 }
}
current=copy.deepcopy(old)
current['purpose']='Source-only exact42 input closure: original41 unchanged plus the genuine EightContinuation original accepted in run51849676792. No new proof execution or activation.'
current['accepted_roots']=[EIGHT]
current['imports'].append(newrow)
current['eight_extension_authority']={'commit':ACCEPT,'outcome_path':ev['original_root']+'/OUTCOME.json',**pin(ev['outcome']['body'])}
chk('all_old41_complete_records_unchanged',current['imports'][:41]==old['imports'])
chk('all_old_provider_fields_unchanged',current['providers']==old['providers'])
chk('original_unknown_fields_preserved',all(a==b for a,b in zip(current['imports'][:41],old['imports'])))
dump('ACCEPTED_INPUTS42.json',current)
dump('accepted_eight/NEW_REUSE_RECORD.json',newrow)
dump('ACCEPTED_SOURCE_IDENTITIES.json',{'schema':1,'accepted_sources':source_records,'new_input_native_reexecutions':0,'archive_acquisitions':0})

source=(P/'draft/OuterElevenTenEighthNinthCompatibility.lean.txt').read_text()
audit=(P/'FullTypeAudit.lean.txt').read_text()
graph={row['module']:row['imports'] for row in current['imports']}
graph[MOD]=imports(source)
nodes=set(graph)
external=set(d for ds in graph.values() for d in ds if d not in nodes)
chk('only_Std_external',external=={'Std'})
visited=set();stack=[];order=[]
def visit(n):
    if n=='Std':return
    chk('acyclic_at_'+n,n not in stack)
    if n in visited:return
    stack.append(n)
    for d in graph[n]:visit(d)
    stack.pop();visited.add(n);order.append(n)
visit(MOD)
chk('all_43_nodes_reachable',visited==nodes and len(nodes)==43)
chk('direct_import_only_accepted_Eight',graph[MOD]==[EIGHT])
closure={'schema':1,'status':'SOURCE_ONLY_CLOSED_ACCEPTED_DEPENDENCY_GRAPH','accepted_inputs':42,'new_modules':1,'endpoints':1,'total_nodes':len(nodes),'project_edges':sum(d in nodes for ds in graph.values() for d in ds),'standard_edges':sum(d=='Std' for ds in graph.values() for d in ds),'direct_imports':graph[MOD],'accepted_graph':{k:v for k,v in graph.items() if k!=MOD},'target_graph':{MOD:graph[MOD]},'graph':graph,'topological_order':order,'all_nodes_reachable':True,'pending_dependency_modules':[],'source_status':'UNCOMPILED','new_object':None,'new_acceptance':None}
dump('SOURCE_CLOSURE.json',closure)
dump('ACCEPTED42_HANDOFF.json',{
 'schema':1,'status':'GENUINE_ACCEPTED_INPUT_SOURCE_PROJECTION_ONLY',
 'accepted_parent':ACCEPT,'old_inputs':41,'newly_reused_inputs':1,'total_accepted_inputs':42,
 'original41_manifest':pin(oldbytes),'current42_manifest':pin((P/'ACCEPTED_INPUTS42.json').read_bytes()),
 'all41_original_records_unchanged':True,'all_old_provider_maps_unchanged':True,
 'new_input_module':EIGHT,'original_object':newrow['object'],
 'original_source':newrow['source'],'original_target_record':target,
 'original_receipt_sha256':pin(ev['texts'][run_key]['body'])['sha256'],
 'original_outcome_sha256':pin(ev['outcome']['body'])['sha256'],
 'original_archive_acquisitions_by_current_author':0,'new_native_processes':0,
 'old_native_reexecutions':0,'all42_physical_restoration_performed':False,
 'new_source_acceptance':None,'known_unknowns':{'new_input_original_source_mode':None,'new_input_original_object_mode':None,'new_input_trace':None,'new_input_canonical_replay_key':None},
 'qualification':'New input acceptance is the published root original receipt. No current provider restoration or old-binary revalidation is asserted.'})

put('prior/OuterElevenTenNinthEightEighthContinuation.lean.txt',(R/'prior_EightEighth.lean.txt').read_bytes())
put('prior/INDEPENDENT_EIGHT_EIGHTH_SOURCE_REVIEW.json',(R/'prior_INDEPENDENT_SOURCE_REVIEW.json').read_bytes())
put('exploration/EIGHTH_JOINT_EXPLORATION.json',(R/'EIGHTH_JOINT_EXPLORATION.json').read_bytes())
# Preserve the bounded all-pair result without duplicating the large raw candidate rows.
all_ninth=json.loads((R/'NINTH_ALL_EXPLORATION.json').read_text())
dump('exploration/NINTH_ALL_RESULT_PROJECTION.json',{k:all_ninth[k] for k in ['status','incoming_domain','future_domain','incoming_rows','future_rows','excluded_pairs','rows']})
for name in ['explore_eighth_joint.py','explore_ninth_focused.py','explore_ninth_all.py']:
    put('exploration/'+name,(R/name).read_bytes())
dump('NON_DUPLICATION_AND_SCOPE.json',{
 'schema':1,
 'accepted_Eight':{'commit':ACCEPT,'source':pin(source_text),'conclusion_scope':'Ten correlated(U7,Q6) possibilities and the SAME A/P growing prefixes; no public U8/U9 restrictions of this new statement.'},
 'prior_uncompiled_35_pair_source':{'commit':'57d61d9d688d08fa6fc237f01ba82e4919822b03','root':'research/checkpoints/f86-ten-ninth-eight-eighth-continuation-source-20261225','source':pin((R/'prior_EightEighth.lean.txt').read_bytes()),'genuine_source_review':'ea20d8416f7bb98784bf79e030438fdf54ffe8eb','native_status':'UNCOMPILED','imported_by_new_source':False},
 'new_restrictions':{'excluded_U7_U8':[[6,7],[7,5],[10,10],[11,9]],'U9_equals9_when_U7_U8':[[9,9],[10,17]]},
 'comparison':'Each of the four excluded pairs occurs in the prior35 list. The two forcedU9 statements are not part of that prior endpoint. This source does not itself claim all31 remaining pairs.',
 'known_width_lower_bounds':'No novelty is claimed for the derived V>=15/W>=16/L>=17 needed for the ten-coordinate joins. Root has separately noted stronger accepted Foundation age/width consequences.',
 'separate_owned_work':'Fixed early Eight prefixes, not generic near-center Q10/Q11/Q14 first-exit restrictions.',
 'legacy_scope_limit':'No exact additional published U8 restriction was supplied in the retained legacy Eight handoff; this is a comparison of the pinned inspected statements, not an exhaustive repository novelty certification.'})

def declaration(text,name):
    m=re.search(r'^(?:private )?(?:theorem|def|abbrev) '+re.escape(name)+r'\b',text,re.M)
    assert m,name
    k=text.find(':=',m.start())
    return text[m.start():k].rstrip()

api=[]
foundation='P196.Foundations.LychrelDigitSums'
for name in ['carry_bounded','folded_carry_transition','folded_emission_no_overflow','folded_emission_overflow','folded_delay_update','canonical_next_no_overflow','canonical_next_overflow','canonical_admissible','admissible_next']:
    head=declaration(bodymap[foundation],name)
    api.append({'name':name,'provider_module':foundation,'provider_source':pin(bodymap[foundation]),'literal_header':head,'header_sha256':pin(head)['sha256']})
profiles='P196.Actual196NongrowthAdjacency.Profiles'
api.append({'name':'canonical_three_nongrowth_small','provider_module':profiles,'provider_source':pin(bodymap[profiles]),'literal_header':declaration(bodymap[profiles],'canonical_three_nongrowth_small')})
residual='P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual'
api.append({'name':'actual196_0001000_residual','provider_module':residual,'provider_source':pin(bodymap[residual]),'literal_header':declaration(bodymap[residual],'actual196_0001000_residual')})
api.append({'name':'actual196_0001000_ten_ninth_eight_continuation','provider_module':EIGHT,'provider_source':pin(source_text),'literal_header':declaration(source_text,'actual196_0001000_ten_ninth_eight_continuation')})
dump('API_BINDINGS.json',{'schema':1,'project_API_headers':api,'standard_API_pattern':{'source_reference':'accepted NineEighth association-repaired source86e58fca, retained as syntax provenance only','lemmas':['Fin.forall_fin_succ','Fin.elim0','Fin.cases','Bool.and_eq_true','Bool.or_eq_true','not_decide_eq_true','decide_eq_true_eq','Decidable.imp_iff_not_or','and_assoc','or_assoc'],'execution_claim':'No new API probe or Lean execution.'}})

prior=(R/'prior_EightEighth.lean.txt').read_text()
reuse=[]
for begin,end,label in [
 ('private theorem next_coordinate_bounds','private theorem scalar_incoming_eighth','exact bounds/list/symmetry helpers'),
 ('private theorem canonical_growth_three_small','/-- SAME-history necessary U8 restriction','exact canonical palindrome helper and seven-index')]:
    original=prior[prior.index(begin):prior.index(end)].strip()
    chk('exact_copied_'+label,original in source)
    reuse.append({'description':label,'prior_source_sha256':pin(prior)['sha256'],'exact_span':original,'span_sha256':pin(original)['sha256']})
public_start=source.index('theorem actual196_0001000_ten_eighth_ninth_compatibility')
hs=source.index('    (t : Nat)',public_start)
he=source.index('    columnSum d L 4 = 9 →',hs)
old_h=outcome['literal_type'].lstrip('\n').split('    columnSum d L 4 ≤ 8')[0]
chk('public_original_telescope_exact',source[hs:he]==old_h)
literal=source[hs:source.index(' := by',hs)]
audit_literal=audit[audit.index('    (t : Nat)'):audit.index(' :=\n')]
chk('full_literal_audit_exact',literal==audit_literal)
chk('one_public_endpoint',re.findall(r'^theorem (\S+)',source,re.M)==[ENDPOINT.split('.')[-1]])
chk('no_unsafe_proof_escape',not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b',source))
chk('finite_incoming_95_rows',len(re.findall(r'^private theorem incoming_row_',source,re.M))==95)
chk('finite_future_114_rows',len(re.findall(r'^private theorem future_row_',source,re.M))==114)
chk('all_cut_bounds_actual',all(t in source for t in ['carry A (V - 10)','carry P (W - 10)','carry U (L - 10)','carry (T U L) (L - 10)','carry (R U L) (L - 10)','carry (Q U L) (L - 10)','carry B ((L + 1) - 10)','carry C ((L + 1) - 10)']))
chk('same_history_arguments',('t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in source))
dump('SOURCE_COMPOSITION.json',{
 'schema':1,'source_status':'SOURCE_ONLY_UNCOMPILED','early_source_commit':EARLY,
 'source':pin(source),'audit':pin(audit),'unchanged_copied_spans':reuse,
 'new_physical_model':'Ten-record extension of the prior Nine-record folded carry/emission/delay bridge; actual cut at width-10, with all ten coordinates explicit.',
 'new_mathematical_content':'Two actual growing canonical predecessor rows constrain U9; original six future transitions and terminal smallness constrain the SAME U9. Four pairs contradict and two pairs force9.',
 'tables':{'incoming_rows':95,'incoming_leaves':7220,'future_rows':114,'future_leaves':7296},
 'new_public_type':literal,'new_public_type_sha256':pin(literal)['sha256'],
 'stated_original_premises':14,'stated_original_binders':17,
 'no_new_age_width_or_witness_premise':True,'original_future_canonical_transport':'Copied full hTrow/hRrow/hQrow and canonical transitions from the prior inspected draft; applies to original hcan and hpal only.',
 'scalar_final_join':'Isolated Nat-only join_ninth_bounds consumes incoming/future bounds; no arithmetic solver is asked to unfold the actual orbit or canonical predicates.',
 'not_imported':['uncompiled prior EightEighth35 source','pending Middle/FiveNine source','third-growth finite or bridge modules'],
 'new_native_processes':0,'new_artifact_acquisitions':0,'ref_mutations':0})

dump('ORIGINAL_ACCEPTANCE_REUSE_CHECKS.json',{'schema':1,'status':'AUTHOR_SOURCE_AND_EXISTING_RECEIPT_CHECKS_PASS','all_checks_pass':all(c['passed'] for c in checks),'check_count':len(checks),'checks':checks,'no_fresh_old_binary_audit':True,'new_source_uncompiled':True})
put('COMPLETE_PACKET.py',Path(__file__).read_bytes())
files=sorted(q for q in P.rglob('*') if q.is_file() and q.name not in {'SOURCE_MANIFEST.json','BODY_BINDINGS.json'})
rows=[{'file':str(q.relative_to(P)),**pin(q.read_bytes())} for q in files]
dump('SOURCE_MANIFEST.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','excludes':['SOURCE_MANIFEST.json','BODY_BINDINGS.json'],'files':rows})
files=sorted(q for q in P.rglob('*') if q.is_file() and q.name!='BODY_BINDINGS.json')
dump('BODY_BINDINGS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','excludes':['BODY_BINDINGS.json'],'files':[{'file':str(q.relative_to(P)),**pin(q.read_bytes())} for q in files]})
payload={str(q.relative_to(P)):q.read_text() for q in sorted(P.rglob('*')) if q.is_file()}
(R/'final_payload.json').write_text(json.dumps(payload,ensure_ascii=False))
(R/'final_records.json').write_text(json.dumps({k:pin(v) for k,v in payload.items()},indent=2)+'\n')
print(json.dumps({'files':len(payload),'bytes':sum(len(v.encode()) for v in payload.values()),'checks':len(checks),'graph':{k:closure[k] for k in ['accepted_inputs','new_modules','endpoints','total_nodes','project_edges','standard_edges']},'source':pin(source),'audit':pin(audit)},indent=2))
