#!/usr/bin/env python3
"""Bounded independent saved-DATA review of the Seventeenth modulo insertion.
No Lean, controller, project helper, model, subprocess, network or ref operation.
The two author arithmetic-enumeration predicates are authenticated, not rerun.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

COMMIT = 'a7df426dae7cec5c0927c61b0e06ada2658e9935'
PARENT = '60940af713e7961ff8e151f8d858f3f77b13b391'
TREE = '68616ab30a1c3a98023e8fe29bc784a50deda659'
PACKET = '99ad5237beebb7c4e8bfc88107728fd4a8e0d8a3'
PREFIX = 'research/checkpoints/f86-seventeenth-carry-modulo-source-20261225'
INSERTION = '  have hMod17 : (8 + carry P (W - 17)) % 10 = 8 + carry P (W - 17) :=\n    Nat.mod_eq_of_lt (by omega)\n  rw [hMod17] at emit17\n'

def fp(b):
    if isinstance(b, str): b = b.encode('utf-8')
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(), 'mode': '100644'}

def encode(v): return (json.dumps(v, ensure_ascii=False, indent=2) + '\n').encode()

def tree_hash(rows):
    raw = b''.join((('40000' if r['type']=='tree' else r['mode'])+' '+r['path']).encode()+b'\0'+bytes.fromhex(r['sha']) for r in sorted(rows,key=lambda r:(r['path']+('/' if r['type']=='tree' else '')).encode()))
    return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()

def declarations(s, author_selector=False):
    matches=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',s));out={}
    for i,m in enumerate(matches):
        part=s[m.start():matches[i+1].start() if i+1<len(matches) else len(s)]
        n=part.index(':=') if author_selector else part.find(' := by')
        if n<0:n=part.index(' :=')
        out[m.group(1)]={'header':part[:n],'body':part[n:],'complete':part}
    return out

def verify(root):
    records=[]
    def check(n,b):records.append({'name':n,'passed':bool(b)})
    def read(n):
        p=root/n
        if not p.is_file() or p.is_symlink():raise ValueError('required regular input '+n)
        return p.read_bytes()
    def js(n):return json.loads(read(n))
    def current(n):return read('input/current/'+n)
    def cj(n):return json.loads(current(n))
    recipe=js('DATA_INPUT_RECIPE.json')
    for row in recipe['files']:
        check('whole_input:'+row['file'],fp(read(row['file']))=={k:row[k] for k in ('bytes','sha256','git_blob_sha1','mode')})
    raw=js('CURRENT_RAW.json');actual={r['path']:r for r in raw['packet']['tree'] if r['type']=='blob'}
    check('actual_commit_tree_parent',raw['commit']['sha']==COMMIT and raw['commit']['tree']['sha']==TREE and [x['sha'] for x in raw['commit']['parents']]==[PARENT])
    check('actual_complete14_file_packet',raw['packet']['sha']==PACKET and raw['packet']['truncated'] is False and len(actual)==14)
    rows=js('LOCAL_CURRENT_ROWS.json')
    check('exact_current_path_set',set(actual)=={r['file'] for r in rows})
    for row in rows:
        a=actual[row['file']]
        check('current_actual_git_identity:'+row['file'],(a['mode'],a['sha'],a['size'])==(row['mode'],row['git_blob_sha1'],row['bytes']) and fp(current(row['file']))=={k:row[k] for k in ('bytes','sha256','git_blob_sha1','mode')})
    dirs={}
    for r in raw['packet']['tree']:
        parent,_,name=r['path'].rpartition('/');dirs.setdefault(parent,[]).append({**r,'path':name})
    check('raw_packet_tree_recomputed',tree_hash(dirs[''])==PACKET)
    for r in raw['packet']['tree']:
        if r['type']=='tree':check('raw_nested_tree:'+r['path'],tree_hash(dirs[r['path']])==r['sha'])
    parts=['research','checkpoints',PREFIX.split('/')[-1]]
    for i,t in enumerate(raw['spine']):
        check('actual_path_spine_hash:'+str(i),tree_hash(t['tree'])==t['sha'])
        check('actual_path_spine_link:'+str(i),next(x['sha'] for x in t['tree'] if x['path']==parts[i])==(raw['spine'][i+1]['sha'] if i<2 else PACKET))
    check('actual_top_tree_path',raw['spine'][0]['sha']==TREE)
    compare=raw['compare']
    check('exact14_additions_current_root_only',compare['base']==PARENT and compare['head']==COMMIT and len(compare['files'])==14 and {x['filename'] for x in compare['files']}=={PREFIX+'/'+x for x in actual} and all(x['status']=='added' for x in compare['files']))
    remote=js('WHOLE_CURRENT_READBACK.json')
    check('all14_fresh_complete_saved_Git_reads',len(remote['rows'])==14 and all(r['whole_remote_body_equal'] for r in remote['rows']))

    spec=cj('REPAIR_SPEC.json');old=current('original/Source.lean.txt').decode();new=current(spec['source_file']).decode();audit=current('FullTypeAudit.lean.txt').decode()
    check('current_exact_source',fp(new)==spec['current_source'] and fp(new)['sha256']=='d0b51b8d23792633c11ec4b13db817077148dd80226820063362449193b46432')
    check('original_exact_source',fp(old)==spec['original_source'] and fp(old)['sha256']=='bd38263ddc7706ce378db95d707375df536bf4463505ab0c2ea5f66c3dd59c35')
    check('unchanged_full_audit',fp(audit)==spec['audit'] and current('FullTypeAudit.lean.txt')==current('original/FullTypeAudit.lean.txt'))
    check('exact126_byte_insertion',spec['insertion']==INSERTION and len(INSERTION.encode())==126 and len(new.encode())==len(old.encode())+126)
    a,b=declarations(old),declarations(new)
    check('exact36_declaration_order',len(a)==len(b)==36 and list(a)==list(b))
    for name in a:
        check('all_headers_unchanged:'+name,a[name]['header']==b[name]['header'])
        if name!='incoming_nine_bound':check('all_other_bodies_unchanged:'+name,a[name]['body']==b[name]['body'])
    before,after=a['incoming_nine_bound']['body'],b['incoming_nine_bound']['body']
    check('exact_scoped_forward',before.count(spec['anchor'])==1 and after==before.replace(spec['anchor'],INSERTION+spec['anchor'],1))
    check('exact_whole_inverse',new.count(INSERTION)==1 and new.replace(INSERTION,'',1)==old)
    check('existing_bound_before_insertion','have bit17 := row_bit P W (W - 17) hP (Nat.sub_le W 17)' in before and before.index('have bit17')<before.index('have emit17'))
    check('exact_known_opaque_term_in_existing_equality','have emit17 : U 17 = P 17 % 10 + (8 + carry P (W - 17)) % 10 := by' in before)
    check('normalization_precedes_same_quotient_split',after.index(INSERTION)<after.index('have hP17 : P 17 = 1 ∨ P 17 = 10'))
    check('modulo_lemma_used_and_no_new_guard',INSERTION.count('Nat.mod_eq_of_lt')==1 and 'rw [hMod17] at emit17' in after and a['incoming_nine_bound']['header']==b['incoming_nine_bound']['header'])
    check('same_original_predecessor_scope','(hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)' in b['incoming_nine_bound']['header'] and 'hP.2.2.1 17 (by omega)' in after)
    check('same_delayed_next_digit_bound','have hdelay : (P 17 + carry P (W - 18)) % 10 ≤ 2 := by' in after)
    check('imports_options_exact',re.findall(r'(?m)^(?:import|set_option)[^\n]*',new)==re.findall(r'(?m)^(?:import|set_option)[^\n]*',old))
    check('no_new_unsafe_proof_escape',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',new))

    prior=js('input/prior_review/INDEPENDENT_SOURCE_REVIEW.json')
    check('genuine_bb5b_current_source_only',prior['schema']==1 and prior['status']=='PASS_UNCOMPILED' and prior['candidate']['commit']==spec['original_source_commit']=='d83c83c857fe4a57c31ea5ef278da8003885bf6b')
    check('genuine_prior_full_source_and_audit',fp(old)=={k:prior['source'][k] for k in ('bytes','sha256','git_blob_sha1','mode')} and fp(audit)=={k:prior['audit'][k] for k in ('bytes','sha256','git_blob_sha1','mode')})
    endpoint=spec['endpoint'].split('.')[-1];marker='theorem '+endpoint
    source_type=new.split(marker,1)[1].split(' := by',1)[0];literal=audit.split('\nexample',1)[1].split(' := by',1)[0]
    check('entire_public_suffix_exact',new[new.index(marker):]==old[old.index(marker):])
    check('complete_source_type_with_initial_LF',source_type==prior['complete_source_type']==prior['full_type'] and source_type.startswith('\n'))
    check('complete_literal_audit_with_initial_LF',literal==prior['complete_literal_audit_type']==prior['full_literal_type'] and literal.startswith('\n'))
    telescope=source_type[:source_type.index(' :\n')]
    check('full_original_telescope_exact',telescope==prior['public_telescope'])
    check('original17_14_five_no_added_premise',(spec['original_binders'],spec['original_premises'],spec['conclusion_implications'])==(17,14,5) and type(spec['additional_public_premises']) is list and spec['additional_public_premises']==[])
    check('audit_exact_endpoint_application','t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree' in audit)
    check('no_new_current_admission',spec['native_acceptance'] is False and spec['control_approval'] is False and prior['native_acceptance'] is None)
    # The serialized declaration header intentionally has no appended transport LF.
    author_decl=declarations(old,author_selector=True)
    check('exact_public_header_transport',current('PUBLIC_SOURCE_TYPE.lean.txt').decode()==author_decl[endpoint]['header'])
    check('preserved_initial_terminal_LF_error',current('history/INITIAL_PUBLIC_SOURCE_TYPE.lean.txt')==current('PUBLIC_SOURCE_TYPE.lean.txt')+b'\n')
    initial=cj('history/INITIAL_AUTHOR_DATA_CHECKS.json')
    check('preserved_original_author_failure',initial['failed']>0 and bool(cj('history/PUBLIC_TYPE_TRANSPORT_CORRECTION.json')))

    run=js('input/actual_failure/OriginalRun.json');log=current('original/compile.log').decode()
    check('actual_log_exact',fp(log)==spec['original_compile_log'] and log.count(':1134:31: error: omega could not prove the goal:')==2)
    check('actual_log_opaque_division_exact',log.count('d := ↑(8 + carry P (W - 17)) / 10')==2)
    check('actual_failed_head_and_scope',run['source_commit']==spec['original_native_head']=='05889c54e74681e5a4af70b8d2ae9a3ee31bc15e' and run['scope']=={'accepted_inputs':57,'new_modules':1,'new_endpoints':1,'native_stages':3})
    check('actual_one_failed_stage_no_new_object',run['status']=='failed' and run['native_processes_started']==1 and len(run['stages'])==1 and run['stages'][0]['returncode']==1 and run['stages'][0]['postcheck']['new_object_hashes']=={} and run['targets']==[])
    check('actual_original_log_stage_join',run['stages'][0]['log_sha256']==fp(log)['sha256'])
    check('observed_failure_is_current_seventeenth',spec['observed_failure_applies_directly_to_this_module'] is True and spec['actual_failed_run']==52044631773 and spec['actual_failed_job']==160921217986)

    contexts=js('CURRENT_CONTEXT_FETCHES.json')
    for name,row in contexts.items():
        check('whole_current_context_remote:'+name,row['content'].encode()==read('input/current_context/'+name) and fp(row['content'])['git_blob_sha1']==row['sha'])
    accepted=js('input/current_context/accepted_imports.json');closure=js('input/current_context/EXACT_SOURCE_CLOSURE.json');admission=js('input/current_context/ROOT_NATIVE_ACCEPTANCE.json')
    imports=accepted['imports'];graph=closure['graph']
    check('exact57_accepted_records',len(imports)==len({x['module'] for x in imports})==57 and set(closure['accepted_graph'])=={x['module'] for x in imports})
    for row in imports:
        check('accepted_source_graph:'+row['module'],row['imports']==closure['accepted_graph'][row['module']])
        check('accepted_object_actual_snapshot:'+row['module'],run['accepted_import_snapshot'][row['module'].replace('.','/')+'.olean']==row['object']['sha256'])
    check('exact_actual_source_graph',run['source_graph']==graph and len(graph)==58)
    check('exact_project_standard_edges',sum(x in graph for v in graph.values() for x in v)==95 and sum(x not in graph for v in graph.values() for x in v)==5)
    check('target_single_import_unchanged',closure['target_graph']=={spec['module']:re.findall(r'(?m)^import\s+(\S+)',new)})
    check('genuine_accepted_first_prefix_only',admission['accepted_inputs_before']==56 and admission['branch_closure_count_after']==57 and admission['accepted_modules']==admission['accepted_endpoints']==1)
    check('target_not_in_accepted_pool',spec['module'] not in {x['module'] for x in imports} and accepted['old_source_compilations']==accepted['old_replays']==0)

    # Reproduce only the 83 structural author predicates, not the two enumerations.
    auth=cj('AUTHOR_DATA_CHECKS.json');translated=[]
    def ach(n,v):translated.append({'name':n,'passed':bool(v)})
    x,y=declarations(old,True),declarations(new,True)
    ach('original immutable source',fp(old)==spec['original_source'])
    ach('current immutable source',fp(new)==spec['current_source'])
    ach('unchanged whole literal audit',current('FullTypeAudit.lean.txt')==current('original/FullTypeAudit.lean.txt') and fp(audit)==spec['audit'])
    ach('same declaration names and order',list(x)==list(y))
    for name in x:
        ach('unchanged header:'+name,x[name]['header']==y[name]['header'])
        if name!='incoming_nine_bound':ach('unchanged other body:'+name,x[name]['body']==y[name]['body'])
    bef,aft=x['incoming_nine_bound']['body'],y['incoming_nine_bound']['body']
    ach('exact private insertion',bef.count(spec['anchor'])==1 and aft==bef.replace(spec['anchor'],spec['insertion']+spec['anchor'],1))
    ach('exact whole-source inverse',new.count(spec['insertion'])==1 and new.replace(spec['insertion'],'',1)==old)
    ach('existing carry bit17 bound','have bit17 := row_bit P W (W - 17) hP (Nat.sub_le W 17)' in bef)
    ach('entire public suffix unchanged',old[old.index('theorem actual196_'):]==new[new.index('theorem actual196_'):])
    ach('public source type exact',current('PUBLIC_SOURCE_TYPE.lean.txt').decode()==x[endpoint]['header'])
    ach('no sorry admit axiom tokens',not re.search(r'\b(sorry|admit|axiom)\b',new))
    ach('original complete error exact',fp(current('original/compile.log'))==spec['original_compile_log'])
    ach('original public dimensions retained',spec['original_binders']==17 and spec['original_premises']==14 and spec['conclusion_implications']==5 and spec['additional_public_premises']==[])
    check('all83_structural_author_predicates_exact',len(translated)==83 and translated==auth['records'][:-2] and all(x['passed'] for x in translated))
    check('all85_saved_author_records_authenticated',auth['checks']==85 and auth['failed']==0 and len(auth['records'])==85 and [x['name'] for x in auth['records'][-2:]]==['exact residual arithmetic models','carry-bit modulo reduction'])
    failed=[x for x in records if not x['passed']]
    return {'schema':1,'status':'PASS_INDEPENDENT_SOURCE_DATA' if not failed else 'FAIL_INDEPENDENT_SOURCE_DATA',
            'candidate':COMMIT,'check_count':len(records),'failed':len(failed),'checks':records,
            'source':fp(new),'audit':fp(audit),'author_saved_records':85,'author_structural_records_reproduced':translated,
            'author_arithmetic_enumerations_not_rerun':2,'full_type':source_type,'full_literal_type':literal,
            'execution':{'Lean':0,'controller':0,'project_helper':0,'model':0,'original_acquisition':0,'ref_action':0}}

if __name__=='__main__':
    report=verify(Path(sys.argv[1]));Path(sys.argv[2]).write_bytes(encode(report))
    print(json.dumps({'check_count':report['check_count'],'failed':report['failed'],'failed_names':[x['name'] for x in report['checks'] if not x['passed']]}))
    raise SystemExit(1 if report['failed'] else 0)
