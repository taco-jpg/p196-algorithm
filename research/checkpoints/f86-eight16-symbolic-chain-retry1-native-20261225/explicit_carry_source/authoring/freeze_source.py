from pathlib import Path
import json, hashlib, re

TRANSFER=json.loads(Path('/home/agent/root127_source_transfer.json').read_text())

def spec(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}

def freeze(kind):
    checks=[]
    def ck(name,ok):
        checks.append({'name':name,'passed':bool(ok)})
        if not ok: raise AssertionError(name)
    if kind=='eight18':
        B=Path('/home/agent/cap_eight18_repair1_gate_f3_0001/packet/repair_source')
        O=Path('/home/agent/root_eight18_explicit_carry_source/packet')
        root='research/checkpoints/f86-eight18-explicit-carry-source-20261225'
        parent='1e94e922aa8118fb80c57e0fe747c1cc0db2b11a'
        parent_tree='25acf13374d6f04aea68ad78363b58900fa64270'
        prior_commit='e41f92f2b07a34d0ef8e409a99c83ce5662af0d6'
        prior_root='research/checkpoints/f86-eight18-proof-repair1-source-20261225'
        source_name='draft/OuterElevenTenEightFourNineEighteen.lean.txt'
        audit_name='draft/ImportedAudit.lean.txt'
        D=Path('/home/agent/root_eight_explicit_carry_repairs/eight18')
        old=(B/source_name).read_bytes(); src=(D/'Source.lean.txt').read_bytes()
        delta=json.loads((D/'PROOF_DELTA.json').read_text())
        ck('exact current repair1 native source',len(old)==29824 and spec(old)['sha256']=='7a96feb3ea46ea6ef4126844148af058d49dfbb087b16f26dc44a1a0594e6191')
        ck('exact carry repair2 source',len(src)==30052 and spec(src)['sha256']=='20aab6b2f3c064eb0cd3c6c5a3cc799b6caa8c8131d64ea4b735d834820ae0df')
        before=delta['before']; after=delta['after']; expected_count=57
        endpoint='actual196_0001000_ten_eight_four_nine_eighteen'
        expected_headers=36; expected_suffix=8830
    else:
        B=Path('/home/agent/audit_second38_cc566_source/packet')
        O=Path('/home/agent/root_second38_decidable_source/packet')
        root='research/checkpoints/f86-five-nine-eighth-second-decidable-source-20261225'
        parent=prior_commit='cc56600377331d0835a316a768c8e28e22d5cd75'
        parent_tree='4f12b8ff31f9363bddc8e17d487c34fe4f7e27c3'
        prior_root='research/checkpoints/f86-five-nine-eighth-second-simp-repair-source-20261225'
        source_name='draft/OuterElevenFiveNineEighthSecondSupport.lean.txt'
        audit_name='draft/FullTypeAudit.lean.txt'
        old=(B/source_name).read_bytes()
        ck('exact cc566 current source',len(old)==19251 and spec(old)['sha256']=='28dec2cca4dcfe4ab7beef6b621c9471ed1aec62cab62f449597e50b9e254b9f')
        ck('exact fresh current Git whole source',old==TRANSFER['second38_source'].encode())
        before='  all_goals revert hpCases hCompatible5 hCompatible6\n  all_goals decide\n'
        after='  all_goals unfold SecondEighthPorts SecondEighthPairs\n'+before
        src=old.decode().replace(before,after,1).encode()
        delta={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','before':before,'after':after,'reason':'Expose the two result predicates so ordinary kernel decide can synthesize their Decidable instances. The prior source did not reach native execution.','prior_source':spec(old),'source':spec(src),'model_evaluations':0,'Lean_processes':0,'provider_original_requests':0}
        expected_count=102; endpoint='actual196_0001000_eleven_five_nine_eighth_second_support'
        expected_headers=17; expected_suffix=3518
    O.mkdir(parents=True,exist_ok=True)
    def put(n,b):
        p=O/n; p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b if isinstance(b,bytes) else b.encode());p.chmod(0o644)
    def write(n,v): put(n,json.dumps(v,indent=2,ensure_ascii=False)+'\n')
    manifest=json.loads((B/'SOURCE_MANIFEST.json').read_text()); bindings={}
    extra_bindings={}
    if kind=='second38':
        materialization=json.loads(Path('/home/agent/audit_second38_cc566_source/MATERIALIZATION.json').read_text())
        extra_bindings={r['path']:r for r in materialization['rows']}
        ck('complete current cc566 materialization',materialization['commit']==prior_commit and materialization['files']==102 and materialization['packet_tree']=='b13cf6af2fe474f5fb5ffd354c0ec2ecfb3382fd')
    for p in sorted(B.rglob('*')):
        if p.is_file():
            name=str(p.relative_to(B)); bindings[name]=spec(p.read_bytes())
            if name!='SOURCE_MANIFEST.json':
                declared=manifest['files'].get(name,extra_bindings.get(name))
                ck('complete prior body '+name,declared is not None and all(bindings[name][k]==declared[k] for k in ['bytes','sha256','git_blob_sha1']))
    ck('complete prior packet count',len(bindings)==expected_count)
    ck('one exact proof span',old.decode().count(before)==1 and src.decode().count(after)==1)
    ck('complete forward inverse',old.decode().replace(before,after,1)==src.decode() and src.decode().replace(after,before,1)==old.decode())
    headers=lambda s:re.findall(r'(?m)^(?:private )?theorem\s+[\s\S]*? := by',s)
    ck('all theorem headers unchanged',headers(old.decode())==headers(src.decode()) and len(headers(src.decode()))==expected_headers)
    mark='theorem '+endpoint
    suffix=src[src.index(mark.encode()):]
    ck('full public suffix exact',suffix==old[old.index(mark.encode()):] and len(suffix)==expected_suffix)
    ck('all imports and options unchanged',re.findall(r'(?m)^(?:import|set_option) .+$',src.decode())==re.findall(r'(?m)^(?:import|set_option) .+$',old.decode()))
    audit=(B/audit_name).read_bytes()
    ck('no admitted or native decision code',not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b',src.decode()+audit.decode()))
    put(source_name,src); put(audit_name,audit); put('prior_source/'+Path(source_name).name,old)
    write('PROOF_DELTA.json',delta)
    write('PRIOR_SOURCE_BINDINGS.json',{'schema':1,'commit':prior_commit,'root':prior_root,'verified_complete_bodies':expected_count,'files':bindings,'qualification':'Complete prior bodies were read and checked against their exact published manifest or complete current materialization receipt. The entire prior packet stays immutable at the stated commit.'})
    put('prior_source/SOURCE_MANIFEST.json',(B/'SOURCE_MANIFEST.json').read_bytes())
    if kind=='eight18':
        ck('same exact audit',len(audit)==3070 and spec(audit)['sha256']=='96e05ca88e33941d585dcb5b0e4cfe64a48e2b8a0bf62c9920621a21043e61cf')
        put('ACCEPTED_INPUTS43.json',(B/'ACCEPTED_INPUTS43.json').read_bytes())
        pub=json.loads((B/'PUBLIC_TYPES.json').read_text()); ck('original17 binders14 premises',pub['original_binders']==17 and pub['original_premises']==14 and pub['additional_history_age_growth_premises']==0)
        put('PUBLIC_TYPES.json',(B/'PUBLIC_TYPES.json').read_bytes())
        ep=json.loads((B/'ENDPOINTS.json').read_text());old_ep=json.loads((B/'ENDPOINTS.json').read_text());ep['endpoints'][0]['source_sha256']=spec(src)['sha256'];write('ENDPOINTS.json',ep)
        cl=json.loads((B/'EXACT_SOURCE_CLOSURE.json').read_text());old_cl=json.loads((B/'EXACT_SOURCE_CLOSURE.json').read_text())
        targets=[n for n in cl['nodes'] if n['module']==cl['root']];ck('one pending target',len(targets)==1);targets[0]['source_sha256']=spec(src)['sha256']
        ck('same exact43 accepted nodes',cl['nodes'][:-1]==old_cl['nodes'][:-1] and cl['accepted_inputs']==43 and cl['counts']=={'nodes':44,'project_edges':80,'standard_edges':5})
        write('EXACT_SOURCE_CLOSURE.json',cl)
        review=Path('/home/agent/cap_eight18_repair1_gate_f3_0001/packet/repair_source_review/INDEPENDENT_SOURCE_REVIEW.json').read_bytes()
        ck('prior genuine source review exact',len(review)==13794 and spec(review)['sha256']=='05bf8855880a7e44de00a28d7193c0780b7feeec225a05efd663d9239e29a199')
        put('prior_review/INDEPENDENT_SOURCE_REVIEW.json',review)
        for key,filename,sz,sha in [('outcome','OUTCOME.json',5577,'50eb68fbc5a1162f81550553e9ccc286f4c0155cc78b5191085eb3704b313cb6'),('readback','SOURCE_READBACK.json',41968,'3ff08502c04e69767c3f04ee1dbf9f0fb064dc702b262ba41c058ce1dbc10738')]:
            b=TRANSFER[key].encode();ck('exact original custody '+filename,len(b)==sz and spec(b)['sha256']==sha);put('original_repair1_failure/'+filename,b)
        authority={'actual_failed_native_head':'50ee43c49b01f792bf5ba383e0e1e799233c77e3','actual_failed_native_run':51884678468,'actual_failed_native_job':160411962012,'attempt':1,'actual_failure_custody':parent,'actual_failure_readback':'72adca5992db5ba39b1638e1b0c14fb828998ccd','prior_genuine_source_review':'6e1925da747010992adc74dd9a0f6b8230b8b71f','original_acquisitions':{'job_log':1,'artifact':1},'original_library':'libfile_45b8ff63bf9481918f39c3622ef359a6','original_library_version':0,'new_native_attempts':0}
        scope={'accepted_inputs':43,'new_modules':1,'endpoints':1,'stages':3,'original_binders':17,'original_premises':14}
    else:
        ck('same exact5431 audit',len(audit)==5431 and spec(audit)['sha256']=='8f82357f5d351179d7ba1426f0d887803ff5066eeecc4b97ce5ce1c4a2f1cad3')
        im=json.loads((B/'INPUT_BINDINGS38.json').read_text());prior_im=json.loads((B/'INPUT_BINDINGS38.json').read_text());im['current_target']['source']={k:v for k,v in spec(src).items() if k!='mode'};write('INPUT_BINDINGS38.json',im)
        ck('only current source input descriptor changed',{k:v for k,v in im.items() if k!='current_target'}=={k:v for k,v in prior_im.items() if k!='current_target'} and im['current_target']['audit']==prior_im['current_target']['audit'])
        put('EXACT_SOURCE_CLOSURE.json',(B/'EXACT_SOURCE_CLOSURE.json').read_bytes())
        cl=json.loads((B/'EXACT_SOURCE_CLOSURE.json').read_text());ck('same accepted38 and39nodes68edges5Std',cl['accepted_inputs']==38 and cl['project_nodes']==39 and cl['project_edges']==68 and cl['Std_edges']==5 and cl['first_source_not_imported'])
        pub=json.loads((B/'PUBLIC_TYPES.json').read_text());pub['source']={'file':source_name,**{k:v for k,v in spec(src).items() if k!='mode'}};pub['independent_source_review']=None;write('PUBLIC_TYPES.json',pub)
        ck('original19 binders16 premises',pub['original_binders']==19 and pub['original_premises']==16 and pub['public_new_width_or_time_assumptions']==0)
        put('CALCULATION_CUSTODY.json',(B/'CALCULATION_CUSTODY.json').read_bytes())
        put('prior_source/ROOT_DRAFT_DELTA.json',(B/'ROOT_DRAFT_DELTA.json').read_bytes())
        put('prior_source/MATERIALIZATION.json',Path('/home/agent/audit_second38_cc566_source/MATERIALIZATION.json').read_bytes())
        authority={'bypassed_disabled_controls':'1af83e27c13e42d3224103eb60296d46ae4e0a28','prior_control_review':'0316823e5a79017ebb4bc3fda579f2579f389c1f','native_attempts_of_second38':0,'source_review_finding_author':'cap_continuation','source_review_finding':'SecondEighthPorts and SecondEighthPairs must be exposed before ordinary decide can synthesize their instances.','current_delta_author':'root64','finite_model_reruns':0,'prior304_model_preserved':True}
        scope={'accepted_inputs':38,'new_modules':1,'endpoints':1,'stages':3,'original_binders':19,'original_premises':16}
    write('AUTHORITY_BINDINGS.json',{'schema':1,'sole_parent':parent,'parent_tree':parent_tree,'prior_source':prior_commit,'prior_root':prior_root,'source_author':'root64','independent_current_source_review':'PENDING',**authority})
    write('STATUS.json',{'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','P196_status':'UNDECIDED','source':{'file':source_name,**spec(src)},'audit':{'file':audit_name,**spec(audit)},'scope':scope,'full_public_suffix':spec(suffix),'all_theorem_headers':expected_headers,'native_acceptance':False})
    put('README.md',f'# {kind} narrow proof repair\n\nThis source is UNCOMPILED. The full public suffix, theorem hypotheses and conclusions, audit, imports and options remain unchanged. The exact prior packet is retained at {prior_commit}. Only the recorded private proof span changes. A genuine independent source review and the approved native compilation, replay and full-type audit remain required. P196 is UNDECIDED.\n')
    put('authoring/freeze_source.py',Path(__file__).read_bytes())
    write('AUTHOR_CHECKS.json',{'schema':1,'all_pass':True,'check_count':len(checks),'checks':checks,'Lean_processes':0,'model_evaluations':0,'provider_original_requests':0})
    write('SOURCE_MANIFEST.json',{'schema':1,'root':root,'publication_parent':parent,'files':{str(p.relative_to(O)):spec(p.read_bytes()) for p in sorted(O.rglob('*')) if p.is_file() and str(p.relative_to(O))!='SOURCE_MANIFEST.json'},'excludes':['SOURCE_MANIFEST.json'],'current_source':spec(src),'current_audit':spec(audit),'independent_source_review':'PENDING','native_acceptance':False})
    rows=[{'path':root+'/'+str(p.relative_to(O)),'mode':'100644','type':'blob','content':p.read_text()} for p in sorted(O.rglob('*')) if p.is_file()]
    payload=O.parent/'GIT_PAYLOAD.json';payload.write_text(json.dumps(rows,ensure_ascii=False))
    result={'kind':kind,'root':root,'parent':parent,'parent_tree':parent_tree,'files':len(rows),'checks':len(checks),'payload_chars':len(payload.read_text()),'source':spec(src),'audit':spec(audit),'packet':str(O)}
    (O.parent/'BUILD_RESULT.json').write_text(json.dumps(result,indent=2)+'\n'); print(json.dumps(result))

if __name__=='__main__':
    freeze('eight18')
    freeze('second38')
