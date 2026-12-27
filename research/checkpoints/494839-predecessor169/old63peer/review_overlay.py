"""Independent byte/API/proof-association review. No Lean or finite predicate evaluation."""
from pathlib import Path
import json, hashlib, re, shutil

R=Path('/workspace/scratch/494839441414')
A=R/'frontier_terminal65_append_repair'
O=R/'frontier_terminal65_negative_certificate'
W=Path(__file__).parent
W.mkdir(parents=True,exist_ok=True)
def pin(value):
    b=value.encode() if isinstance(value,str) else value
    return {'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
def save(name,value):
    text=json.dumps(value,ensure_ascii=False,indent=2)+'\n'
    (W/name).write_text(text)
    return pin(text)
def read(name):return json.loads((A/name).read_text())
checks=[]
def check(label,condition):
    checks.append({'id':label,'pass':bool(condition)})
    if not condition:raise AssertionError(label)
def triple(r):return {k:r[k] for k in ['git_blob','bytes','sha256']}
expected={'HANDOFF.json':'b9cf18f7693dc110903d8964a9d20569ae7b1fd3','FILE_INDEX.json':'5393276330646474bb590020200c47cfd3569e6d','SOURCE_INDEX.json':'8fff7d44fa421518bd18afaede8411ca91f7445a','WHOLE_SOURCE_INVERSES.json':'3ac7d60551866ca5a42331f396d49de78e8e0907','CHANGED_ASSEMBLY_API.json':'fa254fcd432e8f3eb60362330d0bb19605f3f4cd','history/old-author/SOURCE_INDEX.json':'b297dc0fe7f796a124c0614f6a3ce4c0d2b9bb9e','history/old-author/FILE_INDEX.json':'0cad724614ff3d2ac26fb13d0f32be746b7d04f8'}
for n,h in expected.items():check('frozen.'+n,pin((A/n).read_bytes())['git_blob']==h)
current=read('SOURCE_INDEX.json');prior=read('history/old-author/SOURCE_INDEX.json');inv=read('WHOLE_SOURCE_INVERSES.json');public=read('PUBLIC_API.json');oldpublic=read('history/old-author/PUBLIC_API.json');changedapi=read('CHANGED_ASSEMBLY_API.json')
cs={r['module']:r for r in current['files']};ps={r['module']:r for r in prior['files']};ops={r['module']:r for r in inv['operations']}
check('module_set',cs.keys()==ps.keys());check('order',current['build_order']==prior['build_order']);check('63_sources',len(cs)==63);check('38_inverse_operations',len(ops)==38)
source_records=[];declaration_records=[];changed_records=[];sources={};previous={};all_current={};all_previous={}
decl_re=re.compile(r'(?m)^(def|theorem) ([A-Za-z_][A-Za-z_0-9]*)\b')
def declarations(text):
    result=[]
    for m in decl_re.finditer(text):
        n=re.search(r'(?m)^(?:def |theorem |#print |end )',text[m.end():]);end=m.end()+n.start() if n else len(text)
        full=text[m.start():end].rstrip();head,body=full.split(':=',1)
        result.append({'kind':m.group(1),'name':m.group(2),'type':head.rstrip(),'body':body.strip(),'full':full,'start_byte':len(text[:m.start()].encode()),'end_byte':len(text[:m.start()].encode())+len(full.encode())})
    return result
for module,row in cs.items():
    oldrow=ps[module];path=row['path'];new=(A/path).read_text();old=(A/'history/old-author'/path).read_text();sources[module]=new;previous[module]=old
    check(module+'.current_full_source',pin(new)==triple(row));check(module+'.old_full_source',pin(old)==triple(oldrow));check(module+'.old_external_copy',(O/path).read_text()==old)
    check(module+'.previous_pin',row['previous_source']==triple(oldrow))
    for field in ['module','path','kind','phase','imports','print_commands']:check(module+'.metadata.'+field,row[field]==oldrow[field])
    check(module+'.imports',re.findall(r'^import (.+)$',new,re.M)==row['imports']);check(module+'.print_commands',[current['namespace']+'.'+n for n in re.findall(r'^#print axioms (.+)$',new,re.M)]==row['print_commands'])
    check(module+'.options',re.findall(r'^set_option .+$',new,re.M)==re.findall(r'^set_option .+$',old,re.M))
    check(module+'.namespace',re.findall(r'^namespace .+$',new,re.M)==re.findall(r'^namespace .+$',old,re.M))
    forward=old;backward=new
    if module in ops:
        operation=ops[module];check(module+'.inverse_old_pin',operation['old']==pin(old));check(module+'.inverse_new_pin',operation['new']==pin(new));check(module+'.one_edit',len(operation['edits'])==1)
        for e in operation['edits']:
            check(module+'.only_and_assoc',e['new']==e['old'][:-1]+', and_assoc]')
            check(module+'.exact_edit_occurrence',old.count(e['old'])==1 and new.count(e['new'])==1)
            forward=forward.replace(e['old'],e['new'],1);backward=backward.replace(e['new'],e['old'],1)
        check(module+'.whole_forward',forward==new);check(module+'.whole_inverse',backward==old);check(module+'.11_added_bytes',len(new.encode())-len(old.encode())==11)
    else:check(module+'.unchanged_whole_file',new==old)
    nd=declarations(new);od=declarations(old);check(module+'.complete_declaration_names',[(d['kind'],d['name']) for d in nd]==[(d['kind'],d['name']) for d in od])
    local_changes=[]
    for n,o in zip(nd,od):
        key=module+'.'+n['name'];all_current[key]=n;all_previous[key]=o
        check(key+'.complete_type',n['type']==o['type'])
        check(key+'.byte_interval',new.encode()[n['start_byte']:n['end_byte']].decode()==n['full'])
        different=n['full']!=o['full']
        if different:
            local_changes.append(n['name']);check(key+'.body_only_association',n['body'].replace(', and_assoc]',']')==o['body'])
            check(key+'.group_or_aggregate',n['name'].startswith('groupStep') or re.fullmatch(r'step(?:56|57|58|59|60)',n['name']) is not None)
        else:check(key+'.whole_declaration_exact',n['full']==o['full'])
        if n['kind']=='def':check(key+'.all_literal_definitions_exact',n['full']==o['full'])
        if n['name'].startswith('partStep'):check(key+'.finite_leaf_whole_exact',n['full']==o['full'])
        rec={'module':module,'name':n['name'],'kind':n['kind'],'old_source':pin(old),'current_source':pin(new),'type':n['type'],'type_pin':pin(n['type']),'original_full_pin':pin(o['full']),'current_full_pin':pin(n['full']),'original_body_pin':pin(o['body']),'current_body_pin':pin(n['body']),'type_unchanged':True,'changed':different,'current_full':n['full']}
        if different:rec['original_full']=o['full'];changed_records.append(rec)
        declaration_records.append(rec)
    check(module+'.single_changed_declaration',len(local_changes)==(1 if module in ops else 0))
    source_records.append({'module':module,'old':pin(old),'current':pin(new),'changed':module in ops,'changed_declarations':local_changes,'imports':row['imports'],'print_commands':row['print_commands'],'complete_declarations':len(nd),'whole_inverse_pass':True})
check('38_changed_files',sum(r['changed'] for r in source_records)==38);check('25_unchanged_files',sum(not r['changed'] for r in source_records)==25)
check('640_complete_types',len(declaration_records)==640);check('258_whole_leaf_proofs',sum(r['name'].startswith('partStep') for r in declaration_records)==258)
check('13_whole_tree_definitions',sum(re.fullmatch(r'tree(?:5[3-9]|6[0-5])',r['name']) is not None for r in declaration_records)==13)
check('319_unchanged_prints',sum(len(r['print_commands']) for r in source_records)==319)
check('33_group_and_5_step_changes',sum(r['name'].startswith('groupStep') for r in changed_records)==33 and sum(r['name'].startswith('step') for r in changed_records)==5)
assembly=[]
for key,d in all_current.items():
    name=d['name'];module=key.rsplit('.',1)[0]
    if not (name.startswith('groupStep') or re.fullmatch(r'step\d+',name)):continue
    if 'exact \u27e8' not in d['body']:continue
    tuple_line=next(x.strip() for x in d['body'].splitlines() if x.strip().startswith('exact \u27e8'))
    calls=[x.strip() for x in tuple_line[len('exact \u27e8'):-1].split(',')]
    phase=int(re.search(r'\d+',name).group());rnames=[]
    for call in calls:
        check(key+'.same_carry.'+call,call.endswith(' c'))
        called=call[:-2];check(key+'.called_exists.'+called,module+'.'+called in all_current or any(k.endswith('.'+called) for k in all_current))
        rnames.append(called.replace('Step','Rows',1))
    if name.startswith('groupStep'):
        rowname=name.replace('Step','Rows',1);expression=all_current[module+'.'+rowname]['body']
    else:
        partition=all_current[module+'.partition'+str(phase)]['type'];expression=partition.split('=',1)[1].strip()
    check(key+'.exact_source_order',expression.replace('\n',' ').split()==(' ++ '.join(rnames)).split())
    check(key+'.association_rule_present',len(calls)<=2 or ', and_assoc]' in d['body'])
    check(key+'.normalization_order','List.all_append, Bool.and_eq_true' in d['body'])
    check(key+'.complete_tuple_unchanged',tuple_line in all_previous[key]['body'])
    assembly.append({'module':module,'theorem':name,'source_expression':expression,'ordered_same_carry_calls':calls,'right_nested_tuple':tuple_line,'and_assoc_used':', and_assoc]' in d['body'],'conjunction_factors':len(calls)})
check('38_complete_changed_APIs',len(changedapi['declarations'])==38)
for r in changedapi['declarations']:
    for side,table in [('original',all_previous),('current',all_current)]:
        d=r[side];key=r['module']+'.'+d['name'];ours=table[key]
        for field in ['full','type','body']:
            check(key+'.authorAPI.'+side+'.'+field,d[field]==ours[field] and pin(d[field])==d[field+'_pin'])
check('40_public_API_types',len(public['declarations'])==len(oldpublic['declarations'])==40)
for n,o in zip(public['declarations'],oldpublic['declarations']):
    key=n['module']+'.'+n['name'];check(key+'.public_identity',n['module']==o['module'] and n['name']==o['name'] and n['type']==o['type'])
    check(key+'.public_current_whole',n['full']==all_current[key]['full'])
    for field in ['full','type','body']:check(key+'.public_pin.'+field,pin(n[field])==n[field+'_pin'])
packet=read('FILE_INDEX.json');oldpacket=read('history/old-author/FILE_INDEX.json');pm={r['path']:r for r in packet['files']};bindings=[]
for r in oldpacket['files']:
    path='history/old-author/'+r['path'];check('history_preserved.'+r['path'],path in pm and triple(pm[path])==triple(r));bindings.append({'path':path,**triple(r),'historical_exact_pin_projection':True})
check('117_original_paths',len(bindings)==117)
for key,path in [('original_index','history/old-author/FILE_INDEX.json'),('original_handoff','history/old-author/HANDOFF.json')]:check(key,pin((A/path).read_bytes())==triple(pm[path]))
physical=0;alias=0
for r in packet['files']:
    path=A/r['path']
    if not path.exists() and r['path'].startswith('history/old-author/'):path=O/r['path'].removeprefix('history/old-author/')
    if path.exists():check('packet_full_read.'+r['path'],pin(path.read_bytes())==triple(r));physical+=1
    else:check('packet_historical_pin.'+r['path'],r['path'] in {x['path'] for x in bindings});alias+=1
check('195_paths',len(packet['files'])==195)
called=json.loads((O/'CALLED_API.json').read_text());tree=[r for r in called['records'] if r.get('module')=='P196.W20ScalarT240.PrefixTreeMembership']
for r in tree:
    for field in ['full','type','body']:check('called_tree.'+r['qualified_name']+'.'+field,pin(r[field])==r[field+'_pin'])
    check('called_tree.full_source.'+r['qualified_name'],r['full'] in (W/'reference/PrefixTreeMembership.lean.txt').read_text())
check('treeStepClaim_full_definition',any(r['qualified_name'].endswith('.treeStepClaim') and 'srcs.all' in r['full'] for r in tree))
declpin=save('DECLARATION_COMPARISON.json',{'schema':'p196-independent-old63-association-declaration-comparison-v1','records':declaration_records,'count':640,'all_types_unchanged':True})
apipin=save('COMPLETE_REPAIRED_API.json',{'schema':'p196-independent-old63-association-repaired-api-v1','records':changed_records,'count':38,'assembly_semantics':assembly,'called_tree_API':tree,'proof_argument':'List.all_append splits each appended source list; Bool.and_eq_true converts its Boolean conjunction to propositions. The added and_assoc normalizes the complete left-associated conjunction to the right-associated conjunction required by the unchanged tuple of proofs. Every component still receives the same c : Fin 2. No finite predicate or source literal is changed.'})
comparison=save('COMPARISON.json',{'schema':'p196-independent-old63-association-overlay-comparison-v1','checks':checks,'count':len(checks),'all_pass':True,'source_comparisons':source_records,'declarations':declpin,'complete_repaired_API':apipin,'all195_path_bindings':packet['files'],'full_local_file_reads':physical,'immutable_historical_alias_projections':alias,'history_preserved':bindings,'query_calls':0,'native_calls':0,'finite_predicate_evaluations':0})
review=save('REVIEW.json',{'schema':'p196-independent-old63-association-overlay-review-v1','verdict':'PASS_SOURCE_ONLY_NARROW_PROOF_REPAIR','subject_handoff':pin((A/'HANDOFF.json').read_bytes()),'subject_index':pin((A/'FILE_INDEX.json').read_bytes()),'source_index':pin((A/'SOURCE_INDEX.json').read_bytes()),'whole_inverse':pin((A/'WHOLE_SOURCE_INVERSES.json').read_bytes()),'comparison':comparison,'declarations':declpin,'complete_repaired_API':apipin,'counts':{'sources':63,'changed_sources':38,'unchanged_sources':25,'complete_types':640,'unchanged_leaf_proofs':258,'unchanged_tree_definitions':13,'unchanged_prints':319,'checks':len(checks),'original_paths_preserved':117,'packet_paths':195,'local_full_reads':physical,'historical_pin_only_aliases':alias},'conclusion':'Exactly one and_assoc simp lemma is added in each of33 group proofs and Steps56 through60. All public statements, source literals, component proof order, same Fin2 carry, import lists and limits are preserved. The added associativity lemma matches the unchanged right-nested proof tuple.','qualification':'This is a source-inferred repair, motivated by a separate Native195 Step30 diagnostic. No Native65 original diagnostic or outcome is claimed. The active Native65 source and operational state are unchanged. Current overlay sources remain NOT_INVOKED.','reviewer_preparation_history':[{'operation':'one read-only schema inspection','observed_error':"KeyError: 'sources'",'correction':'Read the published files field; no source or external mutation occurred.'}],'no_query_replay':True,'no_native_invocation':True})
files=[{'path':str(p.relative_to(W)),**pin(p.read_bytes())} for p in sorted(W.rglob('*')) if p.is_file() and p.name not in ['INDEX.json','HANDOFF.json','PUBLICATION.json']]
index=save('INDEX.json',{'schema':'p196-independent-old63-association-overlay-review-index-v1','files':files})
handoff=save('HANDOFF.json',{'status':'CLOSED_SOURCE_ONLY_NARROW_REPAIR','review':review,'comparison':comparison,'index':index,'source_index':pin((A/'SOURCE_INDEX.json').read_bytes()),'native_status':'NOT_INVOKED_OVERLAY_AND_UNOBSERVED_ORIGINAL_NATIVE65','active_cohort_change':False,'query_calls':0,'finite_predicate_evaluations':0})
print(json.dumps({'review':review,'comparison':comparison,'index':index,'handoff':handoff,'checks':len(checks),'counts':{'sources':63,'changed':38,'declarations':640,'leaves':258,'trees':13,'prints':319,'full_local_files':physical,'historical_aliases':alias}},indent=2))
