#!/usr/bin/env python3
"""Pure independent current metadata review: no proof, network, codec, or subprocess invocation."""
import copy, hashlib, json, re, sys
from pathlib import Path

def enc(x): return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(x):
    b=x.encode() if isinstance(x,str) else x
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def imps(s): return re.findall(r'^import\s+(\S+)\s*$',s,re.M)
def u16(s,a,b): return s.encode('utf-16-le')[2*a:2*b].decode('utf-16-le')
def edges(e): return tuple(e) if isinstance(e,list) else (e['from'],e['to'])
def starts(raw):
    s=list(raw);dep=0;quote=False;i=0
    while i<len(s):
        two=raw[i:i+2]
        if dep:
            if two=='/-':dep+=1;s[i:i+2]=[' ',' '];i+=2;continue
            if two=='-/':dep-=1;s[i:i+2]=[' ',' '];i+=2;continue
            if s[i]!='\n':s[i]=' '
        elif quote:
            if raw[i]=='"' and (i==0 or raw[i-1]!='\\'):quote=False
            if s[i]!='\n':s[i]=' '
        elif two=='/-':dep=1;s[i:i+2]=[' ',' '];i+=2;continue
        elif two=='--':
            j=raw.find('\n',i);j=len(raw) if j<0 else j;s[i:j]=[' ']*(j-i);i=j;continue
        elif raw[i]=='"':quote=True;s[i]=' '
        i+=1
    assert dep==0 and not quote
    return [(m.group(3),m.group(2),'private' if m.group(1) else 'public',len(raw[:m.start()].encode('utf-16-le'))//2)
        for m in re.finditer(r'^(private )?(theorem|def|abbrev|inductive|structure|lemma) ([A-Za-z0-9_\x27.]+)',''.join(s),re.M)]

def review(raw,cfg):
    checks=[]
    def eq(k,a,b):
        r={'id':k,'passed':a==b}
        if a!=b:r['actual']=a;r['expected']=b
        checks.append(r)
    def ck(k,v):eq(k,bool(v),True)
    def ident(k,t,p):
        a=pin(t)
        for field in ['blob','sha256','bytes']:eq(k+':'+field,a[field],p[field])
    def J(k):return json.loads(raw[k])
    ins={k[3:]:v for k,v in raw.items() if k.startswith('in:')}
    outs={k[4:]:v for k,v in raw.items() if k.startswith('out:')}
    intake,index,helper,acfg,repro=[J('author:'+n) for n in ['intake','index','helpers','configuration','reproduction']]
    con,cl,hist,delta,nb,scope,aa=[J('out:'+n) for n in ['current_contract','completed_closure','complete_history','complete_metadata_delta','native_bindings','scope','audit']]
    src=ins['current_source'];parent=J('in:parent_contract');g=J('in:native_gate');pg=J('in:parent_native_gate')
    before=J('in:current_closure');base=J('in:baseline_closure');plan=J('in:current_plan');cp=J('in:parent_copy');peer=J('in:actual_parent_peer')
    pi,pt,pc=[J('parent:'+n) for n in ['index','intake','publication']]
    eq('input:complete_roles',sorted(raw),sorted(cfg['input_pins']))
    for k,p in cfg['input_pins'].items():ident('input:'+k,raw[k],p)
    eq('author:index_intake',index['intake'],pin(raw['author:intake']))
    eq('author:actual_assignment',intake['current_assigned_independent_reviewer'],cfg['reviewer'])
    eq('author:historical_request',intake['creation_time_requested_reviewer'],'/root')
    eq('author:helper_configuration',helper['configuration'],acfg)
    eq('author:helper_pin',intake['helpers'],pin(raw['author:helpers']))
    eq('author:closed_reproduction_pin',intake['reproduction'],pin(raw['author:reproduction']))
    eq('author:closed_reproduction_helper',repro['helper'],pin(raw['author:helpers']))
    eq('author:closed_reproduction_status',repro['status'],'PASS')
    eq('author:closed_reproduction_counts',repro['counts'],{'inputs':36,'whole_outputs':8,'complete_returned_objects':4,'directions':6,'checks':55,'failed':0})
    ck('author:closed_reproduction_all',all(c['passed'] for c in repro['checks']));eq('author:closed_failures',repro['failures'],[])
    for row in index['inputs']:
        k=row['role'];p=row['identity'];ident('author:input:'+k,ins[k],p)
        for label,q in [('helper',helper['inputs'][k]),('configuration',acfg['input_pins'][k]),('reproduction',repro['input_identities'][k])]:eq('author:input:'+k+':'+label,p,q)
    for row in index['outputs']:
        k=row['role'];p=row['identity'];ident('author:output:'+k,outs[k],p)
        for label,q in [('helper',helper['outputs'][k]),('intake',intake['outputs'][k]),('reproduction',repro['output_identities'][k])]:eq('author:output:'+k+':'+label,p,q)
    eq('author:audit_count',aa['counts']['DATA'],1451);eq('author:audit_rows',len(aa['checks']),1451)
    ck('author:audit_all',all(x['passed'] for x in aa['checks']));eq('author:audit_failures',aa['failures'],[])
    eq('source:exact_output',outs['current_source'],src);eq('source:complete_text',con['complete_source'],src)
    ident('source:current_identity',src,con['current_source']);eq('source:module',con['module'],cfg['module'])
    eq('source:single_import',imps(src),[acfg['parent_module']])
    decls=con['complete_declarations'];byname={d['name']:d for d in decls};eps=[e['qualified'] for e in con['public_endpoints']]
    eq('source:all_declarations',[x[0] for x in starts(src)],[d['name'] for d in decls]);eq('source:declaration_count',len(decls),21)
    eq('source:math_order',[m['name'] for m in cfg['mathematics']],[d['name'] for d in decls])
    eq('source:public_count',sum(d['kind']=='theorem' and d['visibility']=='public' for d in decls),14)
    eq('source:def_count',sum(d['kind']=='def' for d in decls),3)
    printed=re.findall(r'^#print axioms (\S+)\s*$',src,re.M)
    eq('source:prints',[n if '.' in n else cfg['namespace']+'.'+n for n in printed],eps)
    ck('source:prints_inside_actual_namespace',src.index('namespace '+cfg['namespace'])<src.index('#print axioms') and src.rfind('end '+cfg['namespace'])>src.rfind('#print axioms'))
    ck('source:strict_options',all(x in src for x in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 20000','set_option maxHeartbeats 4000000']))
    ck('source:no_bypass',not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s',src,re.M))
    def span(label,d,s,p):
        eq(label+':source',d['source'],p);b=u16(s,d['start'],d['end']);eq(label+':whole_span',b,d['body']);ident(label+':span_identity',b,d['span_pin'])
        pre=u16(s,0,d['start']);eq(label+':line_start',pre.count('\n')+1,d['line_start']);eq(label+':line_end',d['line_start']+b.count('\n')-1,d['line_end'])
        actual=next((x for x in starts(s) if x[3]==d['start']),None)
        eq(label+':declaration',actual,(d['name'],d['kind'],d['visibility'],d['start']))
        pos=b.find(':=');eq(label+':header',b if pos<0 else b[:pos],d['header']);eq(label+':proof',None if pos<0 else b[pos+2:].strip(),d['proof'])
        if p==con['current_source'] and d['kind']=='theorem':
            m=re.search(r':=\s+by\b',b);ck(label+':proof_delimiter',m is not None)
            if m:eq(label+':complete_theorem_header',b[:m.start()],d['header'])
    for d in decls:span('current:'+d['name'],d,src,con['current_source'])
    for e in con['public_endpoints']:
        d=byname[e['name']];eq('endpoint:'+e['name']+':header',e['header'],d['header']);eq('endpoint:'+e['name']+':span',e['span'],d['span_pin']);eq('endpoint:'+e['name']+':qualified',e['qualified'],cfg['namespace']+'.'+e['name'])
    docs=con['complete_defining_documents'];old={d['module']:d for d in parent['complete_defining_documents']};nodes={r['module']:r for r in cl['rows']}
    eq('documents:count',len(docs),15);eq('documents:span_count',sum(len(d['selected']) for d in docs),47);eq('documents:declared_spans',con['selected_interface_count'],47)
    for d in docs:
        m=d['module'];label='document:'+m;ident(label,d['complete_source'],d['source'])
        if m in nodes:eq(label+':closure_identity',d['source'],nodes[m]['source']);eq(label+':complete_imports',imps(d['complete_source']),nodes[m]['imports'])
        else:ck(label+':nonexecution_scope',d.get('attribution_only',False) or m.startswith('Init.'))
        if m in old:
            eq(label+':whole_old_source',d['complete_source'],old[m]['complete_source']);eq(label+':old_identity',d['source'],old[m]['source']);eq(label+':old_selected_spans',d['selected'][:len(old[m]['selected'])],old[m]['selected'])
        for x in d['selected']:span(label+':'+x['name'],x,d['complete_source'],d['source'])
    donor=con['exact_attributed_copy']
    for k in ['body','header','proof','span_pin']:eq('donor:exact_'+k,donor['current'][k],donor['donor'][k])
    eq('donor:current_decl',donor['current'],byname['growing_small_second_view']);eq('donor:source',donor['attribution_source'],pin(ins['donor_source']));eq('donor:new_import',donor['adds_native_import'],False)
    eq('delta:directions',delta['directions'],6);dd=delta['documents']
    eq('delta:documents_before',dd['before'],parent['complete_defining_documents']);eq('delta:documents_after',dd['after'],docs)
    ident('delta:documents_before_pin',enc(dd['before']),dd['before_identity']);ident('delta:documents_after_pin',enc(dd['after']),dd['after_identity'])
    rev=[]
    for od in dd['before']:
        d=copy.deepcopy(next(x for x in docs if x['module']==od['module']));d['selected']=d['selected'][:len(od['selected'])];rev.append(d)
    eq('delta:documents_whole_reverse',rev,dd['before'])
    dh=delta['history_definition'];hr=con['same_history_refinement']
    eq('delta:history_before',dh['before'],hr['original_definition']['body']);eq('delta:history_after',dh['after'],byname['PZeroAOneBZeroHistory']['body']);eq('delta:history_current_decl',hr['current_definition'],byname['PZeroAOneBZeroHistory'])
    f=dh['before'].rstrip().replace(dh['rename']['old'],dh['rename']['new'],1)+dh['append']+'\n';eq('delta:history_whole_forward',f,dh['after'])
    tail=dh['append']+'\n';ck('delta:history_suffix',dh['after'].endswith(tail));rev=dh['after'][:-len(tail)].replace(dh['rename']['new'],dh['rename']['old'],1)+dh['before_trailing'];eq('delta:history_whole_reverse',rev,dh['before'])
    dc=delta['native_closure'];eq('delta:closure_before',dc['before'],before);eq('delta:closure_after',dc['after'],cl)
    ident('delta:closure_before_pin',ins['current_closure'],dc['before_identity']);ident('delta:closure_after_pin',outs['completed_closure'],dc['after_identity'])
    new=copy.deepcopy(before);new['rows'][-1].update(object=g['object'],current_native_gate=pin(ins['native_gate']),current_native_status=g['status']);new.update(current_target_native_status=g['status'],canonical_admission='SEPARATE_NOT_CLAIMED');eq('delta:closure_whole_forward',new,cl)
    rev=copy.deepcopy(cl);rev.pop('current_target_native_status');rev.pop('canonical_admission');rev['rows'][-1]['object']=None;rev['rows'][-1].pop('current_native_gate');rev['rows'][-1].pop('current_native_status');eq('delta:closure_whole_reverse',rev,before)
    eq('closure:root',cl['root'],cfg['module']);eq('closure:counts',cl['counts'],{'modules':128,'parent_modules':127,'project_edges':196,'standard_edges':3})
    eq('closure:order',cl['topological_order'],[r['module'] for r in cl['rows']]);eq('closure:unique_nodes',len(nodes),128)
    eq('closure:whole126_old_rows',before['rows'][:126],base['rows'][:126]);pr=copy.deepcopy(base['rows'][-1]);pr.update(object=pg['object'],current_native_gate=pin(ins['parent_native_gate']),current_native_status=pg['status']);eq('closure:additive_parent',before['rows'][-2],pr)
    eq('closure:whole195_old_edges',before['project_edges'][:-1],base['project_edges']);eq('closure:whole_old_std',before['standard_edges'],base['standard_edges'])
    eq('closure:target_import',before['rows'][-1]['imports'],imps(src));pos={m:i for i,m in enumerate(cl['topological_order'])};proj=[];std=[]
    copied={r['module']:r for r in cp['rows']}
    def lookup(mp,m,suffix):return [v for k,v in mp.items() if k.endswith('/'+m.replace('.','/')+suffix)]
    for i,r in enumerate(cl['rows']):
        m=r['module'];label='closure:'+m
        eq(label+':native_source',lookup(g['sources'],m,'.lean'),[r['source']]);eq(label+':copied_source',copied[m]['source'],r['source'])
        if i<127:
            eq(label+':native_object',lookup(g['parent_objects'],m,'.olean'),[r['object']]);eq(label+':copied_object',copied[m]['object'],r['object'])
            if i<126:eq(label+':closed_parent_object',lookup(pg['parent_objects'],m,'.olean'),[r['object']])
            else:eq(label+':actual_parent_object',r['object'],pg['object'])
        else:eq(label+':new_target_object',r['object'],g['object'])
        for imp in r['imports']:
            if imp in nodes:proj.append((m,imp));ck(label+':topology:'+imp,pos[imp]<pos[m])
            else:std.append((m,imp))
    eq('closure:full_project_graph',sorted(proj),sorted(edges(e) for e in cl['project_edges']));eq('closure:full_standard_graph',sorted(std),sorted(edges(e) for e in cl['standard_edges']));eq('closure:unique_edges',len(set(proj)),196)
    eq('closure:missing_sources',cl['missing_import_sources'],[]);eq('closure:parent_mismatches',cl['original_parent_hash_mismatches'],[])
    for label,k,x in [('result','complete_native_result',g),('plan','complete_plan',plan),('preclosure','complete_pre_gate_closure',before),('completed_closure','complete_current_completed_closure',cl),('parent_copy','complete_parent_copy',cp)]:eq('native:whole_'+label,nb[k],x)
    eq('native:status',g['status'],'PASSED_STRICT_REPLAY_IMPORTED14');eq('native:module',g['module'],cfg['module']);eq('native:source',g['source'],pin(src))
    eq('native:parent_count',g['parent_object_count'],127);eq('native:parent_map_count',len(g['parent_objects']),127);eq('native:source_map_count',len(g['sources']),128);eq('native:endpoint_order',g['public_endpoints'],eps)
    eq('native:contract_object',con['native_object'],g['object']);eq('native:contract_gate',con['native_gate'],pin(ins['native_gate']))
    for k in ['compiler','checker','allowed_axioms']:eq('native:plan_'+k,g[k],plan[k])
    eq('native:compiler_digest',g['compiler']['sha256'],'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    eq('native:checker_digest',g['checker']['sha256'],'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
    eq('native:limits',g['limits'],{'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1})
    for k,v in {'new_strict_invocations':1,'target_replay_invocations':1,'target_imported_audit_invocations':1,'parent_proof_invocations':0,'new_candidate_endpoints':14}.items():eq('native:'+k,g[k],v)
    for k in ['all_parent_objects_unchanged','all_source_texts_unchanged','same_object_replay_and_audit','recovered_object_readonly_independent']:eq('native:'+k,g[k],True)
    for i,(receipt,log,name) in enumerate([('strict_receipt','strict_log','strict-build'),('replay_receipt','replay_log','official-replay'),('imported_receipt','imported_log','imported-audit')]):
        s=g['stages'][i];eq('stage:'+name+':whole',s,json.loads(ins[receipt]));eq('stage:'+name+':name',s['name'],name);eq('stage:'+name+':exit',s['exit_code'],0);eq('stage:'+name+':status',s['status'],'passed');eq('stage:'+name+':timeout',s['wall_timeout'],False);eq('stage:'+name+':limits',s['limits'],g['limits']);ident('stage:'+name+':log',ins[log],s['log_pin']);eq('stage:'+name+':one_thread',s['LEAN_NUM_THREADS'],'1')
        if i!=1:ck('stage:'+name+':strict_flags','-DwarningAsError=true' in s['command'] and '-j1' in s['command'])
    eq('native:stage_count',len(g['stages']),3);eq('native:official_replay_command',g['stages'][1]['command'],[g['checker']['path'],cfg['module']]);eq('native:empty_replay_log',ins['replay_log'],'')
    pattern=r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for role,key in [('strict_log','strict_axioms'),('imported_log','imported_axioms')]:
        rows=[(m.group(1),[v.strip() for v in (m.group(2) or '').split(',') if v.strip()]) for m in re.finditer(pattern,ins[role])]
        eq(role+':whole_consumed',re.sub(pattern,'',ins[role]).strip(),'');eq(role+':ordered_endpoints',[n for n,a in rows],eps);eq(role+':exact_map',dict(rows),g[key])
        for n,ax in rows:ck(role+':'+n+':allowed',set(ax)<=set(g['allowed_axioms']));eq(role+':'+n+':unique',len(ax),len(set(ax)))
    eq('native:same_axioms',g['strict_axioms'],g['imported_axioms'])
    eq('native:imported_source',ins['imported_source'],'import '+cfg['module']+'\n'+''.join('#print axioms '+n+'\n' for n in eps))
    for k,e in nb['whole_evidence'].items():
        eq('evidence:'+k+':keys',sorted(e),['complete_text','identity']);eq('evidence:'+k+':whole',e['complete_text'],ins[k]);eq('evidence:'+k+':pin',e['identity'],pin(ins[k]))
    eq('copy:parents',cp['parents'],127);eq('copy:sources',cp['sources'],128);eq('copy:object_bytes',cp['object_bytes'],sum(r['object']['bytes'] for r in cl['rows'][:-1]))
    for k in ['parent_proof_invocations','encoding_invocations','network_requests']:eq('copy:'+k,cp[k],0)
    driver=ins['current_driver'];ddriver=json.loads(ins['driver_delta']);ident('driver:current',driver,ddriver['current']);old=driver
    for i,e in reversed(list(enumerate(ddriver['edits']))):eq('driver:reverse_count:'+str(i),old.count(e['new']),e['occurrences']);old=old.replace(e['new'],e['old'])
    ident('driver:whole_original',old,ddriver['original']);new=old
    for i,e in enumerate(ddriver['edits']):eq('driver:forward_count:'+str(i),new.count(e['old']),e['occurrences']);new=new.replace(e['old'],e['new'])
    eq('driver:whole_forward',new,driver);eq('driver:edit_groups',len(ddriver['edits']),15);ck('driver:pinned_child_PATH','ENV["PATH"]=str(Path(PLAN["compiler"]["path"]).parent)' in driver)
    ti,ts,tr,tp=[json.loads(ins[k]) for k in ['transport_intent','transport_start','transport_result','transport_packet']]
    eq('transport:closed',tr['status'],'ENCODED_ONCE_NEW_CHECKED_OBJECT');eq('transport:counts',tr['counts'],{'objects':1,'zlib_calls':1,'base64_calls':1,'decodes':0,'parent_proofs':0});eq('transport:unchanged',tr['input_unchanged'],True);eq('transport:no_reencoding',tr['further_encoding_for_this_window_forbidden'],True)
    eq('transport:raw',tr['raw_object'],g['object']);eq('transport:packet_pin',tr['packet'],pin(ins['transport_packet']));eq('transport:packet_raw',tp['raw'],g['object']);eq('transport:packet_source',tp['source'],pin(src));eq('transport:packet_gate',tp['native_gate'],pin(ins['native_gate']));eq('transport:intent_pin',tr['intent'],pin(ins['transport_intent']));eq('transport:start_pin',tr['started'],pin(ins['transport_start']))
    for k,x in [('intent',ti),('started',ts),('result',tr)]:eq('transport:whole_'+k,nb['transport'][k],x)
    eq('transport:embedded_packet',nb['transport']['packet'],pin(ins['transport_packet']));ck('transport:opaque_ascii',ins['transport_packet'].isascii())
    fw=json.loads(ins['supplied_forward']);eq('forward:packet_count',len(fw['packets']),15)
    for p in fw['packets']:
        q,ports=p['source'],p['reverse'];lo=[0];v=[];steps=[]
        for x in q:lo.append((x+lo[-1])//10)
        if p['mode']=='G':v.append(1+q[0]%10)
        for i,x in enumerate(q):
            eq('forward:'+p['label']+':reverse:'+str(i),(x+ports[i+1])//10,ports[i])
            if p['mode']=='NG':v.append((x+lo[i])%10+(x+ports[i+1])%10)
            elif i+1<len(q):v.append((q[i+1]+lo[i+1])%10+(x+ports[i+1])%10)
            steps.append({'index':i,'source':x,'low_in':lo[i],'low_out':lo[i+1],'reverse_in':ports[i+1],'reverse_out':ports[i]})
        eq('forward:'+p['label']+':target',v,p['target']);eq('forward:'+p['label']+':recorded',v,p['actual_output']);eq('forward:'+p['label']+':steps',steps,p['steps']);ck('forward:'+p['label']+':bounds',all(0<=x<=18 for x in q) and all(b in (0,1) for b in ports))
    joins={'complete_source_preparation':'source_preparation','complete_source_input_index':'source_input_index','complete_parent_author_intake':'parent_intake','complete_parent_author_index':'parent_index','complete_parent_history':'parent_history','closed_parent_author_reproduction':'parent_closed_reproduction','actual_parent_peer':'actual_parent_peer','complete_parent_prefreeze_closure':'baseline_closure','complete_driver_delta':'driver_delta','publication_only_history':'publication_history'}
    for k,r in joins.items():eq('history:'+k,hist[k],json.loads(ins[r]))
    eq('history:whole_parent_source',hist['complete_parent_source'],ins['parent_source']);eq('history:one_current_source',len(hist['current_source_versions']),1);eq('history:current_whole_source',hist['current_source_versions'][0]['complete_source'],src);eq('history:current_failures',hist['current_native_failures'],[]);eq('history:arithmetic_correction',hist['pre_source_arithmetic_correction'],acfg['pre_source_arithmetic_correction'])
    for k in ['closed_parent_reproductions_repeated','parent_proof_invocations','old_raw_or_log_reopened']:eq('history:'+k,hist[k],0)
    eq('parent:actual_reviewer',peer['reviewer'],cfg['reviewer']);eq('parent:total',peer['counts']['total'],2004);eq('parent:source',peer['current_source'],pin(ins['parent_source']));eq('parent:object',peer['current_raw_object'],pg['object'])
    eq('parent:intake_review',pt['review'],pin(ins['actual_parent_peer']));eq('parent:intake_index',pt['index'],pin(raw['parent:index']));eq('parent:publication_pin',pt['publication_completion'],pin(raw['parent:publication']));eq('parent:index_review',pi['review'],pin(ins['actual_parent_peer']));ck('parent:all_publications_exact',all(v['status']=='PUBLISHED_EXACT_READBACK' for v in pc['objects'].values()))
    eq('parent:FirstBit_reused',pt['actual_current_FirstBit1908'],peer['actual_current_FirstBit1908'])
    eq('contract:actual_parent_review',con['actual_parent_source_peer']['review'],pin(ins['actual_parent_peer']));eq('contract:actual_parent_reviewer',con['actual_parent_source_peer']['actual_reviewer'],cfg['reviewer'])
    phys=J('physical_readback');eq('physical:four_files',len(phys['files']),4)
    for item in phys['files']:
        k='physical:'+item['role'];eq(k+':identity',item['actual'],item['expected']);eq(k+':mode',item['mode'],'0444');eq(k+':links',item['links'],1);eq(k+':symlink',item['symlink'],False)
    eq('scope:not_global_exclusion',scope['global196_resolved'],False);eq('scope:residual_remains',scope['residual_branch_excluded'],False);eq('scope:math_count',len(cfg['mathematics']),21);eq('scope:scope_count',len(cfg['scope']),14)
    failures=[c for c in checks if not c['passed']]
    counts={'DATA':len(checks),'mathematical_dispositions':21,'public_endpoint_dispositions':14,'scope':14,'total':len(checks)+35,'failed':len(failures)}
    audit={'schema':'Orbit.CorrelatedAncestryPeer.Audit.v1','reviewer':cfg['reviewer'],'status':'PASS' if not failures else 'FAIL','counts':counts,'checks':checks,'failures':failures}
    pb={'index':pin(raw['parent:index']),'intake':pin(raw['parent:intake']),'completion':pin(raw['parent:publication'])}
    bindings={'schema':'Orbit.CorrelatedAncestryPeer.CompleteBindings.v1','reviewer':cfg['reviewer'],'status':audit['status'],'complete_current_contract':con,'complete_completed_closure':cl,'complete_native_bindings':nb,'complete_current_history_definitions':con['same_history_refinement'],'complete_original_parent_peer':peer,'actual_parent_publication':pb,'complete_author_reproduction_receipt':repro,'complete_bounded_physical_readback':phys,'mathematical_dispositions':cfg['mathematics'],'scope':cfg['scope'],'candidate_findings':[],'candidate_changes':[]}
    history={'schema':'Orbit.CorrelatedAncestryPeer.CompletePreservedHistory.v1','complete_author_history':hist,'complete_reviewer_preparation':J('reviewer_preparation'),'complete_parent_publication_completion':pc,'complete_six_direction_delta':pin(outs['complete_metadata_delta']),'all_six_directions_independently_checked':not failures,'original_requested_reviewer_labels_preserved':True,'proofs_repeated':0,'codecs_invoked':0,'closed_author_reproductions_repeated':0}
    result={'schema':'Orbit.CorrelatedAncestryPeer.Review.v1','reviewer':cfg['reviewer'],'source_author':cfg['author'],'status':'COMPLETE_INDEPENDENT_PASS'+str(counts['total']) if not failures else 'INDEPENDENT_REVIEW_FAILED','counts':counts,'module':cfg['module'],'current_source':pin(src),'current_raw_object':g['object'],'complete_current_contract':pin(outs['current_contract']),'complete_current_completed_closure':pin(outs['completed_closure']),'complete_native_bindings':pin(outs['native_bindings']),'current_native_gate':pin(ins['native_gate']),'existing_once_only_object_transport':pin(ins['transport_packet']),'complete_author_intake':pin(raw['author:intake']),'complete_author_index':pin(raw['author:index']),'closed_author_reproduction':pin(raw['author:reproduction']),'actual_parent_Correlation2004':pin(ins['actual_parent_peer']),'actual_parent_publication':pb,'complete_independent_audit':pin(enc(audit)),'complete_current_bindings':pin(enc(bindings)),'complete_preserved_history':pin(enc(history)),'bounded_physical_readback':pin(raw['physical_readback']),'mathematical_dispositions':cfg['mathematics'],'scope':cfg['scope'],'candidate_findings':[],'candidate_changes':[],'new_proof_invocations':0,'object_decodes':0,'object_encodings':0,'accepted_parent_rebuilds':0,'closed_author_reproductions_repeated':0,'canonical_adoption_separate':True,'result':'The SAME b0 history has a strictly earlier narrower actual row [11,9,2,8+e+9v], with all actual ports and old alternatives retained. This is not a residual exclusion or a global decimal196 proof.'}
    outputs={'audit':enc(audit),'bindings':enc(bindings),'history':enc(history),'review':enc(result)}
    return {'outputs':outputs,'objects':{'complete_current_contract':con,'complete_completed_closure':cl,'complete_native_bindings':nb,'complete_history_definitions':con['same_history_refinement']}}

if __name__=='__main__':
    if len(sys.argv)!=4:raise SystemExit('usage: review.py INPUTS.json CONFIGURATION.json OUTPUT_DIRECTORY')
    raw=json.loads(Path(sys.argv[1]).read_text())['inputs'];cfg=json.loads(Path(sys.argv[2]).read_text());result=review(raw,cfg)
    out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True)
    for role,text in result['outputs'].items():(out/(role+'.json')).write_text(text)
    print(enc({'counts':json.loads(result['outputs']['audit'])['counts'],'output_pins':{k:pin(v) for k,v in result['outputs'].items()},'returned_objects':list(result['objects'])}))
