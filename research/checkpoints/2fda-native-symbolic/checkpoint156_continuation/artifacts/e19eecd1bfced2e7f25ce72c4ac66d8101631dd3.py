#!/usr/bin/env python3
"""Independent current source/API/native metadata review; no native, network, or codec invocation."""
import ast,copy,hashlib,json,re,sys
from pathlib import Path

def enc(x):return json.dumps(x,ensure_ascii=False,indent=2)+'\n'
def pin(x):
    b=x.encode() if isinstance(x,str) else x
    return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def imps(s):return re.findall(r'^import\s+(\S+)\s*$',s,re.M)
def u16(s,a,b):return s.encode('utf-16-le')[2*a:2*b].decode('utf-16-le')
def edges(e):return tuple(e) if isinstance(e,list) else (e['from'],e['to'])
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
def declaration_spans(raw):
    lines=raw.splitlines(keepends=True);offsets=[0]
    for x in lines:offsets.append(offsets[-1]+len(x.encode('utf-16-le'))//2)
    ds=starts(raw);out={}
    for i,(name,kind,vis,a) in enumerate(ds):
        limit=ds[i+1][3] if i+1<len(ds) else offsets[-1]
        for j,line in enumerate(lines):
            if a<offsets[j]<limit and re.match(r'^(?:/--|/-!|end(?:\s|$)|namespace |#print)',line):limit=offsets[j];break
        body=u16(raw,a,limit).rstrip()+'\n'
        end=a+len(body.encode('utf-16-le'))//2
        assert u16(raw,a,end)==body
        split=body.find(':=')
        out[name]={'name':name,'kind':kind,'visibility':vis,'start':a,'end':end,'body':body,'header':body if split<0 else body[:split],'proof':None if split<0 else body[split+2:].strip()}
    return out

def review(raw,cfg):
    checks=[]
    def eq(k,a,b):
        r={'id':k,'passed':a==b}
        if a!=b:r.update(actual=a,expected=b)
        checks.append(r)
    def ck(k,v):eq(k,bool(v),True)
    def ident(k,t,p):
        q=pin(t)
        for f in ['blob','sha256','bytes']:eq(k+':'+f,q[f],p[f])
    def J(k):return json.loads(raw[k])
    ins={k[3:]:v for k,v in raw.items() if k.startswith('in:')};outs={k[4:]:v for k,v in raw.items() if k.startswith('out:')}
    intake,index,helper,acfg,repro=[J('author:'+x) for x in ['intake','index','helpers','configuration','reproduction']]
    con,cl,hist,delta,nb,scope,aa=[J('out:'+x) for x in ['current_contract','completed_closure','complete_history','complete_metadata_delta','native_bindings','scope','audit']]
    src,oldsrc=ins['current_source'],ins['original_source'];sp=pin(src);parent=J('in:parent_contract');g=J('in:native_gate');pg=J('in:parent_native_gate')
    before,base,original=[J('in:'+x) for x in ['current_closure','baseline_closure','original_closure']]
    plan,oplan,cp,sc,failed,repair=[J('in:'+x) for x in ['current_plan','original_plan','parent_copy','source_copy','original_failed_gate','source_repair']]
    peer,pi,pt,pc=[J(x) for x in ['in:actual_parent_peer','in:actual_parent_peer_index','in:actual_parent_peer_intake','parent:publication']]
    eq('inputs:complete_roles',sorted(raw),sorted(cfg['input_pins']))
    for k,p in cfg['input_pins'].items():ident('input:'+k,raw[k],p)
    eq('inputs:author_role_count',len(ins),50);eq('outputs:author_role_count',len(outs),8)
    eq('author:index_intake',index['intake'],pin(raw['author:intake']));eq('author:author',intake['author'],cfg['author']);eq('author:reviewer',intake['requested_independent_reviewer'],cfg['reviewer'])
    eq('author:helper_configuration',helper['configuration'],acfg);eq('author:helper_pin',intake['helpers'],pin(raw['author:helpers']));eq('author:configuration_pin',intake['configuration'],pin(raw['author:configuration']))
    eq('author:closed_reproduction_pin',intake['reproduction'],pin(raw['author:reproduction']));eq('author:closed_reproduction_helper',repro['helper'],pin(raw['author:helpers']));eq('author:reproduction_status',repro['status'],'PASS')
    eq('author:closed_reproduction_counts',repro['counts'],{'inputs':50,'whole_outputs':8,'complete_returned_objects':4,'directions':12,'checks':75,'failed':0})
    ck('author:reproduction_checks',all(x['passed'] for x in repro['checks']));eq('author:reproduction_failures',repro['failures'],[])
    for k,p in helper['inputs'].items():
        ident('author:input:'+k,ins[k],p)
        for label,q in [('configuration',acfg['input_pins'][k]),('reproduction',repro['input_identities'][k])]:eq('author:input:'+k+':'+label,p,q)
        descriptor=index['artifacts']['input:'+k]
        eq('author:input:'+k+':index_identity',p,{f:descriptor[f] for f in ['blob','sha256','bytes']})
        t=intake['complete_inputs'][k];eq('author:input:'+k+':intake_identity',p,{f:t[f] for f in ['blob','sha256','bytes']})
        eq('author:input:'+k+':complete_transport_descriptor',descriptor,t)
        if p['bytes']==0:
            eq('author:input:'+k+':transport',descriptor['transport'],'INLINE_EMPTY_UTF8')
            eq('author:input:'+k+':literal',descriptor['literal'],'')
            eq('author:input:'+k+':descriptor_keys',sorted(descriptor),sorted(['blob','sha256','bytes','transport','literal']))
        else:
            eq('author:input:'+k+':transport',descriptor['transport'],'IMMUTABLE_GIT_UTF8')
            eq('author:input:'+k+':repository',descriptor['repository'],'taco-jpg/p196-algorithm')
            eq('author:input:'+k+':readback',descriptor['exact_readback'],'COMPLETE')
            eq('author:input:'+k+':descriptor_keys',sorted(descriptor),sorted(['blob','sha256','bytes','transport','repository','exact_readback']))
    for k,p in helper['outputs'].items():
        ident('author:output:'+k,outs[k],p);eq('author:output:'+k+':index',p,index['artifacts'][k]);eq('author:output:'+k+':reproduction',p,repro['output_identities'][k])
    output_fields={'current_source':'current_source','current_contract':'current_contract','completed_closure':'complete_current_closure','complete_history':'complete_history','complete_metadata_delta':'complete_metadata_delta','native_bindings':'complete_native_bindings','scope':'scope','audit':'audit'}
    for k,f in output_fields.items():eq('author:output:'+k+':intake',intake[f],pin(outs[k]))
    eq('author:audit_DATA',aa['counts']['DATA'],2216);eq('author:audit_row_count',len(aa['checks']),2216);ck('author:audit_pass',all(x['passed'] for x in aa['checks']));eq('author:audit_failures',aa['failures'],[])
    eq('author:full_return_contract',intake['full_object_return_contract']['returned_objects'],['complete_current_contract','complete_completed_closure','complete_native_bindings','complete_history'])
    eq('author:empty_role',index['empty_literal_roles'],['input:replay_log']);eq('author:empty_literal',ins['replay_log'],'')
    eq('source:output',outs['current_source'],src);eq('source:whole_contract',con['complete_source'],src);eq('source:module',con['module'],cfg['module']);eq('source:identity',con['current_source'],sp);eq('source:single_import',imps(src),[acfg['parent_module']])
    ds=con['complete_declarations'];byname={d['name']:d for d in ds};own=declaration_spans(src);old=declaration_spans(oldsrc);eps=[cfg['namespace']+'.'+e['name'] for e in con['public_endpoints']]
    eq('source:declaration_order',list(own),[d['name'] for d in ds]);eq('source:count',len(ds),16);eq('source:theorems',sum(d['kind']=='theorem' for d in ds),11);eq('source:definitions',sum(d['kind']=='def' for d in ds),5);ck('source:no_private_copy',all(d['visibility']=='public' for d in ds))
    eq('source:math_order',[m['name'] for m in cfg['mathematics']],[d['name'] for d in ds]);eq('source:prints',[n if '.' in n else cfg['namespace']+'.'+n for n in re.findall(r'^#print axioms (\S+)\s*$',src,re.M)],eps)
    ck('source:namespace',src.index('namespace '+cfg['namespace'])<src.index('#print axioms') and src.rfind('end '+cfg['namespace'])>src.rfind('#print axioms'))
    ck('source:strict_options',all(s in src for s in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 20000','set_option maxHeartbeats 4000000']));ck('source:no_bypass',not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|unsafe)\s',src,re.M))
    def span(label,d,s,p):
        eq(label+':source',d['source'],p);body=u16(s,d['start'],d['end']);eq(label+':whole',body,d['body']);ident(label+':identity',body,d['span_pin'])
        eq(label+':line_start',u16(s,0,d['start']).count('\n')+1,d['line_start']);eq(label+':line_end',d['line_start']+body.count('\n')-1,d['line_end'])
        actual=next((x for x in starts(s) if x[3]==d['start']),None);eq(label+':declaration',actual,(d['name'],d['kind'],d['visibility'],d['start']))
        split=body.find(':=');eq(label+':header',body if split<0 else body[:split],d['header']);eq(label+':proof',None if split<0 else body[split+2:].strip(),d['proof'])
        if p==sp and d['kind']=='theorem':
            m=re.search(r':=\s+by\b',body);ck(label+':proof_delimiter',m is not None)
            if m:eq(label+':complete_theorem_header',body[:m.start()],d['header'])
    for d in ds:
        span('current:'+d['name'],d,src,sp)
        for k in ['kind','visibility','start','end','body','header','proof']:eq('independent_span:'+d['name']+':'+k,d[k],own[d['name']][k])
    for e in con['public_endpoints']:eq('endpoint:complete:'+e['name'],e,byname[e['name']])
    eq('repair:whole_old',repair['old_complete_text'],oldsrc);eq('repair:whole_current',repair['current_complete_text'],src);eq('repair:old_pin',repair['old_source'],pin(oldsrc));eq('repair:current_pin',repair['current_source'],sp);eq('repair:count',len(repair['edits']),4)
    s=oldsrc
    for i,e in enumerate(repair['edits']):eq('repair:forward_count:'+str(i),s.count(e['old']),e['occurrences']);s=s.replace(e['old'],e['new'])
    eq('repair:whole_forward',s,src);s=src
    for i,e in reversed(list(enumerate(repair['edits']))):eq('repair:reverse_count:'+str(i),s.count(e['new']),e['occurrences']);s=s.replace(e['new'],e['old'])
    eq('repair:whole_reverse',s,oldsrc);eq('repair:byte_delta',len(src.encode())-len(oldsrc.encode()),66);eq('repair:no_proposition_change',repair['statement_changes'],[])
    eq('repair:decl_order',list(old),list(own));eq('repair:alpha_record',repair['public_binder_alpha_changes'],[{'declaration':'nine_lower_zero_upper_one_cases','old':'ha','new':'_ha'}])
    for name,d in own.items():
        oh=old[name]['header'];oh=oh.replace('(ha : a < 19)','(_ha : a < 19)') if name=='nine_lower_zero_upper_one_cases' else oh
        eq('repair:header:'+name,d['header'],oh)
        if name!='actual_eleven_nine_two_history':eq('repair:other_body:'+name,d['proof'],old[name]['proof'])
    expected_proof=old['actual_eleven_nine_two_history']['proof'].replace('by\n  obtain','by\n  have hkeep := hports\n  obtain',1).replace('exact ⟨hports,f,K,wordPrefix','exact ⟨hkeep,f,K,wordPrefix',1)
    eq('repair:only_history_proof',own['actual_eleven_nine_two_history']['proof'],expected_proof)
    eq('repair:prints',re.findall(r'^#print axioms.*$',src,re.M),re.findall(r'^#print axioms.*$',oldsrc,re.M))
    eq('failure:status',failed['status'],'FAILED_ELEVEN_NINE_TWO_STRICT');eq('failure:source',failed['source'],pin(oldsrc));eq('failure:gate_pin',repair['failed_gate'],pin(ins['original_failed_gate']));eq('failure:log_pin',repair['failed_log'],pin(ins['original_failed_log']))
    eq('failure:one_stage',len(failed['stages']),1);eq('failure:stage_log',failed['stages'][0]['log_pin'],pin(ins['original_failed_log']));eq('failure:no_replay',failed['target_replay_invocations'],0);eq('failure:no_audit',failed['target_imported_audit_invocations'],0)
    ck('failure:nonzero',failed['stages'][0]['exit_code']!=0);ck('failure:unused',"unused variable `ha`" in ins['original_failed_log']);ck('failure:ambiguity','ambiguous, possible interpretations' in ins['original_failed_log']);ck('failure:consumed',"unknown identifier 'hports'" in ins['original_failed_log']);ck('failure:rejected_sorry_retained','sorryAx' in ins['original_failed_log'])
    docs=con['complete_defining_documents'];nodes={r['module']:r for r in cl['rows']};old_docs=parent['complete_defining_documents']
    eq('docs:count',len(docs),18);eq('docs:selected',sum(len(d['selected']) for d in docs),52);eq('docs:whole15_inherited',docs[:15],old_docs);eq('docs:old_count',len(old_docs),15)
    for d in docs:
        m=d['module'];label='document:'+m;ident(label,d['complete_source'],d['source'])
        if m in nodes:eq(label+':closure',d['source'],nodes[m]['source']);eq(label+':imports',imps(d['complete_source']),nodes[m]['imports'])
        else:ck(label+':explicit_nonexecution',d.get('attribution_only',False) or m.startswith('Init.'))
        for x in d['selected']:span(label+':'+x['name'],x,d['complete_source'],d['source'])
    for i,spec in enumerate(acfg['new_documents']):
        d=docs[15+i];eq('new_doc:'+str(i)+':source',d['complete_source'],ins[spec['role']]);eq('new_doc:'+str(i)+':module',d['module'],spec['module']);eq('new_doc:'+str(i)+':names',[x['name'] for x in d['selected']],spec['names'])
    eq('docs:no_private_copies',con['exact_new_private_copies'],[])
    eq('delta:directions',delta['directions'],12);dd=delta['documents'];eq('delta:docs_before',dd['before'],old_docs);eq('delta:docs_after',dd['after'],docs);ident('delta:docs_before_pin',enc(old_docs),dd['before_identity']);ident('delta:docs_after_pin',enc(docs),dd['after_identity']);eq('delta:docs_whole_reverse',docs[:len(old_docs)],old_docs)
    dh=delta['history_definition'];hr=con['same_history_refinement'];eq('history_def:old',dh['before'],hr['original_definition']['body']);eq('history_def:current',dh['after'],byname['CorrelatedBZeroNextAncestry']['body']);eq('history_def:full_current',hr['current_definition'],byname['CorrelatedBZeroNextAncestry']);eq('history_def:edits',dh['edits'],hr['literal_edits'])
    s=dh['before']
    for i,e in enumerate(dh['edits']):eq('history_def:forward_count:'+str(i),s.count(e['old']),1);s=s.replace(e['old'],e['new'])
    eq('history_def:whole_forward',s,dh['after']);s=dh['after']
    for i,e in reversed(list(enumerate(dh['edits']))):eq('history_def:reverse_count:'+str(i),s.count(e['new']),1);s=s.replace(e['new'],e['old'])
    eq('history_def:whole_reverse',s,dh['before']);eq('history_def:full_projection',hr['complete_old_projection'],byname['correlated_bzero_next_preserve_history']);eq('delta:whole_source_repair',delta['source_repair'],repair)
    ck('history_def:all_old_ports',byname['ElevenNineTwoEarlierHistory']['proof'].startswith('ElevenNineTwoPorts (columnSum d L) L e v n ∧'))
    dc=delta['native_closure'];eq('closure:before_whole',dc['before'],before);eq('closure:after_whole',dc['after'],cl);ident('closure:before_pin',ins['current_closure'],dc['before_identity']);ident('closure:after_pin',outs['completed_closure'],dc['after_identity'])
    new=copy.deepcopy(before);new['rows'][-1].update(object=g['object'],current_native_gate=pin(ins['native_gate']),current_native_status=g['status']);new.update(current_target_native_status=g['status'],canonical_admission='SEPARATE_NOT_CLAIMED');eq('closure:whole_forward',new,cl)
    rev=copy.deepcopy(cl);rev.pop('current_target_native_status');rev.pop('canonical_admission');rev['rows'][-1]['object']=None;rev['rows'][-1].pop('current_native_gate');rev['rows'][-1].pop('current_native_status');eq('closure:whole_reverse',rev,before)
    o=copy.deepcopy(before);o.pop('current_source_history');o['rows'][-1]['source']=pin(oldsrc);eq('closure:original_preparation_exact',o,original);eq('closure:source_history',before['current_source_history'],{'original_source':pin(oldsrc),'delta':pin(ins['source_repair']),'original_failed_gate':pin(ins['original_failed_gate'])})
    eq('closure:root',cl['root'],cfg['module']);eq('closure:counts',cl['counts'],{'modules':129,'parent_modules':128,'project_edges':197,'standard_edges':3});eq('closure:unique_nodes',len(nodes),129);eq('closure:order',cl['topological_order'],[r['module'] for r in cl['rows']])
    eq('closure:whole128_parent_rows',before['rows'][:-1],base['rows']);eq('closure:whole196_old_edges',before['project_edges'][:-1],base['project_edges']);eq('closure:old_std',before['standard_edges'],base['standard_edges']);eq('closure:single_new_edge',edges(before['project_edges'][-1]),(cfg['module'],acfg['parent_module']))
    positions={m:i for i,m in enumerate(cl['topological_order'])};proj=[];std=[]
    def lookup(mp,m,suffix):return [v for k,v in mp.items() if k.endswith('/'+m.replace('.','/')+suffix)]
    def copies(rows,m,suffix):return [r for r in rows if r['to'].endswith('/'+m.replace('.','/')+suffix)]
    for i,r in enumerate(cl['rows']):
        m=r['module'];label='closure:'+m;eq(label+':source_map',lookup(g['sources'],m,'.lean'),[r['source']]);cs=copies(sc['sources'],m,'.lean');eq(label+':current_copy_count',len(cs),1);eq(label+':current_copy_identity',cs[0]['identity'] if cs else None,r['source'])
        oc=copies(cp['source_copies'],m,'.lean');eq(label+':original_copy_count',len(oc),1);eq(label+':original_source_identity',oc[0]['identity'] if oc else None,pin(oldsrc) if i==128 else r['source'])
        if i<128:
            eq(label+':native_object',lookup(g['parent_objects'],m,'.olean'),[r['object']]);eq(label+':failed_parent_object',lookup(failed['parent_objects'],m,'.olean'),[r['object']]);rows=copies(cp['object_copies'],m,'.olean');eq(label+':object_copy_count',len(rows),1);eq(label+':object_copy_identity',rows[0]['identity'] if rows else None,r['object']);ck(label+':readonly_independent',bool(rows) and rows[0]['readonly'] and rows[0]['independent_regular_copy'])
            if i<127:eq(label+':parent_gate_object',lookup(pg['parent_objects'],m,'.olean'),[r['object']])
            else:eq(label+':parent_target_object',r['object'],pg['object'])
        else:eq(label+':target_object',r['object'],g['object']);eq(label+':direct_imports',r['imports'],imps(src))
        for imp in r['imports']:
            if imp in nodes:proj.append((m,imp));ck(label+':topology:'+imp,positions[imp]<positions[m])
            else:std.append((m,imp))
    eq('closure:whole_project_graph',sorted(proj),sorted(edges(e) for e in cl['project_edges']));eq('closure:whole_standard_graph',sorted(std),sorted(edges(e) for e in cl['standard_edges']));eq('closure:unique_edges',len(set(proj)),197);eq('closure:missing',cl['missing_import_sources'],[])
    for k,v in [('source_count',129),('parent_object_count',128),('mismatches',[]),('codecs',0),('parent_proofs',0)]:eq('copy:original:'+k,cp[k],v)
    for k,v in [('count',129),('existing_exact_objects_reused',128),('parent_proof_invocations',0)]:eq('copy:current:'+k,sc[k],v)
    eq('native:status',g['status'],'PASSED_STRICT_REPLAY_IMPORTED11');eq('native:source',g['source'],sp);eq('native:plan',g['plan'],pin(ins['current_plan']));eq('native:driver',g['driver'],pin(ins['current_driver']));eq('native:module',g['module'],cfg['module']);eq('native:parent_count',g['parent_object_count'],128);eq('native:parents_count',len(g['parent_objects']),128);eq('native:sources_count',len(g['sources']),129)
    eq('native:contract_object',con['native_object'],g['object']);eq('native:contract_gate',con['native_gate'],pin(ins['native_gate']));eq('native:completed_closure',con['completed_closure'],pin(outs['completed_closure']));eq('native:endpoints',g['public_endpoints'],eps)
    for key in ['compiler','checker','allowed_axioms']:eq('native:plan:'+key,g[key],plan[key]);eq('native:parent:'+key,g[key],pg[key]);eq('native:original:'+key,g[key],failed[key])
    eq('native:limits',g['limits'],{'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1});eq('native:limits_plan',g['limits'],plan['strict_limits']);eq('native:limits_parent',g['limits'],pg['limits'])
    eq('native:compiler_digest',g['compiler']['sha256'],'92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023');eq('native:checker_digest',g['checker']['sha256'],'4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
    for k,v in {'new_strict_invocations':1,'target_replay_invocations':1,'target_imported_audit_invocations':1,'parent_proof_invocations':0,'new_candidate_endpoints':11}.items():eq('native:'+k,g[k],v)
    for k in ['all_parent_objects_unchanged','all_source_texts_unchanged','same_object_replay_and_audit','recovered_object_readonly_independent']:eq('native:'+k,g[k],True)
    eq('plan:parent_count',plan['required_parent_count'],128);eq('plan:closure',plan['expected_parent_closure'],pin(ins['current_closure']));eq('plan:parent_gate',plan['parent_native_gate'],pin(ins['parent_native_gate']));eq('plan:source',plan['source'],sp)
    for label,k,x in [('result','complete_native_result',g),('plan','complete_plan',plan),('prepared_closure','complete_pre_gate_closure',before),('completed_closure','complete_current_completed_closure',cl),('parent_copy','complete_parent_copy',cp),('current_source_copy','complete_current_source_copy',sc)]:eq('bindings:whole_'+label,nb[k],x)
    for i,(receipt,log,name) in enumerate([('strict_receipt','strict_log','strict-build'),('replay_receipt','replay_log','official-replay'),('imported_receipt','imported_log','imported-audit')]):
        s=g['stages'][i];eq('stage:'+name+':whole_receipt',s,json.loads(ins[receipt]));eq('stage:'+name+':name',s['name'],name);eq('stage:'+name+':status',s['status'],'passed');eq('stage:'+name+':exit',s['exit_code'],0);eq('stage:'+name+':timeout',s['wall_timeout'],False);eq('stage:'+name+':limits',s['limits'],g['limits']);eq('stage:'+name+':one_thread',s['LEAN_NUM_THREADS'],'1');ident('stage:'+name+':log',ins[log],s['log_pin'])
        if i!=1:ck('stage:'+name+':strict_flags','-DwarningAsError=true' in s['command'] and '-j1' in s['command'])
        if i>0:eq('stage:'+name+':same_lean_path',s['LEAN_PATH'],g['stages'][0]['LEAN_PATH']);eq('stage:'+name+':same_source_path',s['cwd'],g['stages'][0]['cwd'])
    eq('stage:count',len(g['stages']),3);eq('stage:replay_command',g['stages'][1]['command'],[g['checker']['path'],cfg['module']]);eq('stage:strict_source_argument',g['sources'][g['stages'][0]['command'][-1]],sp)
    pattern=r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for role,key in [('strict_log','strict_axioms'),('imported_log','imported_axioms')]:
        rows=[(m.group(1),[v.strip() for v in (m.group(2) or '').split(',') if v.strip()]) for m in re.finditer(pattern,ins[role])]
        eq(role+':whole_consumed',re.sub(pattern,'',ins[role]).strip(),'');eq(role+':ordered_names',[n for n,a in rows],eps);eq(role+':exact_map',dict(rows),g[key])
        for n,ax in rows:ck(role+':'+n+':allowlist',set(ax)<=set(g['allowed_axioms']));eq(role+':'+n+':unique',len(ax),len(set(ax)))
    eq('native:equal_axioms',g['strict_axioms'],g['imported_axioms']);eq('native:exact_logs',ins['strict_log'],ins['imported_log']);eq('native:imported_source',ins['imported_source'],'import '+cfg['module']+'\n'+''.join('#print axioms '+n+'\n' for n in eps))
    for k,e in nb['whole_evidence'].items():eq('evidence:'+k+':full_text',e['complete_text'],ins[k]);eq('evidence:'+k+':pin',e['identity'],pin(ins[k]))
    d1,d2=delta['first_driver'],delta['second_driver'];eq('driver:whole_first_delta',d1,J('in:driver_delta'));eq('driver:whole_second_delta',d2,J('in:driver_delta002'));ident('driver:first_old',d1['old_complete_text'],d1['old']);eq('driver:first_old_parent_authority',d1['old'],pg['driver']);ident('driver:first_new',d1['new_complete_text'],d1['new'])
    s=d1['old_complete_text']
    for i,e in enumerate(d1['groups']):eq('driver:first_forward_count:'+str(i),s.count(e['old']),e['occurrences']);s=s.replace(e['old'],e['new'])
    eq('driver:first_whole_forward',s,ins['original_driver']);s=ins['original_driver']
    for i,e in reversed(list(enumerate(d1['groups']))):eq('driver:first_reverse_count:'+str(i),s.count(e['new']),e['occurrences']);s=s.replace(e['new'],e['old'])
    eq('driver:first_whole_reverse',s,d1['old_complete_text']);eq('driver:first_groups',len(d1['groups']),10);eq('driver:first_new_text',d1['new_complete_text'],ins['original_driver'])
    eq('driver:second_old_text',d2['old_complete_text'],ins['original_driver']);eq('driver:second_new_text',d2['current_complete_text'],ins['current_driver']);ident('driver:second_old',ins['original_driver'],d2['old']);ident('driver:second_new',ins['current_driver'],d2['current'])
    e=d2['edit'];eq('driver:second_edit',e,{'old':'001','new':'002','occurrences':6});eq('driver:second_forward_count',ins['original_driver'].count(e['old']),6);eq('driver:second_reverse_count',ins['current_driver'].count(e['new']),6);eq('driver:second_whole_forward',ins['original_driver'].replace(e['old'],e['new']),ins['current_driver']);eq('driver:second_whole_reverse',ins['current_driver'].replace(e['new'],e['old']),ins['original_driver']);eq('driver:no_policy_changes',d2['policy_changes'],[])
    driver=ins['current_driver'];tree=ast.parse(driver);fns=[x for x in tree.body if isinstance(x,ast.FunctionDef)];eq('driver:functions',[x.name for x in fns],['pin','checked_file','save','child_limits','stage','ordered_axiom_map','main'])
    ck('driver:PATH','ENV["PATH"]=str(Path(PLAN["compiler"]["path"]).parent)' in driver);ck('driver:readonly_guard','assert stat.S_IMODE(info.st_mode)==0o444' in driver and 'assert info.st_nlink==1' in driver);ck('driver:source_bypass_guard','sorry|admit|native_decide' in driver);ck('driver:parent_inventory','assert set(str(p) for p in LIB.rglob("*.olean"))==set(snapshot)' in driver)
    ck('driver:ordered_allowlist','assert list(observed)==endpoints' in driver and "set(value)<=set(PLAN['allowed_axioms'])" in driver);ck('driver:failed_stage_stops',all('if '+v+'["status"]!="passed"' in driver for v in ['strict','replay','check']))
    eq('driver:receipt_functions',len(fns),7)
    ti,ts,tr,tp=[J('in:'+k) for k in ['transport_intent','transport_start','transport_result','transport_packet']]
    eq('transport:closed',tr['status'],'ENCODED_ONCE_NEW_CHECKED_OBJECT');eq('transport:counts',tr['counts'],{'objects':1,'zlib_calls':1,'base64_calls':1,'decodes':0,'parent_proofs':0});eq('transport:unchanged',tr['input_unchanged'],True);eq('transport:no_further_encoding',tr['further_encoding_for_this_window_forbidden'],True)
    for k,x in [('intent',ti),('start',ts),('result',tr),('packet',tp)]:eq('transport:'+k+':gate',x['native_gate'],pin(ins['native_gate']))
    eq('transport:intent_object',ti['object'],g['object']);eq('transport:raw',tr['raw_object'],g['object']);eq('transport:packet_raw',tp['raw'],g['object']);eq('transport:packet_source',tp['source'],sp);eq('transport:packet_pin',tr['packet'],pin(ins['transport_packet']));eq('transport:intent_pin',tr['intent'],pin(ins['transport_intent']));eq('transport:start_pin',tr['started'],pin(ins['transport_start']));eq('transport:start_intent',ts['intent'],pin(ins['transport_intent']))
    ident('transport:opaque_payload',tp['payload'],tp['encoded']);ck('transport:ASCII',ins['transport_packet'].isascii());ck('transport:base64_alphabet',bool(re.fullmatch(r'[A-Za-z0-9+/]*={0,2}',tp['payload'])));eq('transport:literal_size',len(tp['payload']),4*((tp['compressed']['bytes']+2)//3));eq('transport:compressed_join',tp['compressed'],tr['compressed']);eq('transport:encoded_join',tp['encoded'],tr['encoded'])
    for k,x in [('intent',ti),('started',ts),('result',tr)]:eq('transport:whole_'+k,nb['transport'][k],x)
    eq('transport:bindings_packet',nb['transport']['packet'],pin(ins['transport_packet']));eq('transport:builder_codec_count',nb['transport']['payload_reencoding_or_decoding_by_this_builder'],0)
    fw=J('in:supplied_forward')['result'];eq('forward:counts',fw['counts'],{'packets':13,'nongrowing':10,'growing':3,'failed':0})
    for p in fw['packets']:
        q,ports=p['source'],p['reverse'];lo=[0];v=[];steps=[]
        for x in q:lo.append((x+lo[-1])//10)
        if p['mode']=='G':v.append(1+q[0]%10)
        for i,x in enumerate(q):
            eq('forward:'+p['label']+':reverse:'+str(i),(x+ports[i+1])//10,ports[i])
            if p['mode']=='NG':v.append((x+lo[i])%10+(x+ports[i+1])%10)
            elif i+1<len(q):v.append((q[i+1]+lo[i+1])%10+(x+ports[i+1])%10)
            steps.append({'index':i,'source':x,'low_in':lo[i],'low_out':lo[i+1],'reverse_in':ports[i+1],'reverse_out':ports[i]})
        eq('forward:'+p['label']+':output',v,p['target']);eq('forward:'+p['label']+':recorded_output',v,p['actual_output']);eq('forward:'+p['label']+':steps',steps,p['steps']);ck('forward:'+p['label']+':bounds',all(0<=x<=18 for x in q) and all(x in (0,1) for x in ports))
    joins={'complete_original_source_preparation':'original_source_preparation','complete_original_source_input_index':'original_source_input_index','complete_current_source_preparation':'source_preparation','complete_current_source_input_index':'source_input_index','complete_parent_author_intake':'parent_intake','complete_parent_author_index':'parent_index','complete_parent_history':'parent_history','closed_parent_author_reproduction':'parent_closed_reproduction','actual_parent_peer':'actual_parent_peer','actual_parent_peer_intake':'actual_parent_peer_intake','actual_parent_peer_index':'actual_parent_peer_index','complete_parent_closure':'baseline_closure','complete_original_prefreeze_closure':'original_closure','complete_source_repair':'source_repair','complete_original_failed_gate':'original_failed_gate','complete_original_driver_delta':'driver_delta','complete_current_driver_delta':'driver_delta002'}
    for k,r in joins.items():eq('history:whole_'+k,hist[k],J('in:'+r))
    eq('history:old_full_source',hist['complete_parent_source'],ins['parent_source']);eq('history:failed_full_log',hist['complete_original_failed_log'],ins['original_failed_log']);eq('history:two_versions',hist['current_source_versions'],[{'identity':pin(oldsrc),'complete_source':oldsrc,'status':failed['status']},{'identity':sp,'complete_source':src,'status':g['status']}])
    for k,v in [('original_failed_compiler_outputs_excluded',True),('current_native_failure_count',0),('historical_failed_strict_count',1),('closed_parent_reproductions_repeated',0),('parent_proof_invocations',0),('old_raw_or_log_reopened',0)]:eq('history:'+k,hist[k],v)
    eq('parent:reviewer',peer['reviewer'],cfg['reviewer']);eq('parent:status',peer['status'],'COMPLETE_INDEPENDENT_PASS2641');eq('parent:total',peer['counts']['total'],2641);eq('parent:source',peer['current_source'],pin(ins['parent_source']));eq('parent:object',peer['current_raw_object'],pg['object']);eq('parent:contract',peer['complete_current_contract'],pin(ins['parent_contract']));eq('parent:gate',peer['current_native_gate'],pin(ins['parent_native_gate']))
    eq('parent:no_findings',peer['candidate_findings'],[]);eq('parent:no_changes',peer['candidate_changes'],[]);eq('parent:intake_review',pt['review'],pin(ins['actual_parent_peer']));eq('parent:intake_index',pt['index'],pin(ins['actual_parent_peer_index']));eq('parent:index_review',pi['review'],pin(ins['actual_parent_peer']));eq('parent:publication_review',pc['objects']['review.json']['pin'],pin(ins['actual_parent_peer']));eq('parent:publication_status',pc['status'],'ALL_20_COMPANION_TEXTS_PUBLISHED_EXACT_READBACK');ck('parent:all_publications_exact',all(x['status']=='PUBLISHED_EXACT_READBACK' for x in pc['objects'].values()))
    eq('contract:complete_actual_parent',con['actual_parent_source_peer']['complete_review'],peer);eq('contract:actual_parent_reviewer',con['actual_parent_source_peer']['actual_reviewer'],cfg['reviewer']);eq('contract:parent_status',con['actual_parent_source_peer']['status'],peer['status'])
    phys=J('physical_readback');eq('physical:four_files',len(phys['files']),4)
    for f in phys['files']:
        k='physical:'+f['role'];eq(k+':identity',f['actual'],f['expected']);eq(k+':mode',f['mode'],'0444');eq(k+':links',f['links'],1);eq(k+':symlink',f['symlink'],False)
    eq('scope:not_global',scope['global196_resolved'],False);eq('scope:not_all_residual',scope['residual_branch_excluded'],False);eq('scope:only_excluded_family',scope['excluded_actual_subfamily'],'[5,14,10,18]');eq('scope:current_author_labels',con['independent_source_peer'],'PENDING');eq('scope:canonical_separate',con['canonical_admission'],'SEPARATE_NOT_CLAIMED')
    preparation=J('reviewer_preparation');initial_failure=J('reviewer_initial_execution');descriptor_failure=J('reviewer_descriptor_execution');failed_audit=J('reviewer_descriptor_audit')
    eq('reviewer:two_preserved_corrections',len(preparation['reviewer_only_audit_failures']),2)
    eq('reviewer:original_exception',preparation['reviewer_only_audit_failures'][0],initial_failure)
    eq('reviewer:descriptor_execution',preparation['reviewer_only_audit_failures'][1],descriptor_failure)
    eq('reviewer:complete_failed_source',preparation['complete_descriptor_attempt_source'],raw['reviewer_descriptor_source'])
    eq('reviewer:complete_failed_configuration',preparation['complete_descriptor_attempt_configuration'],J('reviewer_descriptor_configuration'))
    eq('reviewer:failed_audit_identity',descriptor_failure['complete_artifacts']['audit.json'],pin(raw['reviewer_descriptor_audit']))
    eq('reviewer:failed_audit_counts',failed_audit['counts'],descriptor_failure['counts'])
    eq('reviewer:failed_audit_fifty',failed_audit['counts']['failed'],50)
    eq('reviewer:failed_ids',[x['id'] for x in failed_audit['failures']],descriptor_failure['failed_ids'])
    ck('reviewer:identity_only_comparison_failure',all(x['id'].startswith('author:input:') and x['id'].endswith(':index') and x['actual']=={f:x['expected'][f] for f in ['blob','sha256','bytes']} for x in failed_audit['failures']))
    eq('reviewer:no_candidate_changes',preparation['candidate_changes'],[]);eq('reviewer:no_candidate_findings',preparation['candidate_findings'],[])
    eq('scope:math_count',len(cfg['mathematics']),16);eq('scope:scope_count',len(cfg['scope']),16)
    failures=[c for c in checks if not c['passed']];counts={'DATA':len(checks),'mathematical_dispositions':16,'public_endpoint_dispositions':11,'scope':16,'total':len(checks)+32,'failed':len(failures)}
    audit={'schema':'Orbit.ElevenNinePeer.Audit.v1','reviewer':cfg['reviewer'],'status':'PASS' if not failures else 'FAIL','counts':counts,'checks':checks,'failures':failures}
    bindings={'schema':'Orbit.ElevenNinePeer.CompleteBindings.v1','reviewer':cfg['reviewer'],'status':audit['status'],'complete_current_contract':con,'complete_completed_closure':cl,'complete_native_bindings':nb,'complete_current_history_refinement':hr,'complete_original_parent_peer':peer,'complete_actual_parent_publication':pc,'complete_author_reproduction_receipt':repro,'complete_bounded_physical_readback':phys,'mathematical_dispositions':cfg['mathematics'],'scope':cfg['scope'],'candidate_findings':[],'candidate_changes':[]}
    history={'schema':'Orbit.ElevenNinePeer.CompletePreservedHistory.v1','complete_author_history':hist,'complete_reviewer_preparation':J('reviewer_preparation'),'complete_author_publication_history':J('author:publication-history'),'complete_parent_publication_completion':pc,'complete_twelve_direction_delta':pin(outs['complete_metadata_delta']),'all_twelve_directions_independently_checked':not failures,'original_requested_reviewer_labels_preserved':True,'proofs_repeated':0,'codecs_invoked':0,'closed_author_reproductions_repeated':0}
    result={'schema':'Orbit.ElevenNinePeer.Review.v1','reviewer':cfg['reviewer'],'source_author':cfg['author'],'status':'COMPLETE_INDEPENDENT_PASS'+str(counts['total']) if not failures else 'INDEPENDENT_REVIEW_FAILED','counts':counts,'module':cfg['module'],'current_source':sp,'current_raw_object':g['object'],'complete_current_contract':pin(outs['current_contract']),'complete_current_completed_closure':pin(outs['completed_closure']),'complete_native_bindings':pin(outs['native_bindings']),'current_native_gate':pin(ins['native_gate']),'existing_once_only_object_transport':pin(ins['transport_packet']),'complete_author_intake':pin(raw['author:intake']),'complete_author_index':pin(raw['author:index']),'closed_author_reproduction':pin(raw['author:reproduction']),'actual_parent_Ancestry2641':pin(ins['actual_parent_peer']),'actual_parent_publication':pin(raw['parent:publication']),'complete_independent_audit':pin(enc(audit)),'complete_current_bindings':pin(enc(bindings)),'complete_preserved_history':pin(enc(history)),'bounded_physical_readback':pin(raw['physical_readback']),'mathematical_dispositions':cfg['mathematics'],'scope':cfg['scope'],'candidate_findings':[],'candidate_changes':[],'new_proof_invocations':0,'object_decodes':0,'object_encodings':0,'accepted_parent_rebuilds':0,'closed_author_reproductions_repeated':0,'canonical_adoption_separate':True,'result':'The SAME [11,9,2,8+e+9v] actual row has the stated earlier nongrowing alternatives. Only actual [5,14,10,18] is excluded; v1 retains the SAME [5,9,11,8]. Full old ancestry projects exactly, and the original lift gives t-16 and K+6=L with K>=8.'}
    return {'outputs':{'audit':enc(audit),'bindings':enc(bindings),'history':enc(history),'review':enc(result)},'objects':{'complete_current_contract':con,'complete_completed_closure':cl,'complete_native_bindings':nb,'complete_history':hist}}

if __name__=='__main__':
    if len(sys.argv)!=4:raise SystemExit('usage: review.py INPUTS.json CONFIGURATION.json OUTPUT_DIRECTORY')
    raw=json.loads(Path(sys.argv[1]).read_text())['inputs'];cfg=json.loads(Path(sys.argv[2]).read_text());r=review(raw,cfg)
    out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True)
    for k,s in r['outputs'].items():(out/(k+'.json')).write_text(s)
    print(enc({'counts':json.loads(r['outputs']['audit'])['counts'],'failures':json.loads(r['outputs']['audit'])['failures'],'outputs':{k:pin(s) for k,s in r['outputs'].items()},'returned_objects':list(r['objects'])}))
