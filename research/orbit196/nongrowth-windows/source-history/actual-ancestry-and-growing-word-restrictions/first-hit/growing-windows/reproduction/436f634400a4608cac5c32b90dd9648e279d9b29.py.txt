#!/usr/bin/env python3
"""Independent current-source metadata review; no compiler, checker, network, or codec."""
from pathlib import Path
import argparse,copy,hashlib,json,re

def data(v): return (json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode()
def pin(v):
    if isinstance(v,str): v=v.encode()
    return {'blob':hashlib.sha1(b'blob '+str(len(v)).encode()+bytes([0])+v).hexdigest(),'sha256':hashlib.sha256(v).hexdigest(),'bytes':len(v)}
def imports(s): return re.findall(r'^import (\S+)\s*$',s,re.M)

def review(cfg,o,raw,physical,reproduced):
    checks=[]
    def ck(name,value): checks.append({'name':name,'status':'PASS' if value else 'FAIL'})
    a=o['complete_API.json'];c=o['complete_contract.json'];cl=o['current_closure.json'];nb=o['native_bindings.json'];h=o['complete_history.json']
    g=nb['complete_current_result'];p=nb['complete_current_plan'];s=raw['native:source001.lean'];H=o['helpers.json']
    ck('exact complete input role set',set(raw)==set(H['input_pins']) and len(raw)==34)
    for k,want in H['input_pins'].items():ck('whole input '+k,pin(raw[k])==want)
    ck('current source binds API native and peer',pin(s)==a['source']==g['source']==p['source']==cfg['source'])
    ck('same complete source throughout',a['complete_source_text']==s==h['complete_current_source']==o['current_source.lean'])
    ck('current raw object binding',a['object']==c['object']==g['object']==cfg['object']==cl['candidate_object'])
    ck('current exact gate',pin(raw['native:attempt001-result.json'])==cfg['gate']==cl['current_native_gate'])
    ck('complete source contract binding',c['complete_API']==pin(data(a)) and c['complete_native_result']==g)
    ck('current native status',g['status']=='PASS_STRICT_SAME_OBJECT_REPLAY_IMPORTED_AUDIT')
    ck('first attempt only',g['attempt']==1 and h['first_attempt_succeeded'] and h['failed_candidate_attempts']==[] and h['source_repairs']==[])
    ck('native unchanged inputs and object',g['inputs_unchanged'] and g['same_object_unchanged'] and g['accepted_rebuilds']==0)
    ck('all complete closure bindings',a['complete_current_closure']==c['complete_current_closure']==nb['complete_current_closure']==cl)
    code=re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',s,flags=re.S))
    ck('no proof bypass',not re.search(r'\b(sorry|admit|native_decide)\b|^\s*(axiom|constant|unsafe)\s',code,re.M))
    ms=list(re.finditer(r'^(private )?(def|theorem|structure)\s+(\w+)',s,re.M))
    ds=a['complete_declarations'];names=[a['namespace']+'.'+m[3] for m in ms if m[2]=='theorem' and not m[1]]
    ck('all declarations in exact order',[m[3] for m in ms]==[d['name'] for d in ds]==[d['declaration'] for d in cfg['mathematical_dispositions']] and len(ds)==13)
    ck('all nine public endpoints',names==a['public_endpoints']==g['endpoints']==p['endpoints'] and len(names)==9)
    ck('all printed names',names==[a['namespace']+'.'+v for v in re.findall(r'^#print axioms\s+(\S+)\s*$',s,re.M)])
    ck('complete contract declarations',c['complete_current_declarations']==ds)
    for d in ds:
        k=d['name'];span=s.encode()[d['start_byte']:d['end_byte']].decode()
        ck('own complete span '+k,span==d['complete_span'] and pin(span)==d['span_identity'])
        ck('own exact source '+k,d['source']==cfg['source'])
        ck('own exact header '+k,span.startswith(d['complete_header']) and pin(d['complete_header'])==d['header_identity'])
    ck('native stage count',len(g['stages'])==3)
    ck('compiler identity',cl['compiler']['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023')
    ck('checker identity',cl['checker']['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9')
    ck('plan driver binding',g['plan']==pin(raw['native:attempt001-plan.json']) and g['driver']==pin(raw['native:run_gate.py']))
    ck('native plan closure',p['input_closure']==pin(raw['native:input-closure.json']))
    for j,n in enumerate(['strict','official-replay','imported-axioms']):
        st=g['stages'][j]
        ck('native stage '+n,st['name']==n and st['exit_code']==0 and st['status']=='PASS' and not st['wall_timeout'])
        ck('whole stage '+n,st==json.loads(raw['native:attempt001-'+n+'.json']))
        ck('whole stage log '+n,st['log_pin']==pin(raw['native:attempt001-'+n+'.log']))
        ck('bounded stage '+n,st['limits']=={'cpu_seconds':1200,'wall_seconds':1210,'address_space_bytes':8589934592,'threads':1})
        if n!='official-replay':ck('warnings errors '+n,'-DwarningAsError=true' in st['command'] and '-j1' in st['command'])
        else:ck('official current module replay',st['command']==[cl['checker']['path'],cfg['module']])
    pat=r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for phase,key in [('strict','strict_axioms'),('imported-axioms','imported_axioms')]:
        log=raw['native:attempt001-'+phase+'.log'];parsed=[(m[1],[v.strip() for v in (m[2] or '').split(',') if v.strip()]) for m in re.finditer(pat,log)]
        ck('entire axiom log consumed '+phase,re.sub(pat,'',log).strip()=='')
        ck('exact axiom names '+phase,[n for n,v in parsed]==names and dict(parsed)==g[key])
        for n,v in parsed:ck('allowed axioms '+phase+' '+n,set(v)<={'propext','Classical.choice','Quot.sound'} and len(v)==len(set(v)))
    ck('strict imported axioms identical',g['strict_axioms']==g['imported_axioms']==a['strict_axioms'])
    docs=a['complete_input_defining_sources'];rows=cl['rows'];lookup={r['module']:r for r in rows};bydoc={d['module']:d for d in docs}
    ck('seven exact parents',len(rows)==len(lookup)==len(docs)==7 and set(lookup)==set(bydoc))
    ck('executed parent closure unchanged',rows==nb['complete_executed_closure']['rows']==json.loads(raw['native:input-closure.json'])['rows'])
    ck('root import exact',imports(s)==cl['candidate_imports']==[docs[-1]['module']])
    order={r['module']:j for j,r in enumerate(rows)};order[cfg['module']]=len(rows)
    edges=[];standard=[]
    for d in docs:
        n=d['module'];r=lookup[n];text=d['complete_source_text']
        ck('whole parent source '+n,pin(text)==d['source']==r['source'])
        ck('whole parent object '+n,d['object']==r['object'])
        ck('parent import list '+n,imports(text)==d['imports']==r['imports'])
        for dep in r['imports']:
            if dep.startswith('P196.'):
                edges.append([n,dep]);ck('topological dependency '+n+' '+dep,dep in order and order[dep]<order[n])
            else:standard.append([n,dep])
    edges.append([cfg['module'],docs[-1]['module']])
    ck('all project edges',edges==cl['project_edges'] and len(edges)==7)
    ck('all standard edges',standard==cl['standard_edges'] and len(standard)==1 and standard[0][1]=='Std')
    selected=a['complete_selected_inherited_interfaces']
    ck('sixteen complete selected interfaces',len(selected)==16)
    for d in selected:
        text=bydoc[d['module']]['complete_source_text'];span=text.encode()[d['start_byte']:d['end_byte']].decode();n=d['qualified_name']
        ck('whole inherited span '+n,span==d['complete_span'] and pin(span)==d['span_identity'])
        ck('inherited source '+n,d['source']==lookup[d['module']]['source'])
        ck('inherited header '+n,span.startswith(d['complete_header']) and pin(d['complete_header'])==d['header_identity'])
    ck('all eight physical pairs',len(physical['rows'])==8)
    for r in physical['rows']:
        want=lookup[r['module']] if r['module']!=cfg['module'] else cfg
        ck('physical source '+r['module'],r['source']==want['source'])
        ck('physical object '+r['module'],r['object']==want['object'])
        ck('stable source object reads '+r['module'],r['stable'])
    ck('same actual parent peer',cl['complete_current_parent_cap_peer']==c['complete_actual_parent_cap_peer']==json.loads(raw['actual_parent_peer']))
    ck('actual parent review bound',pin(raw['actual_parent_peer'])==cl['actual_parent_cap_peer'] and json.loads(raw['actual_parent_peer'])['status']=='COMPLETE_INDEPENDENT_PASS1516')
    ck('metadata reproduction all pass',reproduced['status']=='PASS' and reproduced['counts']=={'inputs':34,'whole_outputs':9,'complete_returned_objects':4,'whole_directions':6,'checks':81,'failed':0})
    ck('exact original author reproduction',reproduced==o['reproduction.json'])
    ck('no native or codec in review',reproduced['native_invocations']==reproduced['object_codecs']==reproduced['parent_reproductions_repeated']==0)
    failed=[v for v in checks if v['status']!='PASS']
    result={'schema':'p196.cp157.growing-windows.root-peer.v1','reviewer':'/root','status':'COMPLETE_CURRENT_SOURCE_PASS' if not failed else 'FAILED_DATA_REVIEW','module':cfg['module'],'source':cfg['source'],'object':cfg['object'],'gate':cfg['gate'],'counts':{'data':len(checks),'failed':len(failed),'mathematical_dispositions':13,'public_endpoints':9,'physical_pairs':8,'current_author_reproduction_checks':81},'mathematical_dispositions':cfg['mathematical_dispositions'],'scope':cfg['scope'],'candidate_findings':failed,'candidate_changes':[]}
    bindings={'schema':'p196.cp157.growing-windows.root-peer-bindings.v1','configuration':cfg,'complete_current_API':a,'complete_current_contract':c,'complete_native_result':g,'all_input_identities':{k:pin(v) for k,v in raw.items()},'all_author_artifact_identities':cfg['author_artifacts'],'physical':physical,'complete_current_author_reproduction':reproduced}
    return {'review':result,'checks':checks,'bindings':bindings}

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--author',required=True);ap.add_argument('--out',required=True);args=ap.parse_args()
    out=Path(args.out);author=Path(args.author);cfg=json.loads((out/'configuration.json').read_text())
    assert not (out/'review.json').exists(),'Current peer already reviewed'
    o={}
    for name,want in cfg['author_artifacts'].items():
        b=Path(cfg['author_artifact_paths'][name]).read_bytes();assert pin(b)==want,name;o[name]=json.loads(b) if name.endswith('.json') else b.decode()
    raw=json.loads((author/'inputs.json').read_text())['inputs'];h=o['helpers.json']
    assert pin(h['complete_reproduction_source'])==cfg['author_artifacts']['reproduce.py']
    assert pin(h['complete_python_source'])==cfg['author_artifacts']['build.py']
    ns={'__name__':'root_metadata_reproduction'};exec(compile(h['complete_reproduction_source'],'<current_metadata_reproducer>','exec'),ns)
    expected={k:o[k+('.lean' if k=='current_source' else '.json')] for k in h['output_pins']}
    expected={k:v if isinstance(v,str) else data(v).decode() for k,v in expected.items()}
    rr=ns['reproduce'](raw,h,expected)
    (out/'author-reproduction.json').write_bytes(data(rr['report']))
    cl=o['current_closure.json'];pairs=[{k:r[k] for k in ['module','source_path','object_path']} for r in cl['rows']]
    pairs.append({'module':cfg['module'],'source_path':cfg['native_candidate_source'],'object_path':cfg['native_candidate_object']})
    physical={'schema':'p196.cp157.growing-windows.root-physical.v1','rows':[],'native_invocations':0,'object_codecs':0}
    for r in pairs:
        vals={};stable=True
        for kind in ['source','object']:
            path=Path(r[kind+'_path']);before=path.stat();b=path.read_bytes();after=path.stat();vals[kind]=pin(b);stable &= (before.st_size,before.st_mtime_ns)==(after.st_size,after.st_mtime_ns)
        physical['rows'].append({'module':r['module'],**vals,'stable':stable})
    (out/'physical.json').write_bytes(data(physical))
    result=review(cfg,o,raw,physical,rr['report']);again=review(cfg,o,raw,physical,rr['report'])
    repro={'schema':'p196.cp157.growing-windows.root-peer-reproduction.v1','configuration':pin((out/'configuration.json').read_bytes()),'helper':pin(Path(__file__).read_bytes()),'physical':pin(data(physical)),'author_reproduction':pin(data(rr['report'])),'outputs':{},'whole_output_comparisons':[],'native_invocations':0,'object_codecs':0,'parent_reproductions':0,'current_author_reproductions':1}
    for n,v in result.items():
        b=data(v);assert b==data(again[n]),n;(out/(n+'.json')).write_bytes(b);repro['outputs'][n]=pin(b);repro['whole_output_comparisons'].append(n)
    (out/'reproduction.json').write_bytes(data(repro));print(json.dumps({'status':result['review']['status'],'counts':result['review']['counts'],'failures':result['review']['candidate_findings'],'outputs':repro['outputs']}))
    assert not result['review']['candidate_findings']
if __name__=='__main__':main()
