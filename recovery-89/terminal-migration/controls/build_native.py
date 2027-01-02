#!/usr/bin/env python3
"""Complete native forward/inverse proposal from an explicitly composed typed domain."""
from pathlib import Path
import base64
import hashlib
import importlib.util
import json
import posixpath
import re
from build_routes import P, W, U, EXPECTED_BASE, encode, pin, compose_current
from build_support import OUT

checks=0


def need(ok,label):
    global checks
    checks+=1
    if not ok:raise ValueError(label)


def tree_id(raw):
    return hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()


def entries(raw,directory,rows):
    out=[];offset=0
    while offset<len(raw):
        space=raw.index(b' ',offset);nul=raw.index(b'\0',space)
        mode=raw[offset:space].decode().zfill(6);name=raw[space+1:nul].decode();sha=raw[nul+1:nul+21].hex()
        need(name and '/' not in name and len(sha)==40,'Complete native name and identity')
        row={'path':name,'mode':mode,'type':'tree' if mode=='040000' else 'blob','sha':sha}
        if row['type']=='blob':
            path=directory+('/' if directory else '')+name;t=rows[path]
            need(t['git_blob']==sha and t['mode']==mode and t['type']=='blob','Typed native leaf')
            row['size']=t['bytes']
        out.append(row);offset=nul+21
    need(offset==len(raw),'Complete native stream')
    return out


def build():
    current,base=compose_current()
    literal=W/'tail624-review/literal/public-p196-latest663-partitioned/resume.py'
    need(pin(literal.read_bytes())=={'bytes':29729,'git_blob':'9a557edbc1d0365229f2e447fcfb1ee78c489351','sha256':'fe1822676458cc26ccedc125936ff2b3afa5bced8fb3e6fd6c0f596577daf09d'},'Exact literal native engine')
    spec=importlib.util.spec_from_file_location('tail624_terminal_native',literal);engine=importlib.util.module_from_spec(spec);spec.loader.exec_module(engine)
    forest=engine.Forest.from_rows(current)
    need(forest.root==EXPECTED_BASE['tree'] and forest.count==EXPECTED_BASE['files'],'Complete composed native base root and count')
    route_raw=(P/'ROUTES.json').read_bytes();routes=json.loads(route_raw)
    need(routes['base_composition']==base,'Exact route base composition')
    support_raw=(P/'SUPPORT_FILES.json').read_bytes();support=json.loads(support_raw)['files']
    support_result=json.loads((P/'SUPPORT_RESULT.json').read_bytes())
    pending=list(support_result['pending_readings'])
    if 'actual_selection' not in base:pending.append('ACTUAL_BASE_SELECTION.json')
    ops=[]
    for r in routes['routes']:
        if r['placement']=='NEW_LITERAL_ORIGINAL':
            need(r['destination'] not in current,'Exact original destination absence')
            ops.append({'path':r['destination'],'before':None,'after':r['tuple'],'kind':'A','source_content_id':r['content_id']})
        else:need(current.get(r['destination'])==r['tuple'],'Exact retained typed alias')
    guide=U+'/README.md';pair=json.loads((P/'GUIDE_PAIR.json').read_bytes())
    need(pair['path']==guide,'Sole modified guide')
    for r in support:
        body=(OUT/r['path']).read_bytes();need(pin(body)==r['identity'],'Whole support afterimage')
        if r['path']==guide:
            need(current[r['path']]['git_blob']==pair['before']['git_blob'] and current[r['path']]['bytes']==pair['before']['bytes'],'Exact guide preimage')
            before=pair['before_utf8'].encode();after=pair['after_utf8'].encode();append=pair['append_utf8'].encode()
            need(pin(before)==pair['before'] and pin(after)==pair['after'] and before+append==body==after and after[:-len(append)]==before,'Complete guide append and inverse')
            ops.append({'path':r['path'],'before':current[r['path']],'after':r['tuple'],'kind':'M','support_identity':r['identity']})
        else:
            need(r['path'] not in current,'Exact support destination absence')
            ops.append({'path':r['path'],'before':None,'after':r['tuple'],'kind':'A','support_identity':r['identity']})
    ops.sort(key=lambda r:r['path'].encode());need(len({r['path'] for r in ops})==len(ops),'Unique operation paths')
    simple=[{k:r[k] for k in ('path','before','after','kind')} for r in ops]
    dirs=engine.changed_ancestors(simple);before_nodes={p:forest.native(p) for p in dirs};before_ids=forest.ids();before_streams=forest.stream_bytes.copy()
    changed=forest.apply(simple);need(changed==sorted(dirs),'Exact affected directory domain')
    final_rows=dict(forest.rows());need(len(final_rows)==len(current)+sum(r['kind']=='A' for r in ops),'Complete typed leaf count')
    need(all(final_rows[p]==t for p,t in current.items() if p!=guide),'All other prior leaves literal')
    need(all(not r['path'].startswith(('lean/','tools/','.github/')) for r in ops),'Active mathematical and maintenance domains unchanged')
    after_ids=forest.ids();protected={}
    for p in ('lean','tools','.github'):
        protected[p]={'before':before_ids.get(p),'after':after_ids.get(p)};need(protected[p]['before']==protected[p]['after'],'Literal protected native subtree '+p)
    frames={};siblings=0
    for p in sorted(dirs,key=lambda p:(-p.count('/'),-len(p),p)):
        b=before_nodes[p];a=forest.native(p);need(a is not None and tree_id(a[1])==a[0],'Whole after native directory')
        be=entries(b[1],p,current) if b else [];ae=entries(a[1],p,final_rows)
        if b:need(tree_id(b[1])==b[0],'Whole before native directory')
        by_name={r['path']:r for r in ae};siblings+=sum(by_name.get(r['path'])==r for r in be)
        frames[p]={'path':p,'before_sha':b[0] if b else None,'before_entries':be,'before_provider_kind':'COMPLETE_ORDERED_TYPED_DOMAIN_NATIVE_RECONSTRUCTION' if b else 'EXACT_DIRECTORY_ABSENCE','after_sha':a[0],'after_entries':ae,'native_before_base64':base64.b64encode(b[1]).decode() if b else None,'native_after_base64':base64.b64encode(a[1]).decode()}
    target_root,target_count=forest.root,forest.count
    forest.apply(simple,inverse=True)
    need(forest.root==EXPECTED_BASE['tree'] and forest.count==EXPECTED_BASE['files'] and forest.stream_bytes==before_streams and dict(forest.rows())==current,'Complete native all-leaf inverse')
    links=[]
    for r in support:
        if not r['path'].endswith('.md'):continue
        text=(OUT/r['path']).read_text()
        for m in re.finditer(r'\[[^\]]*\]\(([^)]+)\)',text):
            href=m.group(1);need(not re.match(r'[a-z]+://',href),'Generated maintained link is local')
            target=posixpath.normpath(posixpath.join(posixpath.dirname(r['path']),href.split('#',1)[0]))
            need(target in final_rows,'Exact maintained link endpoint '+target)
            links.append({'from':r['path'],'byte_offset':len(text[:m.start()].encode()),'href':href,'target':target,'target_tuple':final_rows[target]})
    counts={'A':sum(r['kind']=='A' for r in ops),'M':sum(r['kind']=='M' for r in ops),'D':0,'R':0}
    need(counts['M']==1,'Only the literal README append is modified')
    selected=base.get('actual_selection',{'commit':None,**EXPECTED_BASE})
    actual_base={k:selected[k] for k in ('commit','tree','files')}
    plan={'schema':'p196.tail624.terminal-physical-plan.v1','base':actual_base,'base_composition':base,'operations':ops,'expected_tree':target_root,'expected_files':target_count,'counts':counts,'directories':frames,'original_payload_contents':routes['counts']['new_original_contents'],'original_payload_bytes':routes['counts']['new_original_bytes'],'exact_existing_alias_contents':routes['counts']['exact_existing_alias_contents'],'input_pins':{'routes':pin(route_raw),'support_files':pin(support_raw),'literal_native_engine':pin(literal.read_bytes()),'guide_pair':pin((P/'GUIDE_PAIR.json').read_bytes())},'protected_subtrees':protected,'pending_source_or_base_inputs':pending,'authorship':'Intake authored placement and deterministic construction; separate Root/peer readings retain their own declared scope. Root owns actual selection, installation and refs.','authority':{'install_or_ref_mutation':False,'current_native_credit':False,'owner_or_manifest_admission':False}}
    (P/'PLAN.json').write_bytes(encode(plan));(P/'LINKS.json').write_bytes(encode({'schema':'p196.tail624.terminal-maintained-links.v1','rows':links}))
    result={'schema':'p196.tail624.terminal-native-result.v1','status':'PASS_DRAFT_NATIVE_FORWARD_INVERSE_PENDING_INPUTS' if pending else 'PASS_CONCRETE_SOURCE_AND_NATIVE_PROPOSAL','conditions':checks,'pending_inputs':pending,'base':actual_base,'expected_tree':target_root,'expected_files':target_count,'counts':counts,'affected_directories':len(frames),'existing_directories':sum(r['before_sha'] is not None for r in frames.values()),'new_directories':sum(r['before_sha'] is None for r in frames.values()),'literal_native_siblings':siblings,'maintained_links':len(links),'unique_link_targets':len({r['target'] for r in links}),'full_inverse':True,'protected_subtrees':protected,'plan':pin((P/'PLAN.json').read_bytes()),'links':pin((P/'LINKS.json').read_bytes()),'actual_installation':False,'original_program_executions':0}
    (P/'NATIVE_RESULT.json').write_bytes(encode(result));print(json.dumps(result,indent=2))


if __name__=='__main__':build()
