#!/usr/bin/env python3
"""Finite original-byte preservation routes; no original program or Lean execution."""
from pathlib import Path, PurePosixPath
import collections
import hashlib
import json
import re

P = Path(__file__).resolve().parent
W = P.parent.parent
U = "research/orbit196/first-hit/terminal-carry"
OLD = {"commit":"a379fd35cf22f07f52a5dce733d815d71ce88fde","tree":"f9aadb72bf0a94b1d879544679d36b2c6736586f","files":155604}
ANTECEDENT_BASE = {"commit":"0886440bddc6a87cfeac3353a676a6f7660dd6d5","tree":"0b5e71af522a511b1c1b7427c71b92d2fd94c8a9","files":159306}
EXPECTED_BASE = {"commit":"18d00dc8c0c0256c04342c958f11bd659db863f2","tree":"e11559d6d1289929feb02dc67ea48b9e16b02ba0","files":159502}
CAP_CHILD = {
    "CapActualFirstHitNineRunTwentyTwoEightFourteenExclusion.lean":"cap-actual/twenty-two-eight/fourteen-exclusion",
    "CapActualFirstHitNineRunTwentyTwoEightNextRestriction.lean":"cap-actual/twenty-two-eight/next-restriction",
    "CapActualFirstHitNineRunTwentyTwoEightSurvivorRows.lean":"cap-actual/twenty-two-eight/survivor-rows",
    "CapActualFirstHitNineRunTwentyTwoEightThreeExclusion.lean":"cap-actual/twenty-two-eight/three-exclusion",
    "CapActualFirstHitNineRunTwentyTwoEightTwelveExclusion.lean":"cap-actual/twenty-two-eight/twelve-exclusion",
    "CapActualFirstHitNineRunTwentyTwoEightWeightPruning.lean":"cap-actual/twenty-two-eight/weight-pruning",
    "CapActualFirstHitNineRunTwentyTwoEightZeroExclusion.lean":"cap-actual/twenty-two-eight/zero-exclusion",
    "CapActualOriginalSeventeenNineNonhighBufferObstruction.lean":"cap-actual/original-time-buffers/seventeen-nine-nonhigh",
    "CapActualOriginalTwentyThreeSixteenTwelveBufferObstruction.lean":"cap-actual/original-time-buffers/sixteen-twelve",
}
SOURCE_ONLY_CHILD = {
    44:"seven-nine-exits/twenty-three-width",45:"selected-six/successor-twenty-five",
    46:"selected-six/center-port-frontier",47:"selected-six/even-center",48:"selected-six/relaxed-all-widths",
}


def encode(o):
    return (json.dumps(o,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()


def pin(raw):
    return {"bytes":len(raw),"git_blob":hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest()}


def typed(t):
    assert set(t)=={'mode','type','git_blob','bytes'}
    assert t['mode'] in ('100644','100755') and t['type']=='blob'
    assert re.fullmatch('[a-f0-9]{40}',t['git_blob']) and type(t['bytes']) is int and t['bytes']>=0
    return t['mode'],t['type'],t['git_blob'],t['bytes']


def load(path):
    return json.loads(path.read_bytes())


def slug(s):
    s=re.sub(r'([a-z0-9])([A-Z])',r'\1-\2',s)
    s=re.sub(r'([A-Z]+)([A-Z][a-z])',r'\1-\2',s)
    return re.sub('[^a-z0-9]+','-',s.lower()).strip('-') or 'original'


def verify_actual_selection(selected):
    assert selected['schema']=='p196.tail624.terminal-actual-base-selection.v1'
    assert selected['commit']=='0886440bddc6a87cfeac3353a676a6f7660dd6d5'
    assert selected['tree']==ANTECEDENT_BASE['tree'] and selected['files']==ANTECEDENT_BASE['files']
    assert selected['actual_counts']=={'A':3530,'D':0,'M':1,'R':0}
    assert selected['actual_parents']==['a3ccd54e094235f8cd6a6a133ba63ef3c3851871']
    assert selected['actual_source']=={'commit':'a3ccd54e094235f8cd6a6a133ba63ef3c3851871','files':155776,'tree':'57d519a8dd47731b335b0429fdb0d551d3304ad0'}
    assert selected['complete_actual_directory_count']==392
    assert selected['whole_actual_evidence']=={'git_blob':'216d4cf02f23fd16a2117ff6ea675ebd560a30be','bytes':3271195,'sha256':'13d3635604c3795c25d66d21b30861fd839f65b9a0d0550ab645648ff80183e1'}
    for label in ('root_provider','commit_provider'):
        record=selected[label];raw=record['complete_provider_utf8'].encode()
        assert pin(raw)==record['identity'] and json.loads(raw)==record['parsed']
    root=selected['root_provider']['parsed'];commit=selected['commit_provider']['parsed']
    assert root['sha']==selected['tree'] and root['truncated'] is False
    assert commit['sha']==selected['commit'] and commit['tree']['sha']==selected['tree']
    assert [r['sha'] for r in commit['parents']]==selected['actual_parents']
    rows=root['tree'];assert len({r['path'] for r in rows})==len(rows)
    native=[]
    for row in sorted(rows,key=lambda r:(r['path']+('/' if r['type']=='tree' else '')).encode()):
        assert row['path'] and '/' not in row['path'] and '\0' not in row['path']
        assert re.fullmatch('[a-f0-9]{40}',row['sha'])
        assert (row['mode']=='040000')==(row['type']=='tree')
        if row['type']=='blob':assert type(row['size']) is int and row['size']>=0
        native.append(row['mode'].lstrip('0').encode()+b' '+row['path'].encode()+b'\0'+bytes.fromhex(row['sha']))
    raw=b''.join(native)
    assert hashlib.sha1(b'tree '+str(len(raw)).encode()+b'\0'+raw).hexdigest()==selected['tree']
    for path,expected in {'lean':'0fcc74ec8b67bcadff20abe9232ae372f22cc493','tools':'f9ffa0e0e253f3c57478abf2a297632f38eb182f','.github':'6ae30dcd9655027ee65d830b4f37ecece627c604'}.items():
        assert next(r['sha'] for r in rows if r['path']==path)==expected


def compose_current():
    inventory_path=W/'tail624-review/current-extension/CURRENT_INVENTORY.json'
    raw=inventory_path.read_bytes()
    assert pin(raw)=={'bytes':36049779,'git_blob':'d485d3f07f778082a36b20ef1f23fbdea36c8744','sha256':'d5520af57be5fad06b7fedb64abc0f5de80ab154f2784be617354f435ee70a19'}
    current=json.loads(raw);assert len(current)==OLD['files']
    archive=load(P.parent/'native172-review/WORK.json')
    motif=load(P.parent/'motif-phase1/PLAN.json')
    bridge=load(P.parent/'native172-review/BRIDGE.json')
    assert archive['base']==OLD and motif['base']==OLD
    assert archive['counts']=={'A':172,'M':0,'D':0,'R':0}
    assert motif['counts']=={'A':3530,'M':1,'D':0,'R':0}
    seen=set()
    for packet in (archive,motif):
        for op in packet['operations']:
            assert op['path'] not in seen
            seen.add(op['path'])
            assert current.get(op['path'])==op['before']
            assert op['kind'] in ('A','M')
            typed(op['after']);current[op['path']]=op['after']
    assert len(current)==ANTECEDENT_BASE['files']
    source={"status":"DERIVED_COMPLETE_TYPED_DOMAIN_PENDING_ACTUAL_MOTIF_BASE_SELECTION","original_complete_inventory":pin(raw),"original_base":OLD,"ordered_extensions":[pin((P.parent/'native172-review/WORK.json').read_bytes()),pin((P.parent/'motif-phase1/PLAN.json').read_bytes())],"exact_disjoint_root_bridge":pin((P.parent/'native172-review/BRIDGE.json').read_bytes()),"expected_base":EXPECTED_BASE}
    selection_file=P/'ACTUAL_BASE_SELECTION.json'
    if selection_file.exists():
        selected=load(selection_file)
        verify_actual_selection(selected)
        assert selected['source_bridge']==source['exact_disjoint_root_bridge']
        source['actual_selection']=selected
        source['status']='COMPLETE_TYPED_DOMAIN_WITH_EXPLICIT_ACTUAL_BASE_SELECTION'
    assert 'actual_selection' in source,'The actual preceding motif installation is required.'
    bridge_dir=P.parent/'archive196-bridge'
    archive_raw=(bridge_dir/'WORK.json').read_bytes()
    assert pin(archive_raw)=={'bytes':245076,'git_blob':'794652e9004fe8f752b1545ea7d8f5d23dcea05a','sha256':'d68dafcc1ffe1e7f1d2361a60f4a688d42237e62f8941234600c8b825016c79f'}
    archive=json.loads(archive_raw);bridge_raw=(bridge_dir/'BRIDGE.json').read_bytes()
    assert pin(bridge_raw)=={'bytes':29210,'git_blob':'e1a0e6810e901a13ae94d2ebf5523d796db147b3','sha256':'72b2ac820d6f89515b0a344a049e4a077e7bad9a0778c18126ee252ad8beb35f'}
    bridge=json.loads(bridge_raw)
    assert bridge['base']==archive['base']==ANTECEDENT_BASE and bridge['target']==EXPECTED_BASE
    assert bridge['full_native_forward_inverse'] is True and bridge['affected_directories']==56
    assert bridge['counts']==archive['counts']=={'A':196,'M':0,'D':0,'R':0}
    assert archive['expected_tree']==EXPECTED_BASE['tree'] and archive['expected_files']==EXPECTED_BASE['files']
    assert len(archive['operations'])==196
    for op in archive['operations']:
        assert op['kind']=='A' and op['before'] is None and op['path'].startswith('reproduction/verification/source-migration-checks/')
        assert op['path'] not in current and op['path'] not in seen
        seen.add(op['path']);typed(op['after']);current[op['path']]=op['after']
    assert len(current)==EXPECTED_BASE['files']
    source['ordered_extensions'].append(pin(archive_raw))
    source['antecedent_actual_selection']=source.pop('actual_selection')
    source['archive196_actual_bridge']=pin(bridge_raw)
    source['actual_selection']={**EXPECTED_BASE,'bridge':pin(bridge_raw),'actual_evidence':bridge['inputs']['ACTUAL.json'],'fresh_commit':bridge['inputs']['FRESH_COMMIT.json'],'fresh_root':bridge['inputs']['FRESH_ROOT.json'],'scope':'Exact additional196 A with all56 affected native forward/inverse frames; source/custody semantics remain separately qualified Root evidence.'}
    return current,source


def cap_qualification():
    raw=(P/'CAP_SOURCE_REVIEW.json').read_bytes()
    assert pin(raw)=={'bytes':224430,'git_blob':'c98a8b63a4c0b471f4c5ea739faec447fdb861ef','sha256':'d9b0c426f090e7c74287157c5b776433de525f98437c9e0a11d984aca7db4138'}
    review=json.loads(raw);selector_raw=(P/'CAP_SOURCE_SELECTOR.json').read_bytes();selector=json.loads(selector_raw)
    interfaces_raw=(P/'CAP_EXACT_INTERFACES.json').read_bytes();interfaces=json.loads(interfaces_raw)
    root_raw=(P/'ROOT_NATIVE171_176_REVIEW.json').read_bytes();root=json.loads(root_raw)
    assert review['selector']==pin(selector_raw) and review['interfaces']==pin(interfaces_raw) and review['native_record_reading']==pin(root_raw)
    assert review['issuer']=='/root' and review['status']=='SOURCE_SCOPE_AND_EXACT_HISTORICAL_JOIN_COMPLETE'
    assert review['counts']['whole_sources']==13 and review['counts']['bytes']==498755 and review['counts']['public_headers']==32
    assert review['limits']['current_canonical_native_acceptance'] is False and review['limits']['native_execution'] is False
    by_sha={r['identity']['git_blob']:r for r in review['rows']};assert len(by_sha)==13
    source_rows={r['identity']['git_blob']:r for r in selector['rows']}
    irows={r['identity']['git_blob']:r for r in interfaces['rows']}
    assert set(by_sha)==set(source_rows)==set(irows)
    expected_classes={'HISTORICAL_EXACT_SOURCE_THREE_STAGE_PASS_CONDITIONAL':{0,1,3,6,8,12},'HISTORICAL_STRICT_BUILD_FAILURE':{7,9,11},'HISTORICAL_BLOCKED_NO_NATIVE_ENTRY':{5},'NO_MATCH_IN_SELECTED_NATIVE171_TO176_SCOPE':{2,4,10}}
    for sha,r in by_sha.items():
        s=source_rows[sha];i=irows[sha];body=s['complete_utf8'].encode()
        assert pin(body)==r['identity']==s['identity']==i['identity']
        assert r['content_id']==s['content_id'] and r['name']==s['name'] and r['original_versions']==s['original_versions']
        assert r['selected_path']==s['selected_path'] and r['selected_version']==s['selected_version'] and r['existing_exact_aliases']==s['current_aliases']
        assert r['public_headers']==[d for d in i['declarations'] if d['visibility']=='public']
        assert r['imports']==i['imports'] and r['axiom_queries']==i['axiom_queries']
        assert r['index'] in expected_classes[r['historical_status']]
        assert r['current_module_replay_credit'] is False and r['all_time_construction'] is False and r['P196_resolved'] is False
        expected=[x for x in root['records'] if x['source']['blob']==sha]
        assert len(r['historical_dispositions'])==len(expected)
        for d in r['historical_dispositions']:
            matches=[x for x in expected if x['attempt']==d['attempt'] and x['key']==d['key']]
            assert len(matches)==1 and all(matches[0].get(k)==v for k,v in d.items())
    for pair in review['pair_qualifications']:
        before=source_rows[pair['before']['git_blob']]['complete_utf8'];after=source_rows[pair['after']['git_blob']]['complete_utf8']
        assert pin(before.encode())==pair['before'] and pin(after.encode())==pair['after'] and pair['pair_order']=='LEXICOGRAPHIC_BLOB_ORDER_NOT_TIME'
        rebuilt=[];last=0
        for s in pair['spans']:
            assert s['offset_unit']=='UNICODE_CODEPOINT' and s['before_start']>=last and before[s['before_start']:s['before_start']+len(s['before'])]==s['before']
            rebuilt.extend([before[last:s['before_start']],s['after']]);last=s['before_start']+len(s['before'])
        rebuilt.append(before[last:]);assert ''.join(rebuilt)==after
        rebuilt=[];last=0
        for s in pair['spans']:
            assert s['after_start']>=last and after[s['after_start']:s['after_start']+len(s['after'])]==s['after']
            rebuilt.extend([after[last:s['after_start']],s['before']]);last=s['after_start']+len(s['after'])
        rebuilt.append(after[last:]);assert ''.join(rebuilt)==before
    return by_sha,pin(raw)


def context(path, groups):
    matches=[g for g in groups if path==g['original_prefix'] or path.startswith(g['original_prefix']+'/')]
    if not matches:return None
    g=max(matches,key=lambda r:len(r['original_prefix']));n=g['group_id']
    relative=path[len(g['original_prefix']):].lstrip('/') or PurePosixPath(path).name
    if n==3:family='verification-history/original-first-hit/progress'
    elif 4<=n<=31:family='verification-history/original-first-hit/checkpoint'+str(n+389)
    elif 32<=n<=37:family='verification-history/native'+str(n+139)
    elif 38<=n<=43:family='verification-history/native'+str(n+133)+'/recovery-parts'
    else:family='source-history/'+SOURCE_ONLY_CHILD[n]
    # Exact named control records retain the named original operation rather than the checkpoint's date.
    named=re.match(r'Native(17[1-9])',PurePosixPath(path).name)
    if named and n<32:family='verification-history/native'+named.group(1)
    return {'group_id':n,'original_prefix':g['original_prefix'],'original_path':path,'relative_path':relative,'family':family}


def file_role(path, source):
    name=PurePosixPath(path).name;low=name.lower()
    if low.endswith(('.lean','.lean.txt')):
        stem=re.sub(r'\.lean(?:\.txt)?$','',name,flags=re.I)
        audit=source and source['role']=='IMPORTED_TYPE_AUDIT'
        return ('audits' if audit else 'original-sources'),slug(stem),'.lean.txt','INACTIVE_IMPORTED_TYPE_AUDIT' if audit else 'INACTIVE_ORIGINAL_LEAN'
    if low.endswith(('.olean','.ilean')):
        stem,ext=name.rsplit('.',1);return 'original-objects',slug(stem),'.'+ext,'HISTORICAL_NATIVE_OBJECT_ONLY'
    if low.endswith(('.yml','.yaml')):return 'inactive-workflows',slug(name),'.txt','INACTIVE_ORIGINAL_WORKFLOW'
    if low.endswith(('.js','.mjs','.cjs','.py','.sh')):
        stem,ext=name.rsplit('.',1);return 'control-sources',slug(stem),'.'+ext,'ORIGINAL_PROGRAM_CONTEXT_UNRUN'
    if low.endswith('.md'):return 'historical-notes',slug(name[:-3])+'-original','.md','ORIGINAL_REPORT'
    if low.endswith('.json'):
        stem=name[:-5];control=re.search(r'manifest|selection|(^|[_-])(input|control|contract|interface|dependencies)(s|[_-]|$)',stem,re.I)
        return ('control-records' if control else 'verification-records'),slug(stem),'.json','ORIGINAL_CONTROL_OR_EVIDENCE'
    if low.endswith(('.log','.txt','.out','.err')):
        stem,ext=name.rsplit('.',1);return 'original-streams',slug(stem),'.'+ext,'ORIGINAL_STREAM_OR_TEXT'
    if '.' in name:
        stem,ext=name.rsplit('.',1);return 'original-evidence',slug(stem),'.'+slug(ext),'ORIGINAL_OPAQUE_EVIDENCE'
    return 'original-evidence',slug(name),'.txt','ORIGINAL_OPAQUE_EVIDENCE'


def construct():
    current,base=compose_current()
    comparison_path=W/'tail624-review/current-extension/COMPARISON.json';raw=comparison_path.read_bytes()
    assert pin(raw)['git_blob']=='5149c4112d432bde26ee321eecc57a67bf870140'
    comparison=json.loads(raw);assert comparison['target']==OLD
    original_groups=load(W/'tail624-review/comparison/GROUPS.json')['rows']
    groups=[g for g in original_groups if 3<=g['group_id']<=48]
    previous=load(P.parent/'motif-phase1/ROUTES.json');done={r['content_id'] for r in previous['routes']}
    selected={c for g in groups for c in g['content_ids']}-done
    assert len(selected)==1917
    contents=[r for r in comparison['rows'] if r['content_id'] in selected]
    by_tuple=collections.defaultdict(list)
    for path,t in current.items():by_tuple[typed(t)].append(path)
    for value in by_tuple.values():value.sort()
    qraw=(P/'INTAKE_SOURCE_QUALIFICATION.json').read_bytes();assert pin(qraw)['git_blob']=='9e080116fab217dd7ed117613d0e8e2bc97ba2cb'
    q=json.loads(qraw);source_by_sha={r['identity']['git_blob']:r for r in q['rows']}
    caps=load(P/'CAP_SOURCE_SELECTION.json')['rows']
    cap_by_sha={r['tuple']['git_blob']:r for r in caps}
    assert len(source_by_sha)==66 and len(cap_by_sha)==13 and not (source_by_sha.keys()&cap_by_sha.keys())
    cap_review,cap_review_pin=cap_qualification()
    routes=[];planned={}
    for content in contents:
        key=typed(content['tuple']);sha=content['tuple']['git_blob']
        aliases=by_tuple.get(key,[])
        assert aliases==sorted(content['current_aliases']),content['content_id']
        assert bool(aliases)==(content['status']=='EXACT_CURRENT_TYPED_ALIAS')
        contexts=[context(p,groups) for p in content['original_path_spellings']];contexts=[c for c in contexts if c]
        assert contexts
        contexts.sort(key=lambda c:(c['family'].startswith('verification-history/'),c['family'],c['original_path']))
        chosen=contexts[0];source=source_by_sha.get(sha);cap=cap_by_sha.get(sha)
        if source:
            family=source['proposed_subject_prefix'][len(U)+1:]
            reading='INTAKE_BOUNDED_QUALIFICATION'
        elif cap:
            family='source-history/'+CAP_CHILD[cap['name']]
            reading='ROOT_COMPLETE_PUBLIC_SCOPE_AND_EXACT_HISTORICAL_DISPOSITION_JOIN'
            assert cap_review[sha]['content_id']==content['content_id'] and cap_review[sha]['original_versions']==content['original_versions']
        else:
            family=chosen['family'];reading='ORIGINAL_OPERATION_CONTEXT_ONLY'
        for v in content['original_versions']:
            assert typed(v['tuple'])==key and v['path'] in content['original_path_spellings']
            assert v['occurrences']
            for o in v['occurrences']:
                assert 1<=o['edge']<=624 and o['side'] in ('before','after') and re.fullmatch('[a-f0-9]{40}',o['commit'])
        folder,stem,ext,kind=file_role(chosen['original_path'],source)
        desired=f'{U}/{family}/{folder}/{stem}--{sha[:12]}{ext}'
        if aliases:
            dest=min(aliases,key=lambda p:(not p.startswith(f'{U}/{family}/'),not p.startswith(U+'/'),p));placement='EXACT_EXISTING_TYPED_ALIAS'
        else:
            dest=desired;placement='NEW_LITERAL_ORIGINAL'
            assert dest not in current and dest not in planned
            assert len(PurePosixPath(dest).name.encode())<=255
            assert not dest.startswith(('lean/','tools/','.github/'))
            planned[dest]=content['tuple']
        routes.append({'content_id':content['content_id'],'tuple':content['tuple'],'destination':dest,'desired_subject_path':desired,'family':family,'kind':kind,'placement':placement,'selected_context':chosen,'all_selected_contexts':contexts,'all_current_aliases':aliases,'original_path_spellings':content['original_path_spellings'],'original_versions':content['original_versions'],'present_in_frozen_target_endpoint':content['present_in_frozen_target_endpoint'],'original_base_beforeimage':content['original_base_beforeimage'],'source_qualification':source,'source_reading_status':reading,'cap_original_selection':cap,'cap_source_qualification':cap_review.get(sha),'original_filename_program_candidates':[p for p in content['original_path_spellings'] if p.lower().endswith(('.js','.mjs','.cjs','.py','.sh'))],'current_native_credit':False,'owner_profile_selected':False})
    assert len(planned)==1866 and len(routes)-len(planned)==51
    assert len({typed(r['tuple']) for r in routes})==len(routes)
    for path in planned:
        parts=path.split('/')[:-1]
        assert all('/'.join(parts[:i]) not in current and '/'.join(parts[:i]) not in planned for i in range(1,len(parts)+1))
    counts={'groups':len(groups),'contents':len(routes),'new_original_contents':len(planned),'new_original_bytes':sum(t['bytes'] for t in planned.values()),'exact_existing_alias_contents':51,'original_versions':sum(len(r['original_versions']) for r in routes),'original_occurrences':sum(len(v['occurrences']) for r in routes for v in r['original_versions']),'source_families':len(set(r['family'] for r in routes)),'inactive_lean_contents':sum(r['kind'] in ('INACTIVE_ORIGINAL_LEAN','INACTIVE_IMPORTED_TYPE_AUDIT') for r in routes),'original_program_contents_unrun':sum(r['kind']=='ORIGINAL_PROGRAM_CONTEXT_UNRUN' for r in routes),'frozen_absent_before':4313,'frozen_absent_after':2447}
    result={'schema':'p196.tail624.terminal-phase2.routes.v1','status':'SOURCE_QUALIFIED_LITERAL_PRESERVATION_PROPOSAL','base_composition':base,'interval':previous['interval'],'closed_original_comparison':pin(raw),'prior_motif_routes':pin((P.parent/'motif-phase1/ROUTES.json').read_bytes()),'source_qualification':pin(qraw),'Root_cap_source_qualification':cap_review_pin,'selected_content_ids':sorted(selected),'routes':routes,'counts':counts,'limits':{'mathematical_execution':False,'native_acceptance':False,'origin_profile_selection':False,'actual_physical_installation':False,'later_main_coverage':False}}
    return result,current


if __name__=='__main__':
    result,_=construct();raw=encode(result);(P/'ROUTES.json').write_bytes(raw)
    print(json.dumps({'identity':pin(raw),'counts':result['counts'],'status':result['status']},indent=2))
