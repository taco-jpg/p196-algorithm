"""Bind the completed independent whole621 review and exact pre-native repair."""
import json,re

def normal(row):
    return {k:row[k] for k in ('bytes','sha256','git_blob')}

def verify_source_peers(C,W,exact,need):
    root=W/'peers/independent'
    mp=json.loads((root/'path_map.json').read_bytes())
    for row in mp['files']:
        exact((root/row['relative_path']).read_bytes(),row)
    report=json.loads((root/'review.json').read_bytes())
    checks=json.loads((root/'checks.json').read_bytes())
    assessments=json.loads((root/'assessments.json').read_bytes())
    types=json.loads((root/'public_types.json').read_bytes())
    repair=json.loads((W/'input/source_packet/selected/repair.json').read_bytes())
    original=(W/'input/source_packet/original/BSixTwoOneObstruction.lean').read_bytes()
    source=(W/C['targets'][0]['source_path']).read_bytes()
    audit=(W/C['targets'][0]['audit_path']).read_bytes()
    need(mp['status']==report['status']=='PASS_SELECTED_SOURCE_ONLY_UNCOMPILED','selected whole peer status differs')
    need(mp['passed']==report['static_checks']['passed']==checks['passed']==961 and mp['failed']==report['static_checks']['failed']==checks['failed']==0,'complete executed source checks differ')
    need(checks['status']=='PASS_SOURCE_REVIEW_CHECKS' and checks['error'] is None and len(checks['checks'])==961 and all(x['passed'] for x in checks['checks']),'full executed check array differs')
    need(mp['assessment_count']==report['assessment_count']==len(assessments['assessments'])==24 and report['mathematical_assessments']==assessments['assessments'],'whole mathematical assessments differ')
    need(report['unresolved_findings']==[] and report['unresolved_findings_count']==mp['unresolved_findings']==0,'selected finding state differs')
    need(mp['original_findings_count']==report['original_findings_count']==2 and [x['id'] for x in report['resolved_findings']]==['API-1','DEF-2'],'original two findings lost')
    need(all(x['status']=='RESOLVED_BY_SELECTED_EXPLICIT_BRIDGE' for x in report['resolved_findings']),'pre-native finding resolution differs')
    need(report['candidate_author']==repair.get('candidate_author','/root')=='/root' and report['reviewer']=='/root/lean_environment','whole peer role differs')
    need(report['role_disclosure']==assessments['role_disclosure'] and report['role_disclosure']['reviewer_candidate_file_edits']==0,'historical donor disclosure differs')
    for key in ('native_actions','candidate_edits','accepted_provider_rebuilds','accepted_provider_replays','object_bytes_read'):
        need(report['limits_of_review'][key]==0,'source-only peer boundary differs')
    need(report['limits_of_review']['compiled_candidate'] is False and report['limits_of_review']['native_acceptance'] is False,'source review promoted to native')
    exact(source,report['source']);exact(audit,report['audit']);exact(original,report['original_source'])
    exact((W/'input/source_plan.selected.json').read_bytes(),report['selected_plan'])
    exact((W/'input/source_packet/original/dependency_plan.json').read_bytes(),report['original_plan'])
    exact((W/'input/source_packet/selected/repair.json').read_bytes(),report['pre_native_repair'])
    exact((root/'initial_findings.json').read_bytes(),report['original_findings'])
    need(normal(C['targets'][0]['source'])==normal(mp['source'])==normal(types['selected_source']) and normal(C['targets'][0]['audit'])==normal(mp['audit'])==normal(types['audit']),'selected source/audit peer bindings differ')
    forward=original.decode();inverse=source.decode()
    need(len(repair['exact_edits'])==2,'exact two repair terms differ')
    for edit in repair['exact_edits']:
        need(forward.count(edit['before'])==1 and inverse.count(edit['after'])==1,'repair occurrence not unique')
        forward=forward.replace(edit['before'],edit['after'],1)
        inverse=inverse.replace(edit['after'],edit['before'],1)
    need(forward.encode()==source and inverse.encode()==original and len(source)-len(original)==63,'whole63-byte repair inverse differs')
    need((W/'input/source_packet/original/BSixTwoOneObstruction.full4.audit.lean').read_bytes()==audit,'original full4 audit changed')
    def norm(s):return re.sub(r'\s+','',s)
    examples=re.findall(r'(?ms)^example\s+(.*?)\s*:=\s*\n\s*(BSixTwoOneObstruction\.\w+[^\n]*)',audit.decode())
    need(len(types['types'])==len(report['public_types'])==len(examples)==4 and types['types']==report['public_types'],'full4 type record incomplete')
    for row,(audtype,call),endpoint in zip(types['types'],examples,C['targets'][0]['theorem_endpoints']):
        local=endpoint.rsplit('.',1)[1]
        pattern=r'(?ms)^theorem '+re.escape(local)+r'\b(.*?)\s*:='
        old=re.search(pattern,original.decode());new=re.search(pattern,source.decode())
        need(old is not None and new is not None and old.group(1)==new.group(1),'whole public header changed')
        need(row['name']==endpoint and norm(new.group(1))==norm(row['complete_type'])==norm(audtype) and call==row['audit_call'],'complete function assertion differs')
    need((report['full_theorem_assertions'],report['definition_signatures'],report['definition_body_assertions'],report['axiom_endpoint_count'])==(4,0,0,4),'whole peer full4/no-predicate scope differs')
    need(report['provider_count']==124 and report['graph_count']==125 and report['actual_import_edges']==193 and report['original_authority_source_object_import_joins']==124 and report['original_authority_whole_metadata_row_equal']==0,'complete124 authority qualification differs')
