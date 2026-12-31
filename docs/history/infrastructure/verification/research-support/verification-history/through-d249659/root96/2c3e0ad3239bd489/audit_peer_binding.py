"""Bind the completed independent40-check audit delta, preserving the old missed issue."""
import copy,json
def ident(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def verify_audit_peer(C,W,exact,need):
 d=W/'peers/delta';m=json.loads((d/'path_map.json').read_bytes());r=json.loads((d/'review.json').read_bytes())
 need(C['peer_map']['git_blob']=='0d8eb595ff0d0f513743d5af1b6360b7050218b9','completed peer map differs')
 exact((d/'path_map.json').read_bytes(),C['peer_map']);exact((d/'review.json').read_bytes(),m['report'])
 need(m['status']==r['status']=='INDEPENDENT_AUDIT_DELTA_PASS_FOURTH_GATE_PENDING','narrow delta review incomplete')
 need(m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check' and m['candidate_author']==m['repair_author']==r['candidate_author']==r['repair_author']=='/root','independent author/reviewer roles differ')
 need(m['independent_review'] is r['independent_review'] is True,'delta reviewer independence differs')
 need(m['checks']==r['checks']==dict(passed=40,failed=0) and len(r['records'])==40 and all(x['passed'] is True for x in r['records']),'completed narrow checks differ')
 need(m['unresolved_findings']==r['unresolved_findings']==[] and m['assessment_count']==6,'narrow findings or assessment count differ')
 need(m['payload_count']==m['whole_payload_readbacks']==len(m['payloads'])==18,'complete18 peer bodies differ')
 for e in m['payloads']:exact((d/e['path']).read_bytes(),e)
 a=json.loads((d/'scope_assessments.json').read_bytes());need(a['count']==len(a['assessments'])==6 and a['independent'] is True,'six completed scope assessments differ')
 for k,field in [('source','source'),('original_audit','original_audit'),('selected_audit','selected_audit')]:
  need(ident(C[k])==ident(m[field])==ident(r[field]),'exact reviewed '+k+' differs')
 need(ident(C['object'])==ident(m['compiled_object'])==ident(r['compiled_object']),'compiled object identity differs')
 need(ident(C['original_outcome'])==ident(m['original_outcome']) and ident(C['repair'])==ident(m['repair']),'measured failure/repair join differs')
 need(m['exact_deletion_bytes']==r['deletion']['bytes']==153 and r['deletion']['forward_inverse_exact'] is True,'audit-only deletion scope differs')
 need(all(m[k] is False for k in ('source_changed','predicate_fields_changed','theorem_types_changed','endpoints_changed','providers_changed')),'repair changed a mathematical contract')
 need((m['full_theorem_assertions'],m['definition_signatures'],m['definition_body_assertions'],m['axiom_endpoints'])==(2,1,1,3),'full2/predicate scope differs')
 need((m['provider_count'],m['p196_node_count'])==(127,128),'provider graph changed')
 oldplan=json.loads((d/'input/plan_original.json').read_bytes());newplan=json.loads((d/'input/plan_selected.json').read_bytes())
 inverse=copy.deepcopy(newplan);inverse['target']['audit']=oldplan['target']['audit'];need(inverse==oldplan,'selected plan changes beyond audit identity')
 need(m['original_whole_peer_missed_audit_parser_issue'] is True and bool(r['original_whole_peer']['missed_parser_issue']),'original parser finding omitted')
 correction=json.loads((W/C['original_peer_correction']['relative_path']).read_bytes());exact((W/C['original_peer_correction']['relative_path']).read_bytes(),C['original_peer_correction'])
 need(correction['original_review_unchanged'] is True and correction['full_module_acceptance_before_new_audit'] is False,'old source peer or failed gate relabeled')
 need([x['status'] for x in r['preserved_actions']]==['passed','passed','passed','failed'] and m['selected_fourth_gate']=='PENDING_ACTUAL_RECEIPT','original three-pass/fourth-failure boundary changed')
 for k in ('native_actions','target_context_mutations','candidate_edits','accepted_provider_rebuilds','accepted_provider_replays'):
  need(m[k]==r[k]==0,'delta peer performed target or proof work')
