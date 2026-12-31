"""Bind the historical whole peer plus exact independently reviewed private alpha delta."""
import copy,json
from source_peer_original import verify_source_peers as verify_original_source_peers
def normal(p):return {k:p[k] for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
    sel=json.loads((W/'input/repair_selection.json').read_bytes())
    need(sel['schema']=='p196.1670.private-alpha-retry-selection.v1' and sel['status']=='SELECTED_REPAIR_WITH_COMPLETED_INDEPENDENT_DELTA_REVIEW_NATIVE_PENDING','fixed private repair selection differs')
    fields=('original_source','selected_source','unchanged_audit','repair','delta_peer_map','delta_peer_report','delta_peer_checker','original_outcome','original_log','original_action','original_config','original_manifest','original_runner','original_whole_peer_map','original_whole_peer_report','original_source_peer_helper')
    for k in fields:exact((W/sel[k]['relative_path']).read_bytes(),sel[k])
    need(sel['delta_peer_map']['git_blob']=='d43bc9ba12805df8d39ee5fe802d6ac11afe3b47' and sel['delta_peer_report']['git_blob']=='99d20e7a71b3831cbfe66bd8192f446c33c7f80d','completed delta peer differs')
    need(sel['original_source_peer_helper']['git_blob']=='55b32c4b91f6aba0abb8f482bd76700c79b881e8','original whole-peer helper changed')
    m=json.loads((W/sel['delta_peer_map']['relative_path']).read_bytes());r=json.loads((W/sel['delta_peer_report']['relative_path']).read_bytes())
    need(m['status']==r['status']=='PASS_EXACT_PRIVATE_ALPHA_DELTA_NATIVE_PENDING','delta peer status differs')
    need(m['reviewer']==r['reviewer']=='/root/lean_environment/retained169_scope_check' and m['delta_author']==r['delta_author']=='/root' and m['original_source_author']==r['original_source_author']=='/root/issue_frontier','independent delta roles differ')
    need(m['checks']==r['checks']==dict(passed=39,failed=0) and len(r['check_records'])==39 and all(e['passed'] is True for e in r['check_records']),'completed39 delta checks differ')
    need(m['scope_assessments']==len(r['scope_assessments'])==5 and all(e['status']=='NO_FINDING' for e in r['scope_assessments']) and m['unresolved_findings']==r['unresolved_findings']==[],'complete delta assessments or findings differ')
    need((m['full_theorems'],m['definition_signatures'],m['definition_body_equalities'],m['axiom_endpoints'])==(5,0,0,5),'full5/no-predicate delta scope differs')
    need(all(m[k]==r[k]==0 for k in ('native_actions','checker_actions','whole_source_peer_reruns','accepted_provider_rebuilds','accepted_provider_replays','source_edits','git_ref_mutations')),'delta source-only boundary differs')
    need(m['total_payloads']==len(m['payloads'])==12,'delta whole packet count differs')
    for e in m['payloads']:exact((W/'peers/private_alpha'/e['path']).read_bytes(),e)
    for a,b in [('original_source','original_source'),('selected_source','source'),('unchanged_audit','audit'),('repair','repair'),('original_outcome','original_failure'),('original_log','original_log'),('original_whole_peer_map','prior_whole_peer_map'),('original_whole_peer_report','prior_whole_peer_report')]:
        need(normal(sel[a])==normal(m[b])==normal(r[b]),'repair evidence identity join '+a)
    t=C['targets'][0];s=(W/t['source_path']).read_bytes();a=(W/t['audit_path']).read_bytes();old=(W/sel['original_source']['relative_path']).read_bytes()
    exact(s,sel['selected_source']);exact(a,sel['unchanged_audit'])
    need(normal(t['source'])==normal(sel['selected_source']) and normal(t['audit'])==normal(sel['unchanged_audit']),'selected target repair pins differ')
    before=r['delta']['old'].encode();after=r['delta']['new'].encode()
    need(before==b'    (C z : Nat) (hC : C<19) (hz : z<2)\n' and after==b'    (C z : Nat) (_hC : C<19) (hz : z<2)\n','fixed one-byte binder edit differs')
    need(old.count(before)==s.count(after)==1 and old.replace(before,after,1)==s and s.replace(after,before,1)==old and len(s)==len(old)+1,'complete alpha forward/inverse differs')
    oldC=copy.deepcopy(C);oldC['targets'][0]['source']=sel['original_source'];oldC['targets'][0]['source_path']=sel['original_source']['relative_path']
    need(C['control_author']=='/root/lean_environment' and C['original_control_author']=='/root/lean_environment/retained169_scope_check','retry/original control authorship differs')
    oldC['control_author']='/root/lean_environment/retained169_scope_check'
    verify_original_source_peers(oldC,W,exact,need)
    failure=json.loads((W/sel['original_outcome']['relative_path']).read_bytes());action=json.loads((W/sel['original_action']['relative_path']).read_bytes())
    need(failure['status']=='FAILED_PRESERVED' and failure['module']==t['module'] and len(failure['actions'])==1,'original failure status differs')
    f=failure['actions'][0];need(f['name']=='strict-build' and f['exit_code']==1 and f['status']=='failed' and f['wall_timeout'] is False,'original sole failed action differs')
    need(f==action and f['log_sha256']==sel['original_log']['sha256'] and '-DwarningAsError=true' in f['command'],'original failed action/log/warning policy differs')
    need(normal(failure['source'])==normal(sel['original_source']) and normal(failure['audit'])==normal(t['audit']),'original failed source/audit differs')
    for k,field in [('contract','original_config'),('control_manifest','original_manifest'),('runner','original_runner')]:need(normal(failure[k])==normal(sel[field]),'original failure control binding '+k)
    need(failure['runtime']==C['runtime'] and failure['input_closure']['git_blob']==C['closure']['combined_inventory']['git_blob'],'original runtime/provider scope differs')
    oldconfig=json.loads((W/sel['original_config']['relative_path']).read_bytes())
    need(oldconfig['limits']==C['limits'] and oldconfig['allowed_axioms']==C['allowed_axioms'] and oldconfig['historical_boundaries']==C['historical_boundaries'],'retry changes gate policy or historical qualifications')
    need(sel['original_whole_peer_rerun'] is False and sel['whole_source_review_credit']==sel['accepted_provider_rebuilds']==sel['accepted_provider_replays']==0 and sel['complete_public_source_audit_literal'] is True,'retry credit/replay boundary differs')
