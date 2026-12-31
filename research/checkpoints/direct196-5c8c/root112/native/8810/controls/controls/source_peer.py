"""Bind original complete peers plus a separate exact namespace-repair delta."""
from pathlib import Path,PurePosixPath
import copy,hashlib,json,re,types
OLDROOT='/workspace/library-files/p196-research-scratch-5c8c105226cc/root110-six-continuations-native-v1'
def normal(x):return {k:x[k] for k in ('bytes','sha256','git_blob')}
def verify_source_peers(C,W,exact,need):
 W=Path(W);d=C['namespace_retry'];O=Path(d['original_context'])
 need(str(O)==OLDROOT and not O.is_symlink(),'immutable original six-target context')
 def read(p):
  rel=PurePosixPath(p['relative_path']);need(not rel.is_absolute() and '..' not in rel.parts,'owned namespace-review path')
  f=W/rel;need(f.is_file() and not f.is_symlink(),'owned namespace-review file');b=f.read_bytes();exact(b,p);return b
 ref=json.loads(read(d['original_reference']));need(ref['root']==str(O) and ref['old_context_is_unchanged'],'explicit original context qualification')
 original_manifest=(O/'controls/manifest.json').read_bytes();exact(original_manifest,ref['manifest'])
 need(ref['manifest']['git_blob']=='6c8165d25fa2d011465d1b2c206baed66225422c','exact original frozen manifest')
 m=json.loads(original_manifest);need(ref['files']==m['files'] and len(ref['files'])==155,'complete original155 frozen inputs')
 for p in ref['files']:
  f=O/p['relative_path'];need(f.is_file() and not f.is_symlink(),'original frozen file');exact(f.read_bytes(),p)
 cb=(O/'controls/config.json').read_bytes();exact(cb,ref['original_config']);old=json.loads(cb)
 exact((O/'input/providers.json').read_bytes(),ref['original_provider_inventory'])
 need((W/'input/providers.json').read_bytes()==(O/'input/providers.json').read_bytes(),'all127 provider inventory bytes literal')
 need(len(C['targets'])==len(old['targets'])==6 and C['targets'][1:]==old['targets'][1:],'other five complete target records literal')
 for a,b in zip(old['targets'][1:],C['targets'][1:]):
  for k in ('source','audit'):need((O/a[k+'_path']).read_bytes()==(W/b[k+'_path']).read_bytes(),'other five complete '+k+' bodies literal')
 for k in ('limits','runtime','runtime_paths','allowed_axioms','historical_boundaries','fixed_order','fixed_graph_count','full_theorem_assertions','definition_signatures','definition_body_assertions','axiom_endpoint_count'):
  need(C[k]==old[k],'original six-target contract '+k)
 # Inherit the exact historical mathematical peer on its actual original bytes.
 helper=(O/'controls/source_peer.py').read_bytes();exact(helper,ref['original_source_peer'])
 for name in ('source_peer_four.py','source_peer_late_early.py'):
  need((W/'controls'/name).read_bytes()==(O/'controls'/name).read_bytes(),'literal original peer helper '+name)
 inherited=types.ModuleType('p196_original_six_source_peer');inherited.__file__=str(O/'controls/source_peer.py')
 exec(compile(helper,inherited.__file__,'exec'),inherited.__dict__)
 inherited.verify_source_peers(old,O,exact,need)
 mp=json.loads(read(d['delta_map']));need(d['delta_map']['git_blob']=='a4f8031b0c7fb8bb69f46f2e4f12b1ac6ffd8922','completed independent namespace delta map')
 need(mp['status']=='PASS_FOCUSED_SOURCE_API_DELTA_PENDING_ROOT_NATIVE' and (mp['passed'],mp['failed'],mp['assessment_count'])==(38,0,6) and mp['native_actions']==0,'completed38/0 six-assessment delta')
 root=W/'peers/namespace_delta'
 for rel,p in mp['files'].items():
  f=root/rel;need(f.is_file() and not f.is_symlink(),'complete independent delta input');exact(f.read_bytes(),p)
 rb=read(d['delta_report']);need(rb==(root/'review.json').read_bytes(),'same whole delta report')
 report=json.loads(rb)
 need(report['reviewer']=='issue_frontier' and report['source_and_repair_author']=='Root' and report['passed']==38 and report['failed']==report['unresolved_findings']==0 and len(report['assessments'])==6,'distinct delta roles and no finding')
 need(len(report['checks'])==38 and all(x['pass'] is True for x in report['checks']) and report['candidate_edits']==report['native_actions']==report['accepted_proof_replays']==0,'actual complete delta records')
 need(d['historical_whole_peer']==mp['original_whole_peer']['git_blob']==report['original_whole_peer']['git_blob']=='77c08ddb3f99d45e9183e9d32c25c18199a7fa9f','original373 whole peer remains historical')
 t=C['targets'][0];ot=old['targets'][0];base=root/'references'
 src=(W/t['source_path']).read_bytes();aud=(W/t['audit_path']).read_bytes();osrc=(O/ot['source_path']).read_bytes();oaud=(O/ot['audit_path']).read_bytes()
 need(src==(base/'selected.source.lean').read_bytes() and aud==(base/'selected.audit.lean').read_bytes() and osrc==(base/'original.source.lean').read_bytes() and oaud==(base/'original.audit.lean').read_bytes(),'exact complete old and selected candidate bodies')
 for k,b in [('source',src),('audit',aud)]:exact(b,t[k]);exact(b,mp[k]);exact(b,report['selected_'+k])
 need(t['source']['git_blob']=='fc08f9bf778b00784eaafe8d9f12c18f48339d93' and t['audit']['git_blob']=='6662a00150b07e9a56c25a979046644ab8d9f034','only Root selected repaired source/audit')
 opening=b'open BFiveNineFiveFourteenReturn\n  (FiveNineFiveFourteenEarlierAt previous_five_nine_five_fourteen)\n'
 qual=b'_root_.Direct196Overflow.BFiveNineFiveFourteenReturn.'
 def forward(b,audit=False):
  need(b.count(opening)==1,'one original selective parent opening')
  b=b.replace(opening,b'',1).replace(b'(history : FiveNineFiveFourteenEarlierAt t n d)',b'(history : '+qual+b'FiveNineFiveFourteenEarlierAt t n d)',1)
  if not audit:b=b.replace(b'(previous_five_nine_five_fourteen t n d can head)',b'('+qual+b'previous_five_nine_five_fourteen t n d can head)',1)
  return b
 def inverse(b):return b.replace(qual,b'').replace(b'set_option autoImplicit false',opening+b'set_option autoImplicit false',1)
 need(forward(osrc)==src and inverse(src)==osrc and src.count(qual)==2,'exact whole source forward/inverse, only two intended API uses')
 need(forward(oaud,True)==aud and inverse(aud)==oaud and aud.count(qual)==1,'exact whole full3/predicate audit forward/inverse')
 cc,oc=copy.deepcopy(t),copy.deepcopy(ot)
 for x in (cc,oc):
  for k in ('source','audit','source_plan_path'):x.pop(k)
 need(cc==oc,'complete other first-target contract fields literal')
 sp=json.loads(read(d['source_plan']));op=json.loads((O/ot['source_plan_path']).read_bytes())
 need(read(d['source_plan'])==(base/'selected.plan.json').read_bytes() and d['source_plan']['relative_path']==t['source_plan_path'],'selected source plan exact')
 for k in ('source','audit'):need(normal(sp['target'][k])==normal(t[k]),'selected plan candidate pin')
 for x in (sp,op):x['target'].pop('source');x['target'].pop('audit')
 need(sp==op,'whole accepted/pending rows, graph and other plan fields unchanged')
 parent=(base/'parent.source.lean').read_bytes()
 need(parent==(W/'input/accepted59514/source.lean').read_bytes() and b'namespace Direct196Overflow.BFiveNineFiveFourteenReturn\n' in parent,'actual accepted parent defining namespace')
 need(re.search(rb'^def FiveNineFiveFourteenEarlierAt\b',parent,re.M) and re.search(rb'^theorem previous_five_nine_five_fourteen\b',parent,re.M),'both intended parent APIs public')
 capture=json.loads(read(d['original_failed_attempt']));need(capture['original_session']==80385 and capture['actual_actions']==1 and capture['passed_actions']==0 and capture['status']=='FAILED_PRESERVED','actual failed original action preserved')
 for rel,p in capture['files'].items():
  b=read(p);need(b==(O/'stage/attempts/BFiveNineFiveFourteenSelectedReturn/attempt01'/rel).read_bytes(),'original actual failed bytes unchanged')
 outcome=json.loads(read(capture['files']['outcome.json']));action=json.loads(read(capture['files']['strict-build.json']));log=read(capture['files']['strict-build.log'])
 need(outcome['status']=='FAILED_PRESERVED' and outcome['actions']==[action] and action['name']=='strict-build' and action['status']=='failed' and action['exit_code']==1 and action['wall_timeout'] is False,'actual failed strict action, no successful gate')
 need(hashlib.sha256(log).hexdigest()==action['log_sha256']=='2e086dd74deeec6f157a033c3cdecc26bf9f22dc83f50c9a5f3c76b943d2ca6b','whole actual namespace failure log')
 need(b'ambiguous identifier' in log and b'unknown identifier' in log and b'sorryAx' in log,'failed diagnostics remain failure evidence only')
 need(capture['later_targets']=={t['module']:'NOT_RUN' for t in old['targets'][1:]} and not capture['accepted_registry_exists'] and not capture['completion_exists'],'five later targets were not run; no old acceptance')
 need(not (O/'stage/accepted.json').exists() and not (O/'stage/completion.json').exists(),'failed original registry/completion remain absent')
 repair=json.loads(read(d['repair_record']));need(repair['original_session']==80385 and repair['mathematical_proof_changes'] is False and repair['distinct_repair_peer']=='IN_PROGRESS','original author record preserved as historical')
 need(d['provider_inventory_unchanged'] and d['other_five_targets_unchanged'] and d['original_stage_reused_as_acceptance'] is False,'explicit additive retry qualifications')
 return dict(status='ORIGINAL_SIX_PEERS_PLUS_NAMESPACE_DELTA_PASS',original_first_target_whole_peer=373,delta_checks=38,delta_assessments=6,unchanged_later_targets=5,native_actions=0)
