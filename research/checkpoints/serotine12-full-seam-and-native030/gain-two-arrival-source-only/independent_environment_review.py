from pathlib import Path
import hashlib,json,re,sys
ROOT=Path('/workspace/scratch/a43c7950c7f3');HERE=Path(__file__).resolve().parent;LEAN=ROOT/'lean-work/lean';checks=[]
sys.dont_write_bytecode=True;sys.path.insert(0,str(ROOT/'eighteen-charged-stage/tools'))
from lean_source import imports,strip

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def check(name,ok):
 checks.append({'check':name,'passed':bool(ok)})
 if not ok:raise AssertionError(name)
manifest=json.loads((HERE/'manifest.json').read_text());check('frozen_manifest',sha(HERE/'manifest.json')=='71394d5532958ed02696cccc373923123df97188de64bcedc9afa9896775420a')
four=ROOT/'lean-work/evidence/MiddleArrival/source-only/manifest.json';check('earlier_four_module_manifest_unchanged',sha(four)==manifest['reviewed_four_module_packet_unchanged'])
overlay={};source_hashes={};signatures={}
for entry in json.loads(four.read_text())['modules']+manifest['modules']:
 mod=entry['module'];src=ROOT/entry['source'];snap=ROOT/entry['snapshot']
 check(mod+' source_hash',sha(src)==entry['sha256']);check(mod+' snapshot_bytes',snap.read_bytes()==src.read_bytes())
 check(mod+' source_size',src.stat().st_size==entry['bytes']);overlay[mod]=src;source_hashes[mod]=entry['sha256']
for entry in manifest['modules']:
 text=overlay[entry['module']].read_text();code=strip(text)
 check(entry['module']+' imports',imports(code)==entry['imports'])
 check(entry['module']+' no_unchecked_features',not re.search(r'\b(sorry|admit|native_decide|unsafe)\b|(?m:^\s*(axiom|#eval|#reduce)\b)',code))
 check(entry['module']+' auto_implicit_off','set_option autoImplicit false' in code)
 check(entry['module']+' asynchronous_elaboration_off','set_option Elab.async false' in code)
 for ep in entry['endpoints']:
  name=ep.rsplit('.',1)[1];m=re.search(r'(?ms)^theorem '+re.escape(name)+r'\b(.*?)\s*:=\s*by',code)
  check(ep+' theorem_exists',m is not None);signatures[ep]='theorem '+name+m.group(1)
  check(ep+' imported_audit_requested','#print axioms '+name in code)
reg=json.loads((HERE/'registry-fragment.json').read_text());check('one_registry_project',len(reg)==1);project=next(iter(reg.values()))
check('registry_target_modules',set(project['modules'])=={e['module'] for e in manifest['modules']})
expected={ep:e['module'] for e in manifest['modules'] for ep in e['endpoints']};check('six_unique_endpoints',len(expected)==6)
check('registry_exact_endpoint_mapping',project['endpoint_modules']==expected and set(project['endpoints'])==set(expected))
bounds=overlay[manifest['modules'][0]['module']].read_text();classifier=overlay[manifest['modules'][1]['module']].read_text()
for owner,decl in [('EvenEntryRange','even_accept_window'),('EvenEntryRange','retained_pair_unique'),('EvenEntryPhysical','previous_even_data')]:
 reference='`P196.NeutralNineBoundaryClock.PredecessorTrace.'+owner
 exact_name='`NeutralNineBoundaryClock.MaximalArrival.'+decl
 check('private_binding_'+decl,reference in bounds and exact_name in bounds)
 dep=overlay['P196.NeutralNineBoundaryClock.PredecessorTrace.'+owner].read_text();check('private_declaration_'+decl,'private theorem '+decl in dep)
for fragment in ['even_prefix_zero_raw F d (r+2)','even_prefix_one_raw F d (r+2)','reuse_pair_unique B (f.targetLeft++D)','hRs.1 hRs.2.1.symm hGainActual hRetained']:
 check('same_geometry_'+fragment,fragment in bounds+classifier)
for fragment in ['(hPin : PinnedPredecessor ((t+1)%228) z q)','(hGain : s.run+move t+2=z.run)','q.previous=some w ∧ GainTwoArrival s.carry z.defect w','(hC : ∀ u, u<228 → u%2=1 →','actual_pinned P hw hL hC ((t+1)%228)','(Nat.mod_lt _ (by decide)) z q hRealQ','simpa only [PinnedPredecessor,hq] using hPin']:
 check('physical_interface_'+fragment,fragment in classifier)
check('clock_hypothesis_confined_to_explicit_wrapper','(hC :' not in classifier.split('theorem actual_two_gain_arrival_rule_of_clock')[0])
check('retained_range_zero','b-10≤a ∧ a≤b' in bounds)
check('retained_range_one','b≤a ∧ a≤b+10' in bounds)
check('classifier_carry_zero','(c=0 ∧ (x=4 ∨ (x=6 ∧ 7≤w) ∨ (x=7 ∧ w=2)))' in classifier)
check('classifier_carry_one','(c=1 ∧ ((x=11 ∧ w=16) ∨ (x=12 ∧ w≤11) ∨ x=14))' in classifier)
# Traverse imports only. No evaluation of Lean terms or arithmetic transition systems.
todo=[e['module'] for e in manifest['modules']];closure={}
while todo:
 mod=todo.pop()
 if mod in closure:continue
 path=overlay.get(mod,LEAN/Path(*mod.split('.')).with_suffix('.lean'));check('import_source_exists_'+mod,path.is_file())
 deps=imports(strip(path.read_text()));closure[mod]={'path':str(path),'sha256':sha(path),'imports':deps}
 todo.extend(x for x in deps if x.startswith('P196.'))
(HERE/'independent-environment-source-closure.json').write_text(json.dumps(dict(sorted(closure.items())),indent=2)+'\n')
record={'status':'PASS_SOURCE_SEMANTICS_AND_STATIC_BINDINGS_ONLY_NOT_LEAN_ACCEPTANCE','manifest_sha256':sha(HERE/'manifest.json'),'review_script_sha256':sha(Path(__file__)),'new_modules':2,'new_endpoints':6,'closure_count':len(closure),'source_hashes':source_hashes,'public_signatures':signatures,'checks_passed':len(checks),'checks_failed':0,'checks':checks,'native_invocations':0,'checker_invocations':0,'trajectory_or_census_evaluations':0,'scope_or_source_mutations':0,'pending_prerequisites':'Earlier four-module packet and frozen five-module030 chain require native acceptance; this review does not upgrade their status.','findings':['Exact private constant references reuse the original even-window geometry, final-pair cancellation, and actual previous-even extraction.','Zero-carry preceding output gives b-10<=a<=b; one-carry gives b<=a<=b+10, retaining the physical high digit bound v<=9.','Exact gain-two scalar result removes selected defects5/13; selected7 forces predecessor2 and selected11 forces16; middle6 has predecessor>=7 and middle12<=11.','The same actual P,t,s,z,p,q are consumed. The core rule retains explicit target pin; the of_clock wrapper derives it with the unchanged global hC hypothesis.','No statement about larger gains, cycle exclusion, or P196 resolution follows. Native elaboration and canonical replay/audit remain required.'],'P196':'UNRESOLVED'}
(HERE/'independent-environment-review.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:record[k] for k in ['status','new_modules','new_endpoints','closure_count','checks_passed','checks_failed','native_invocations','trajectory_or_census_evaluations']}))
accepted=json.loads((ROOT/'eighteen-charged-stage/research/checkpoints/serotine12-left20-literal-ci/inputs.json').read_text())['all_existing_accepted_sources_unchanged']
positive=ROOT/'lean-work/evidence/positive_predecessor_intake';pi=json.loads((positive/'intake.json').read_text());pr=json.loads((positive/'verification.json').read_text());pw=json.loads((positive/'wrapper_receipt.json').read_text())
check('separate_positive_original_report_pass',pr['status']=='passed' and all(v['status']=='passed' for v in pr['phases'].values()))
check('separate_positive_wrapper_pass',pw['status']=='PASS');check('separate_positive_report_binding',sha(positive/'verification.json')==pi['original_verification_report_sha256'])
accepted[pi['module']]={'sha256':pi['source_sha256']};new={e['module'] for e in manifest['modules']};matched=[];pending=[]
for mod,entry in closure.items():
 if mod in accepted:check('accepted_source_hash_'+mod,entry['sha256']==accepted[mod]['sha256']);matched.append(mod)
 elif mod not in new:pending.append(mod)
check('accepted_import_count_120',len(matched)==120);check('pending_import_count_7',len(pending)==7)
record['accepted_source_bindings']={'accepted_import_count':120,'pending_import_count':7,'pending_imports':sorted(pending),'new_target_count':2,'positive_original_source_commit':pi['accepted_source_commit'],'positive_original_report_sha256':pi['original_verification_report_sha256'],'source_hash_mismatches':0}
record['checks_passed']=len(checks);record['checks']=checks;record['review_script_sha256']=sha(Path(__file__))
(HERE/'independent-environment-review.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'final_status':record['status'],'checks_passed':len(checks),'checks_failed':0,'accepted_imports':120,'pending_prerequisites':7,'new_targets':2,'native_invocations':0}))
