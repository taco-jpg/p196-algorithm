from pathlib import Path
import ast, difflib, hashlib, importlib.util, json, re
ROOT=Path('/workspace/scratch/ab208c869d0b')
B=ROOT/'research_cache/future_eighth_repair';OUT=Path(__file__).resolve().parent
checks=[]
def pin(x):
 b=x.encode() if isinstance(x,str) else x
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def ck(n,v):
 checks.append({'name':n,'passed':bool(v)})
 assert v,n
def headers(s):
 ans={}
 for m in re.finditer(r'^(?:private )?theorem\s+(\w+)\b',s,re.M):
  end=s.index(':= by',m.end());ans[m.group(1)]=s[m.start():end]
 return ans
old=(B/'ElevenSixFourteenFutureEighthCuts.original.lean.txt').read_text();new=(B/'ElevenSixFourteenFutureEighthCuts.r1.lean.txt').read_text();audit=(B/'ImportedAudit.lean.txt').read_text();log=(B/'ORIGINAL_COMPILE.log').read_text()
owner=json.loads((OUT/'OWNER_AND_CUSTODY_READBACK.json').read_text())
ck('original exact immutable source',pin(old)=={'bytes':7456,'sha256':'79b2e5668e9b630f2c2dd14cc8a96a60ea5b8cf9c64acd80081f7cb4f49de35e','git_blob':'d887cf449f79269a90fa591f712c111405dd53d6'})
for name,raw in [('ElevenSixFourteenFutureEighthCuts.r1.lean.txt',new),('ImportedAudit.lean.txt',audit),('STATIC_REPAIR.json',(B/'STATIC_REPAIR.json').read_text())]:
 ck('direct immutable owner raw identity '+name,pin(raw)==owner['files'][name])
ledgerraw=(ROOT/'research_cache/frozen17_r3_controller/recovery/ORIGINAL_R2_LEDGER.json').read_text();ledger=json.loads(ledgerraw)
failraw=(ROOT/'research_cache/frozen17_r3_controller/recovery/FAILED_TARGET_FULL11.json').read_text();failure=json.loads(failraw)
ck('exact genuine batch prefix ledger',pin(ledgerraw)==owner['ledger'])
ck('exact failed target full11 bundle',pin(failraw)==owner['failed_full11'])
ck('all eleven originals preserved',len(failure['files'])==11 and set(failure['files'])==set(failure['failed_full11']))
for n,row in failure['files'].items():
 ck('original raw custody '+n,pin(row['content'])=={k:row[k] for k in ['bytes','sha256','git_blob']})
prefix='modules/01-ElevenSixFourteenFutureEighthCuts/'
ck('observed failed source is exact original',failure['files']['actual-files/P196/Direct196Nongrowth/ElevenSixFourteenFutureEighthCuts.lean']['content']==old)
ck('observed full2 audit is unchanged',failure['files'][prefix+'ImportedAudit.lean']['content']==audit)
ck('observed compile log unchanged',failure['files'][prefix+'evidence/compile.log']['content']==log)
diags=re.findall(r'\.lean:(\d+):(\d+): error: (.+)',log)
ck('exact four observed failure positions',diags==[('71','35','omega could not prove the goal:'),('133','6','omega could not prove the goal:'),('137','6','omega could not prove the goal:'),('160','39','omega could not prove the goal:')])
ck('genuine original target remains unaccepted',ledger['failed_target']['accepted_module_credit']==0 and ledger['failed_target']['stage']=='compile' and not ledger['failed_target']['object_published'] and not ledger['failed_target']['later_stages_executed'])
edits=[
 {'site':'generic small coefficient remainder normalization','old':'    · have htSmall : T i ≤ 8 := by omega\n','new':'    · have hLowBound : u i + carry u i < 10 := by omega\n      have hBackBound : u i + carry u (L-(i+1)) < 10 := by omega\n      rw [Nat.mod_eq_of_lt hLowBound, Nat.mod_eq_of_lt hBackBound] at uEmit\n      have htSmall : T i ≤ 8 := by omega\n'},
 {'site':'same actual Q5 equals16 alias','old':'      change carry R (L-7) = 0 at hRB7\n      omega\n','new':'      change carry R (L-7) = 0 at hRB7\n      change Q 5 = 16 at h16\n      omega\n'},
 {'site':'same actual Q5 equals17 alias','old':'      change carry R (L-7) = 1 at hRB7\n      omega\n','new':'      change carry R (L-7) = 1 at hRB7\n      change Q 5 = 17 at h17\n      omega\n'},
 {'site':'exact final R reflected carry transitivity','old':'  exact ⟨hL11,hu7,hT7,hR7,hUB8,hTB8,by omega,hUL8,hTL8⟩\n','new':'  exact ⟨hL11,hu7,hT7,hR7,hUB8,hTB8,hRBEq.symm.trans hRB7,hUL8,hTL8⟩\n'}]
x=old
for e in edits:
 ck('unique original edit '+e['site'],x.count(e['old'])==1)
 x=x.replace(e['old'],e['new'],1)
ck('four exact replacements reproduce complete repair',x==new)
y=new
for e in reversed(edits):
 ck('unique repaired edit '+e['site'],y.count(e['new'])==1)
 y=y.replace(e['new'],e['old'],1)
ck('inverse delta reproduces all original bytes',y==old)
diff=''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original',tofile='r1'))
ck('recorded complete source diff exact',diff==(B/'SOURCE.diff').read_text())
oh=headers(old);nh=headers(new)
ck('same three private and public declaration names',list(oh)==list(nh)==['back_equation','physical_reflected_nine_transport','actual196_future_eighth_cuts'])
for n in oh:ck('complete unchanged declaration '+n,oh[n]==nh[n])
ck('private back equation proof byte-identical',old.split('theorem physical_reflected_nine_transport',1)[0]==new.split('theorem physical_reflected_nine_transport',1)[0])
ck('all import namespace open and option lines unchanged',re.findall(r'^(?:import|namespace|open|set_option|end) .*$',old,re.M)==re.findall(r'^(?:import|namespace|open|set_option|end) .*$',new,re.M))
baseline=json.loads((ROOT/'research_cache/frozen18_r2_controller/READY_PACKET.json').read_text());bi=json.loads(baseline['files']['input.json']);row=bi['modules'][1]
ck('original batch index1 unchanged source and audit',baseline['files'][row['source']['path']]==old and baseline['files'][row['audit_path']]==audit)
ck('full2 source imports preserved',row['imports']==re.findall(r'^import (.*)$',new,re.M))
ck('two expected full endpoint names unchanged',row['endpoints']==['P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts.'+n for n in list(nh)[1:]])
ck('batched audit enum preserved',row['audit_layout']=='batched')
ck('native full2 audit renderer exact',audit==row['audit_header']+'\n'.join(row['type_examples'])+'\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints']))
ck('canonical full2 audit renderer exact',audit==row['audit_header']+'\n\n'.join(e.rstrip() for e in row['type_examples'])+'\n\n'+''.join('#print axioms '+n+'\n' for n in row['endpoints']))
for n,example in zip(list(nh)[1:],row['type_examples']):
 source_type=nh[n].split('theorem '+n,1)[1].strip()
 example_type=example.removeprefix('example\n').split(':=\n',1)[0].strip()
 ck('full imported type exactly matches '+n,source_type==example_type)
guard_raw=baseline['files']['lean_source.py'];guard_ast=ast.parse(guard_raw)
ck('lexical guard has only regex import',all(isinstance(n,ast.Import) and [a.name for a in n.names]==['re'] for n in guard_ast.body if isinstance(n,(ast.Import,ast.ImportFrom))))
(OUT/'lexical_guard.py').write_text(guard_raw)
spec=importlib.util.spec_from_file_location('future_eighth_review_lexical',OUT/'lexical_guard.py');guard=importlib.util.module_from_spec(spec);spec.loader.exec_module(guard)
for n,text in [('original',old),('repair',new),('audit',audit)]:
 ck('unchanged lexical guard passes '+n,not list(guard.banned_matches(guard.strip(text))) and not list(guard.meta_matches(guard.strip(text))))
ck('no weakened runtime or checking options','set_option linter' not in new and 'native_decide' not in new and 'set_option debug' not in new)
diag=json.loads((B/'R1_DIAGNOSTIC_RESULT.json').read_text())
ck('owner diagnostic source audit bindings',diag['source_sha256']==pin(new)['sha256'] and diag['audit_sha256']==pin(audit)['sha256'])
ck('owner distinguishes incomplete full runtime manifest',diag['runtime_full_manifest_verified'] is False)
ck('owner diagnostic preserves caps and no old native',diag['memory_bytes']==8589934592 and diag['cpu_seconds']==1200 and diag['wall_seconds']==1200 and diag['threads']==1 and diag['warning_as_error'] is True and diag['old_compilations']==diag['old_replays']==0)
ck('owner diagnostic three same-object stages',[(r['stage'],r['exit_code']) for r in diag['records']]==[('compile',0),('replay',0),('audit',0)] and len({r['object_sha256'] for r in diag['records']})==1)
for record in diag['records']:
 rr=(B/('r1-'+record['stage']+'.log')).read_bytes()
 ck('owner diagnostic raw log '+record['stage'],len(rr)==record['log_bytes'] and hashlib.sha256(rr).hexdigest()==record['log_sha256'])
ck('diagnostic audit only standard printed axioms','sorryAx' not in (B/'r1-audit.log').read_text() and 'propext' in (B/'r1-audit.log').read_text() and 'Quot.sound' in (B/'r1-audit.log').read_text())
accepted=ledger['accepted_imports'][0]
ck('accepted prefix is original index0 IncomingEleventh',accepted['module']=='P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh' and accepted['original_batch_index']==0)
ck('accepted prefix retains original18 context',accepted['original_expected_module_count']==18 and accepted['original_batch_status']=='FAILED' and len(accepted['original_module_order'])==18)
findings=[
 'All three declaration signatures, including both public complete types, are byte-identical. The public actual orbit, clock, palindrome and admissibility premises are unchanged.',
 'In the small branch U_i<=3, the supplied low carry is one, so the low sum is at most four and strictly below ten.',
 'The actual next reflected U carry is bounded by one from admissibility, so the second U sum is also at most four and strictly below ten.',
 'Nat.mod_eq_of_lt therefore removes exactly the two remainders in the existing actual U emission equation; no new inequality is assumed.',
 'The normalized emission gives T_i=2*U_i+1+U_back_next<=8. The retained T reflected quotient is one while T_back_next<=1, which would require T_i+T_back_next>=10; this is the original intended contradiction.',
 'The large branch is still the given U_i=9 alternative. All following unchanged actual carry, T/R coefficient and next-low conclusions retain the same rows and indices.',
 'The two actual Q branch changes are definitional alias normalizations of the existing Q5=16 and Q5=17 hypotheses, not new branch assumptions.',
 'After normalization the existing R-back7 values zero and one agree with Nat subtraction Q5-16 in their respective unchanged branches.',
 'The final proof term reverses carry_R(L-7)=carry_R(L-8), then composes with carry_R(L-7)=Q5-16 to give the exact required carry_R(L-8)=Q5-16.',
 'The generic lemma still uses only U/T terminal nongrowth; admissibility of T and R is transported by the unchanged nextWidth identities, with no new R-terminal premise.',
 'The complete full2 audit is the exact original failed-batch audit and both native/canonical renderers match. Only the four recorded proof locations change; inverse substitution reconstructs the complete original source.',
 'The genuine failed Eighth original remains accepted0. The separately accepted original IncomingEleventh prefix preserves its failed18/full26/old35 batch context and must be restored without execution. Root local repaired-stage successes remain explicitly diagnostic because the complete local runtime manifest was not verified.'
]
activity={'canonical_native_executions':0,'diagnostic_compiler_processes':0,'checker_executions':0,'old_native_executions':0,'generated_controller_executions':0,'ref_mutations':0,'original_receipt_reintakes':0,'inverse_orbit_queries':0,'canonical_acceptance_claim':False}
report={'schema':'p196-support-future-eighth-r1-independent-repair-review-v1','status':'PASS_EXACT_FOUR_SITE_PROOF_REPAIR_FULL2_API',
 'reviewer':'support_witness_lean','source_owner':owner['source_owner'],'source_directory':owner['source_directory'],
 'source':pin(new),'original_source':pin(old),'audit':pin(audit),'diff':pin(diff),'lexical_guard':pin(guard_raw),
 'source_changes_requested':False,'check_count':len(checks),'checks':checks,'mathematical_finding_count':len(findings),'mathematical_findings':findings,
 'exact_reversible_edits':edits,'all_three_complete_declarations':nh,'original_compile_diagnostics':diags,'original_compile_log':log,
 'genuine_failure_custody':{'owner':owner['custody_owner'],'ledger':pin(ledgerraw),'failed_full11':pin(failraw),'carrier':ledger['actual_acceptance']['carrier'],'run':ledger['actual_acceptance']['workflow_run'],'failed_target':ledger['failed_target']},
 'complete_audit':audit,'original_type_examples':row['type_examples'],'independent_owner_readback':owner,
 'owner_local_diagnostic_only':diag,'r3_controller_note':'Final source set remains held until Root finishes diagnostics and independent reviews of the following sixteen sources. Restore accepted index0 with original18/full26/old35 context; no prefix rerun.',**activity}
out=json.dumps(report,ensure_ascii=False,indent=2)+'\n';(OUT/'support_source_repair_review.json').write_text(out)
result={'status':report['status'],'checks':len(checks),'findings':len(findings),'review':pin(out),'program':pin(Path(__file__).read_bytes())}
(OUT/'STATIC_RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
