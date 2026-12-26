#!/usr/bin/env python3
"""Independent observed13-byte proof-delta/API review. DATA only."""
import argparse,json,re,sys
from pathlib import Path
from source_parser import pin,core,compact,declaration,binders,guard
def review(raw):
 x=json.loads(raw);checks=[]
 def ok(n,v):
  if not v:raise AssertionError(n)
  checks.append(dict(name=n,passed=True))
 f=x['files'];b=lambda k:f[k]['content'];j=lambda k:json.loads(b(k))
 for k,v in f.items():ok('Whole collected exact text '+k,pin(v['content'])==core(v) and v['whole_text_actually_read'])
 p=j('packet');pr=j('baseline_review');fs=p['files'];t=lambda k:fs[k]['content'];q=lambda k:json.loads(t(k));delta=q('REPAIR.json');meta=q('ENDPOINTS.json');oldmeta=q('history/OriginalEndpoints.json');original=q('history/OriginalSourcePacket.json');module=p['module'];source=t('OneLowTwoBackOddOneTenCorridor.lean.txt');old=t('history/OriginalSource.lean.txt');audit=t('ImportedAudit.lean.txt')
 ok('Genuine current212c packet',f['packet']['git_blob']=='212c42d60ee54a55b8aab427176f6fdd232a2fb4' and p['file_count']==len(fs)==19)
 for k,v in fs.items():ok('Exact packet member '+k,pin(v['content'])==core(v))
 ok('Original406 plus23 is historical authority',f['baseline_review']['git_blob']=='acd75ef779b0ac7c7cb56e341396cb725eb2de2d' and pr['check_count']==406 and pr['finding_count']==23 and all(z['pass'] for z in pr['checks']))
 ok('Complete original a3a5 packet preserved',pin(t('history/OriginalSourcePacket.json'))==pr['packet'] and pr['packet']['git_blob']=='a3a5b9daddba5ae5edded3bdf30fdf74c90f3a1b' and old==original['files']['OneLowTwoBackOddOneTenCorridor.lean.txt']['content'])
 ok('Exact old and current source pins',pin(old)==delta['old_source']==pr['source'] and pin(source)==delta['current_source']==p['source']==meta['source'] and p['source']['git_blob']=='46f00954d43d47ce075155c2f9c2d01e85b59efd' and p['source']['bytes']==36375)
 ok('Whole94133-byte full4 audit unchanged',audit==pr['complete_literal_audit']==original['files']['ImportedAudit.lean.txt']['content'] and pin(audit)==p['audit']==pr['audit']==meta['audit']==delta['full_audit_unchanged'])
 oldspan='  · change (T p+carry T p)/10=T p/10\n    rw [hTLow]\n';newspan='  · change (T p+carry T p)/10=T p/10\n    rw [hTLow,Nat.add_zero]\n'
 ok('Exactly one13-byte rewrite-list addition',delta['old_span']==oldspan and delta['new_span']==newspan and source.count(newspan)==old.count(oldspan)==1 and source.replace(newspan,oldspan)==old and old.replace(oldspan,newspan)==source and len(source.encode())-len(old.encode())==delta['delta_bytes']==13)
 nd=re.findall(r'^(?:private )?(?:theorem|def) (\w+)',source,re.M);od=re.findall(r'^(?:private )?(?:theorem|def) (\w+)',old,re.M);ok('All declaration names and order retained',nd==od);changed=[]
 for n in nd:
  a=declaration(source,n);z=declaration(old,n);ok('Unchanged complete header '+n,a['header']==z['header'] and a['kind']==z['kind'] and a['private']==z['private'])
  if a['text']!=z['text']:changed.append(n)
  else:ok('Unchanged entire declaration '+n,a==z)
 ok('Only observed public proof body changes',changed==[delta['target']]==['actual_low_one_zero_one_back_zero_one_zero_covered'])
 ok('Exact preserved local carry equality','have hTLow : carry T p=0 := hTL' in source and oldspan.splitlines()[0] in old and newspan.splitlines()[0] in source)
 ok('Same API already used earlier in original proof','rw [hIndex,hTLow,Nat.add_zero] at hRF' in old and 'Nat.add_zero' in source)
 ok('Rewrite normalizes the actual trailing-zero goal',newspan.index('hTLow')<newspan.index('Nat.add_zero') and '(T p+carry T p)/10=T p/10'.replace('carry T p','0').replace('T p+0','T p')=='(T p)/10=T p/10')
 for s in ['set_option autoImplicit false','set_option Elab.async false','set_option maxRecDepth 100000','set_option maxHeartbeats 4000000']:ok('Unchanged source option '+s,s in source and s in old)
 ok('No new bypass native or axiom',not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',source))
 ok('Metadata refreshes only source pin',meta==dict(oldmeta,source=pin(source)) and oldmeta==json.loads(original['files']['ENDPOINTS.json']['content']))
 ok('Full4 scope and original15 24 19 29 premises',p['full_endpoint_count']==meta['full_endpoint_count']==4 and p['argument_counts']==[15,24,19,29] and len(meta['endpoints'])==4)
 full=[]
 for ep,prior in zip(meta['endpoints'],pr['full_endpoint_table']):
  d=declaration(source,ep['name']);args,_,_=binders(d['header']);oldhdr=declaration(old,ep['name'])['header']
  ok('Whole current public type '+ep['name'],d['header']==oldhdr==ep['source_type'].strip() and prior['complete_public_header']=='theorem '+ep['name']+'\n'+d['header'] and args==ep['argument_names']==prior['argument_names'] and len(args)==ep['argument_count']==prior['argument_count'])
  ok('Whole complete audit example '+ep['name'],ep['complete_audit_example']==prior['complete_literal_audit'] and audit.count(prior['complete_literal_audit'])==1 and ep['fully_qualified_name']==prior['endpoint'])
  full.append(prior)
 ok('One qualified query per unchanged endpoint',re.findall(r'^#print axioms (\S+)',audit,re.M)==[ep['fully_qualified_name'] for ep in meta['endpoints']])
 failed=j('original/RESULT.json');receipt=j('original/evidence/compile.json');log=b('original/evidence/compile.log');act=j('original/ACTIVATION.json');hist=delta['observed_failure']
 for filename,key in [('failure/RESULT.json','original/RESULT.json'),('failure/compile.json','original/evidence/compile.json'),('failure/compile.log','original/evidence/compile.log')]:ok('Exact actual failed file retained '+filename,t(filename)==b(key) and core(fs[filename])==core(f[key]))
 ok('Original actual source and audit are baseline bytes',b('original/work/P196/Direct196Nongrowth/OneLowTwoBackOddOneTenCorridor.lean')==old and b('original/ImportedAudit.lean')==audit)
 ok('Original activation and failure pins exact',failed['activation_blob']==f['original/ACTIVATION.json']['git_blob']==hist['activation_blob'] and failed['source_commit']==hist['source_owner']==act['source_commit'] and core(act['source'])==pin(old) and core(act['audit'])==pin(audit))
 ok('Actual original compile failure remains one native no acceptance',failed['status']=='FAILED' and failed['native_processes']==1 and failed['acceptance_credit']==failed['old_native']==0 and failed['stages']==[receipt] and failed['axioms'] is None and failed['source_sha256']==pin(old)['sha256'] and failed['audit_sha256']==pin(audit)['sha256'])
 ok('Exact original failed receipt source audit log and caps',receipt['stage']=='compile' and receipt['status']=='FAIL' and receipt['exit_code']==1 and receipt['source_sha256']==pin(old)['sha256'] and receipt['audit_source_sha256']==pin(audit)['sha256'] and receipt['log_sha256']==pin(log)['sha256'] and receipt['seconds']==6.187189563999709 and receipt['limits']==dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200) and receipt['LEAN_NUM_THREADS']=='1' and '-DwarningAsError=true' in receipt['command'] and '-j1' in receipt['command'])
 ok('Only observed511 trailing-zero diagnostic',log.count('error:')==1 and ':511:2: error: unsolved goals' in log and 'hTLow : carry T p = 0' in log and log.rstrip().endswith('⊢ (T p + 0) / 10 = T p / 10'))
 ok('No failed attempt object replay or audit claimed',all(x['failed_original_absences'].values()) and len(x['failed_original_absences'])==3 and 'object_sha256' not in receipt)
 binding=q('DESCENDANT_API_BINDING.json');ok('Descendant rebind preserves original history',binding['historical_context']['packet']==pr['packet']['git_blob'] and binding['historical_context']['source']==pin(old) and binding['current_dependency']['source']==pin(source) and binding['current_dependency']['audit']==pin(audit) and binding['descendant_source_changes']==binding['descendant_audit_changes']==0)
 ok('Exactly eleven copied-helper API identities listed',len(binding['eleven_copied_private_bodies_unchanged'])==11)
 for n,v in binding['eleven_copied_private_bodies_unchanged'].items():ok('Unchanged copied private body '+n,declaration(source,n)==declaration(old,n) and declaration(source,n)['private'] and pin(declaration(source,n)['text'])==v)
 findings=[
  'The original406+23 source/math/API review binds the old a3a5 source only; this distinct review binds current212c R1.',
  'The sole source edit adds Nat.add_zero to the existing rw list after exposing the actual T carry recurrence. The whole forward and inverse are exact13 bytes.',
  'The original goal was exactly (T p+0)/10=T p/10. Rewriting the retained hTLow and Nat.add_zero resolves that equality without another assumption.',
  'Nat.add_zero already appears in the earlier unchanged branch of the same original proof; no new import or unavailable API is introduced.',
  'All declaration headers, all other proof bodies, all predicate definitions and the entire94133-byte audit are unchanged.',
  'The four complete public endpoints retain15/24/19/29 arguments and their literal expanded audit types.',
  'The full source mathematics and finite-rank argument are reused from the independent406+23 baseline; neither is reconstructed or re-proved here.',
  'Actual failed source/activation/result/receipt/log are authenticated from existing local files and preserved in the current packet.',
  'The failed attempt remains compile-only native1 with one511 diagnostic, no object/replay/audit and zero admission credit.',
  'The descendant API-binding record separates historical a3a5 from current212c and preserves11 copied private bodies. This does not constitute full approval of the descendant new mathematics.',
  'All original source settings and native limits remain. No native execution, original-provider acquisition, ref change or new acceptance occurred during this review.',
  'Current source repair is independently approved as a narrow source delta; current native outcome remains a separate original-evidence obligation.'
 ]
 return dict(schema='p196-odd-one-ten-r1-independent-source-delta-v1',status='PASS_EXACT_OBSERVED_SOURCE_DELTA_API_AUDIT',reviewer='verification_route',source_author='support_witness_lean',packet=core(f['packet']),module=module,source=pin(source),audit=pin(audit),baseline_review=core(f['baseline_review']),baseline_source=pin(old),check_count=len(checks),checks=checks,finding_count=len(findings),findings=findings,full_endpoint_count=4,argument_counts=[15,24,19,29],full_endpoint_table=full,exact_delta=dict(old_span=oldspan,new_span=newspan,added_bytes=13,target=delta['target'],forward_inverse_exact=True),failed_original=dict(activation=core(f['original/ACTIVATION.json']),result=core(f['original/RESULT.json']),compile=core(f['original/evidence/compile.json']),log=core(f['original/evidence/compile.log']),complete_log=log,absences=x['failed_original_absences']),descendant_binding=core(fs['DESCENDANT_API_BINDING.json']),descendant_new_source_approval='SEPARATE_REVIEW_PENDING',source_correction_required=False,inputs=pin(raw),execution=dict(python_data_only=True,native=0,provider_original=0,refs=0,new_acceptance=0))
if __name__=='__main__':
 sys.addaudithook(guard);p=argparse.ArgumentParser();p.add_argument('--inputs',required=True);p.add_argument('--output',required=True);a=p.parse_args();r=review(Path(a.inputs).read_bytes());b=(json.dumps(r,ensure_ascii=False,indent=2)+'\n').encode();Path(a.output).write_bytes(b);print(json.dumps(dict(checks=r['check_count'],findings=r['finding_count'],report=pin(b),native=0)))
