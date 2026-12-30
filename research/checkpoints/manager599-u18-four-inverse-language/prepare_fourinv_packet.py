from pathlib import Path
import json,hashlib,gzip,re
r=Path(__file__).resolve().parent
def info(p):
 b=p.read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(name,x):(r/name).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
s=r/'U18FourInverseLanguage607.lean';a=r/'U18FourInverseLanguage607Audit.lean';o=r/'U18FourInverseLanguage607.olean'
assert info(s)['git_blob']=='fd691f5651bc9d755df31eaed3e03959d610c426'
assert info(a)['git_blob']=='e40bf0a5ee6b80f7718cec2f4215fda8e83c436a'
assert info(o)['sha256']=='0c602d4effd6fa09c6916f818fc70273d782acc14a63b79e7e2b452549d1984a'
g=r/'objects/U18FourInverseLanguage607.olean.gz';g.write_bytes(gzip.compress(o.read_bytes(),mtime=0));assert gzip.decompress(g.read_bytes())==o.read_bytes()
names=['no_overflow_u18','no_overflow_before_u18','no_overflow_before_before_u18','overflow_twelve_binary'];full=['P196.Direct196Nongrowth.U18FourInverse607.'+n for n in names]
log=(r/'logs/fourinv05_audit.log').read_text();ax={n:[v.strip() for v in t.replace('\n',' ').split(',')] for n,t in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
assert set(ax)==set(full) and all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in ax.values())
assert all('theorem '+n+' :' in log for n in full)
assert not any(x in log for x in ['sorryAx','Lean.ofReduceBool','error:','warning:'])
old=(r/'attempts/fourinv01_failed/U18FourInverseLanguage607.lean').read_text()
headers=lambda t:re.findall(r'(?m)^theorem .*? := by',t,re.S)
assert headers(old)==headers(s.read_text()) and len(headers(old))==4
stages=[]
for n in ['fourinv03_compile','fourinv04_replay','fourinv05_audit']:
 v=json.loads((r/f'logs/{n}.json').read_text());assert v['returncode']==0 and v['source_sha256']==info(s)['sha256'] and v['object_sha256']==info(o)['sha256']
 stages.append({**v,'log':info(r/f'logs/{n}.log'),'receipt':info(r/f'logs/{n}.json')})
failure=json.loads((r/'logs/fourinv01_compile.json').read_text());assert failure['returncode']==1 and failure['object_sha256'] is None
base=json.loads((r/'RESULT_TEN_PHASE.json').read_text())
result={'status':'COMPILE_UNCHANGED_OBJECT_REPLAY_FULL_IMPORTED_AUDIT_PASS','module':'U18FourInverseLanguage607','source':info(s),'audit':info(a),'object':info(o),'object_gzip':info(g),'public_endpoints':4,'literal_inputs':dict(zip(full,[3,3,3,5])),'axioms':ax,'public_headers_unchanged':True,'stages':stages,'failed_compile':failure,'new_native_calls':4,'successful_native_calls':3,'failed_native_calls':1,'prelaunch_io_failure_native_calls':0,'providers_reused':3,'provider_native_calls':0,'compiler':base['compiler'],'checker':base['checker'],'repair':'Only bounded z/j carry case splits added before original arithmetic; all statements unchanged.','scope':'Three parameter-uniform NoOverflow list inverse identities and constant12 OverflowTail binary-tail necessity with outer_carry retained.','physical_cover':'UNPROVED; full Step, width, center and branch attachment remains separate.','historical_header':'Original SOURCE DRAFT wording retained; current acceptance is this RESULT. Failed original322d source receives no acceptance.','P196':'UNRESOLVED'}
save('RESULT_FOUR_INVERSE.json',result)
save('PINNED_RUNTIME_RECOVERY_REFERENCE.json',{'status':'EXISTING_RUNTIME_REFERENCE_ONLY','repository':'taco-jpg/p196-algorithm','run_id':51818078399,'artifact_id':17860608186,'artifact_name':'p196-optional-pinned-runtime-completion36-51818078399-1','bytes':560416578,'sha256':'52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38','expired_at_metadata_read':False,'expires_at':'2027-03-25T16:56:58Z','compiler':base['compiler'],'checker':base['checker'],'original_manifest':info(Path('/workspace/scratch/p196-manager365-native-recovery/runtime_manifest.json')),'recovery':'Use exact existing artifact through download_workflow_artifact when an authorized environment has space. Mathematical provider objects are separate. No runtime download/build/archive or accepted-provider gate occurred here.'})
readme='''# Uniform U18 inverse-language facts

Four public endpoints in P196.Direct196Nongrowth.U18FourInverse607 passed strict Lean4.19 compilation, official unchanged-object replay and complete imported literal type/proof/axiom audit. Only propext, Classical.choice, Quot.sound occur. Exact commands, resources and object identities are in RESULT.json and logs/.

For every natural m and source list s, under the original NoOverflow relation at the two zero carries:

- [11,7,18,12,4] ++ 6^m has unique source [5,13,18,15,11] ++ 12^m.
- [5,13,18,15,11] ++ 12^m has unique source [2,16,18,17,5] ++ 6^m.
- [2,16,18,17,5] ++ 6^m has unique source [1,8,9,8] ++ 12^(m+1).

The fourth endpoint says that prev in{6,15} and OverflowTail(12^m,s,prev,prev/10,prev/10) force EVERY coefficient of s to lie in{6,15}. The original outer_carry existence is retained even at the terminal. This is induction over arbitrary m; no binary-tail enumeration occurs.

These supply the language component of the proposed complete four-ancestor cover of U_n. They do not establish its physical Step, width, center or branch hypotheses. Saved n=0,1,2 diagnostics suggesting center6,prefix[10,a,b],a in{7,16},b in{2,11},binary tail lengthn+8 remain computational.607 owns the physical binding;599/639 handle the distinct actual196 age and conditional b2 elimination. Remaining b11 branches and actualU_n exclusion are open. P196 is unresolved.

Original322d source failed only final carry arithmetic:7.476140151s,no object. Its error-recovery sorryAx is rejected. The repaired source adds explicit cases for the two bounded carry bits, preserving every public statement. Final03/04/05 stages passed18.009627889/6.833246174/5.369558647s.

Attempt02 hit ENOSPC before Lean launched: zero-byte started file, no native log/object/terminal. The structured observation transcribes actual shell output, not a nonexistent native receipt. It counts as zero native calls. Only a duplicate local Foundation object was replaced by a hash-identical link to its accepted original; no provider bytes changed. All three actual transitive providers were reused without native calls.

The original pre-execution header and failed source remain historical. Source-only attachment files and diagnostics are not admitted by this module's acceptance. PINNED_RUNTIME_RECOVERY_REFERENCE.json identifies the existing original runtime archive; recover it if needed rather than stopping merely because a future environment initially lacks Lean.
'''
(r/'README_FOUR_INVERSE.md').write_text(readme)
files=[]
def add(local,dest=None):
 p=r/local;assert p.is_file(),p
 files.append({'local_path':str(p),'path':dest or local,**info(p)})
for x,y in [('U18FourInverseLanguage607.lean','U18FourInverseLanguage607.lean.in'),('U18FourInverseLanguage607Audit.lean','U18FourInverseLanguage607Audit.lean.in'),('RESULT_FOUR_INVERSE.json','RESULT.json'),('README_FOUR_INVERSE.md','README.md'),('FOUR_INVERSE_PROVIDER_BINDINGS.json','PROVIDER_BINDINGS.json')]:add(x,y)
for x in ['objects/U18FourInverseLanguage607.olean.gz','FOUR_INVERSE_LOCAL_IO_RECOVERY.json','PINNED_RUNTIME_RECOVERY_REFERENCE.json','run_stage.py','prepare_fourinv_packet.py']:add(x)
for n in ['fourinv01_compile','fourinv03_compile','fourinv04_replay','fourinv05_audit']:
 for e in ['started.json','json','log']:add(f'logs/{n}.{e}')
for x in ['attempts/fourinv01_failed/U18FourInverseLanguage607.lean','attempts/fourinv01_failed/U18FourInverseLanguage607Audit.lean','attempts/fourinv02_prelaunch_io/fourinv02_compile.started.json','attempts/fourinv02_prelaunch_io/OBSERVATION.json','checkpoint_metadata/manager_anchor_phase_preimage.md','checkpoint_metadata/pr520_phase_preimage.md','extendible_u607/EXISTING_GRAPH_PROFILE.json','review639-u18-four-ancestor/U18FourAncestorAttachment639.lean.in','review639-u18-four-ancestor/ACCEPTED_PREFIX_ATTACHMENT_REVIEW639.json']:add(x,x+'.in' if x.endswith('.lean') else x)
plan={'repository':'taco-jpg/p196-algorithm','destination':'research/checkpoints/manager599-u18-four-inverse-language','files':files,'file_count':len(files),'bytes':sum(f['bytes'] for f in files)};save('PUBLICATION_PLAN_FOUR_INVERSE.json',plan)
print(json.dumps({'result':info(r/'RESULT_FOUR_INVERSE.json'),'gzip':info(g),'files':len(files),'bytes':plan['bytes'],'native_calls':4,'prelaunch_io_native_calls':0,'providers':3}))
