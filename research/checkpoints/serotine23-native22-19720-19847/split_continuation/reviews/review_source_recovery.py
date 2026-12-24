#!/usr/bin/env python3
"""Recover a completed source-delta review with independent exact-byte checks only."""
from pathlib import Path
import hashlib,json,os,re,tempfile
B=Path('/workspace/scratch/2cf5071bbd4d/rup19720_19847/split_continuation');C=B/'hosted_preparation';R=B/'reviews'
EXPECTED={
 'CoreHints':('868f546eb57a379fc5b5ceb13fd83c69ed5610fc6053b03e9cd8f03f37ebd4eb',1086,362),
 'Core':('af26d5451a234bdc31b61207b2ae1211db50c72f55e7086acb236062f432a4c6',258,1),
 'OriginalTrace':('855ef6f897fad0dbb274a74724b30f5ab317c0f522a7433a87a60badc3f90497',896,128),
 'GlobalBinding':('56a8307deac4bcf56198f5885c2eb2ff6ef407d0dcfc280d00204612770026fb',876,0),
 'GlobalRange':('bed0a27b0916f8d3f682fce67cfef26564dab040874c54cc698dd5a3be9ede8e',6,1)}
def sha(b):return hashlib.sha256(b).hexdigest()
def info(p):
 b=p.read_bytes();return {'path':str(p),'sha256':sha(b),'bytes':len(b)}
def reverse_patch(new,patch):
 lines=new.splitlines(keepends=True);pl=patch.splitlines(keepends=True);out=[];pos=0;i=2
 while i<len(pl):
  h=re.fullmatch(r'@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@.*\n?',pl[i]);assert h,pl[i]
  old_start,old_n,new_start,new_n=[int(h.group(k) or 1) for k in range(1,5)];start=new_start-1;out.extend(lines[pos:start]);pos=start;i+=1;old_count=new_count=0
  while i<len(pl) and not pl[i].startswith('@@ '):
   line=pl[i];i+=1
   if line.startswith('\\ No newline'):raise AssertionError('Unexpected newline marker')
   prefix,data=line[0],line[1:];assert prefix in ' +-',prefix
   if prefix in ' +':assert lines[pos]==data;pos+=1;new_count+=1
   if prefix in ' -':out.append(data);old_count+=1
  assert (old_count,new_count)==(old_n,new_n)
 out.extend(lines[pos:]);return ''.join(out)
def declarations(text):
 stack=[];out=[]
 for line in text.splitlines():
  n=re.fullmatch(r'namespace (\S+)',line)
  if n:stack.append(n.group(1));continue
  if re.fullmatch(r'end(?: \S+)?',line):assert stack;stack.pop();continue
  d=re.match(r'^(theorem|def) (\S+)',line)
  if d:out.append((d.group(1),'.'.join(stack+[d.group(2)])))
 assert not stack;return out

def main():
 plan=json.loads((C/'plan.json').read_bytes());rows={r['module'].rsplit('.',1)[1]:r for r in plan['modules']};pins={};allnames=[];texts={}
 for kind,(expected,nt,nd) in EXPECTED.items():
  name='SavedRup19720_19847'+kind;file=C/'sources'/(name+'.lean.txt');b=file.read_bytes();assert sha(b)==expected;texts[kind]=b.decode();ds=declarations(texts[kind]);assert sum(k=='theorem' for k,n in ds)==nt and sum(k=='def' for k,n in ds)==nd
  assert [n for k,n in ds if k=='theorem']==rows[name]['endpoints'];allnames.extend(n for k,n in ds);pins[kind]=info(file)
 assert len(allnames)==len(set(allnames))==3614
 core=texts['Core'];patch=(C/'aggregate_proof_repair.patch.txt').read_text();assert sha(patch.encode())=='e7f709eda4082a6eee302cf16f151607a11d17960e08d6c58f210a5b71a95ed7'
 old=reverse_patch(core,patch);assert sha(old.encode())=='bc3b7710f974518ee54cf99b2fcf27d63e0f76231e288eaf67ffb69d38458746'
 prefix=735099;suffix=316;newb=core.encode();oldb=old.encode();assert newb[:prefix]==oldb[:prefix] and newb[-suffix:]==oldb[-suffix:]
 body=newb[prefix:-suffix].decode();oldbody=oldb[prefix:-suffix].decode();assert sha(body.encode())=='fb0fd54accccea9648298dd62ea799dca3338441ad886cb9c5ed76b640868274';assert sha(oldbody.encode())=='01e28369dcdaf8bde5759b71021558ac7f44ae5aa391836f2c384c897dd638e8'
 assert declarations(core)==declarations(old)
 heads=re.findall(r'Agent104\.DFASafety\.Native22Refutation\.SavedStep(\d+)Core\.compactCore_entails_savedLearned',body);oldheads=re.findall(r'Agent104\.DFASafety\.Native22Refutation\.SavedStep(\d+)Core\.compactCore_entails_savedLearned',oldbody)
 expected=list(map(str,range(19720,19848)));assert heads==oldheads==expected
 term=body.strip();assert term.startswith('unfold savedLearnedClauses\n  exact ');term=term.split('exact ',1)[1];pos=0
 for sid in expected:
  pat=r'\s*List\.forall_mem_cons\.mpr\s*⟨Agent104\.DFASafety\.Native22Refutation\.SavedStep'+sid+r'Core\.compactCore_entails_savedLearned\s*,'
  match=re.compile(pat).match(term,pos);assert match;pos=match.end()
 match=re.compile(r'\s*List\.forall_mem_nil\s+_').match(term,pos);assert match;pos=match.end();assert term[pos:].strip()=='⟩'*128
 offline=B/'offline_restoration_check.json';assert info(offline)['sha256']=='315e293d94108318d2d965cb866446ed88de53ef8f61b07f2eb1e0b0305fa58c'
 result={'schema':'p196-root23-completed-review-recovery-v1','status':'PASS_PRIOR_COMPLETED_REVIEW_WITH_EXACT_RESTORED_SOURCE_RECHECK','prior_reports':{
 'split_source_review.json':'339d40526ad2da53b762e5db865953aeeb1ac18f6925908f1f2bc56c6f2e754e',
 'library_lemma_review.json':'ac67353820a8c9ab6cb54bf96ec03bdcce2b8351109e8151ef110e5bb0891641',
 'restoration_review.json':'1a02ffbc9683317a394dcdf54401dcfbc36058223d1d2ee86b6dbca5332689a8'},
 'recovery_note':'The three original JSON files were inspected before workspace disruption, then lost locally. This is a new recovery record with its own hash, not a claim to recreate their bytes. Root retained exact23controls in immutable926ecb1cfda503fe360ab4fdb46ab14473845314.',
 'fresh_static_checks':{'source_pins':pins,'theorems':3122,'definitions':492,'unique_public_names':3614,'endpoint_vectors_match_plan':True,'four_sources_match_previously_reviewed_original_hashes':True,'original_core_reconstructed_in_memory_by_independent_reverse_diff':sha(old.encode()),'unchanged_prefix_bytes':prefix,'unchanged_suffix_bytes':suffix,'changed_proof_bodies':1,'same128_existing_entailments_in_same_order':True,'balanced_exact_cons_nil_term':True},
 'carried_forward_library_observation':{'version':'Lean4.19.0','source_sha256':'2c527a7b8bae9c624deda318fa2074f7713cf634fbc5dcb1f43e66a4958ed7fc','object_sha256':'ebcbcfb4dfc92e4eb9ece72b6c538b4809f96585313aef48cc91ed3e386f2ecc','runtime_export_manifest_sha256':'7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9','forall_mem_cons':'{p : α → Prop} {a : α} {l : List α} : (∀ x, x ∈ a :: l → p x) ↔ p a ∧ ∀ x, x ∈ l → p x','forall_mem_nil':'(p : α → Prop) : ∀ (x) (_ : x ∈ @nil α), p x','instantiation':'α := Std.Sat.CNF.Clause Nat; p := fun c => EntailsClause compactCore c','fresh_runtime_restore_or_read':False},
 'carried_forward_restoration_observation':{'restorer_sha256':'e95c1cdd438e987fb2722b685eb91b6880681eae20651fba8fd97eb1bc349ef6','old_transport_unchanged':True,'destination_ledger_paths':332,'original_import_pin_occurrences':261,'original_import_unique_paths':233,'group_import_pins':21,'missing_or_mismatched':0,'group_reuse_only':True,'root_offline_materialization_report':info(offline),'rerun_materialization':False},
 'review_helper':info(Path(__file__)),'execution':{'producer_calls':0,'native_processes':0,'new_Lean_acceptances':0,'new_mathematical_claims':0},'limitations':['Source/type compatibility only; actual compilation remains pending.','Original library/source/restoration review conclusions are carried forward transparently; large runtime/artifacts were not redownloaded for static recovery.']}
 raw=(json.dumps(result,sort_keys=True,indent=2)+'\n').encode();fd,tmp=tempfile.mkstemp(dir=R,prefix='completed_review_recovery.')
 with os.fdopen(fd,'wb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 dst=R/'completed_review_recovery.json';os.replace(tmp,dst);print(json.dumps(info(dst)))
if __name__=='__main__':main()
