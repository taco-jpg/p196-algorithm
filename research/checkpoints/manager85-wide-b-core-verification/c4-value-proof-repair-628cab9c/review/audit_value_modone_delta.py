#!/usr/bin/env python3
# Exact source/data review only. No Lean, checker, proof execution, or remote action.
from pathlib import Path
import difflib,hashlib,json,os,re,tempfile,zipfile
ROOT=Path('/workspace/scratch/efe76f9f3d86/manager85')
SOURCE=ROOT/'c4_value_proof_repair_modone'
HERE=Path(__file__).resolve().parent
PINS={
 'original_2db8ff7f.lean.txt':(7148,'2db8ff7f2b175f57a2640fa1067d87dddc094136fe367aacf112109a926dcb81'),
 'BWideCFourResidue.lean':(7311,'628cab9c18ffb6275ef5e586badf0a1711f060fbf309d164fff9149244cbd495'),
 'BWideCFourResidueAudit.lean':(1714,'bf973b65dddbec6e8d9d70d091d2c9ebc210e8d0dbb9575090006dd2c727b7bc'),
 'original_compile_failure.log':(655,'7e9fa68efc08c65ef12c645a0b829ec7e6f63406ef5a37e4805acc4f1b12d6f7'),
 'proof_only.patch':(686,'931f2119a042c3610f8474cdd4312703cf91e083eb8055ce45096c9b0bef955d'),
 'repair_record.json':(1213,'12d0da453294e1d5e9a0cccd771b383cb6d3645d631e5e203633d3ef360e4aa2')}
PREIMAGE='    simpa using ExactLengthResidues.pow_mod_reduce_period 10 9 1 i (by decide)'
REPLACEMENT='    have hrem : i % 1 = 0 := by omega\n    calc\n      10 ^ i % 9 = 10 ^ (i % 1) % 9 :=\n        ExactLengthResidues.pow_mod_reduce_period 10 9 1 i (by decide)\n      _ = 10 ^ 0 % 9 := congrArg (fun j : Nat => 10 ^ j % 9) hrem\n      _ = 1 := rfl'
NAMES=['actual196_cfour_middle_mod_nine','actual196_cfour_nonzero_middle_mod_nine','actual196_cfour_zero_middle_mod_nine']
PREFIX='P196Research70.BWideCFourResidue.'
def sha(b):return hashlib.sha256(b).hexdigest()
def identity(p,b=None):
 p=Path(p);b=p.read_bytes() if b is None else b;return {'path':str(p),'bytes':len(b),'sha256':sha(b)}
def atomic(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with tempfile.NamedTemporaryFile(dir=p.parent,prefix='.'+p.name+'.',delete=False) as f:q=Path(f.name);f.write(b);f.flush();os.fsync(f.fileno())
 os.replace(q,p)
def encode(v):return (json.dumps(v,sort_keys=True,indent=2,ensure_ascii=False)+'\n').encode()
def header(text,name):
 start=re.search(r'^theorem '+re.escape(name)+r'\b',text,re.M);assert start
 end=text.index(':=',start.start());return text[start.start():end].rstrip()
def normalized(text):return re.sub(r'\s+','',text)
def main():
 bodies={};inputs={}
 for name,(size,digest) in PINS.items():
  p=SOURCE/name;b=p.read_bytes();assert(len(b),sha(b))==(size,digest),name
  bodies[name]=b;inputs[name]=identity(p,b)
 old=bodies['original_2db8ff7f.lean.txt'].decode();new=bodies['BWideCFourResidue.lean'].decode();audit=bodies['BWideCFourResidueAudit.lean'].decode();log=bodies['original_compile_failure.log'].decode()
 assert old.count(PREIMAGE)==1 and new==old.replace(PREIMAGE,REPLACEMENT,1)
 changed=[x for x in difflib.SequenceMatcher(a=old.splitlines(keepends=True),b=new.splitlines(keepends=True),autojunk=False).get_opcodes() if x[0]!='equal']
 assert changed==[('replace',117,118,117,123)],changed
 patch=''.join(difflib.unified_diff(old.splitlines(keepends=True),new.splitlines(keepends=True),fromfile='original2db8/BWideCFourResidue.lean',tofile='proof-only-modone/BWideCFourResidue.lean')).encode()
 assert patch==bodies['proof_only.patch']
 old_imports=re.findall(r'^import (.+)$',old,re.M);new_imports=re.findall(r'^import (.+)$',new,re.M);assert old_imports==new_imports
 assert re.findall(r'^theorem (\S+)',new,re.M)==NAMES
 assert re.findall(r'^private theorem (\S+)',new,re.M)==['symmetric_four_middle_word']
 assert re.findall(r'^(?:open|namespace|end|set_option) .+$',old,re.M)==re.findall(r'^(?:open|namespace|end|set_option) .+$',new,re.M)
 assert not re.search(r'\b(?:sorry|admit|axiom|unsafe)\b',new)
 examples=re.findall(r'(?ms)^example\s*\n(.*?)(?=^example\s*\n|^#print|\Z)',audit);assert len(examples)==3
 declarations=[]
 for name,example in zip(NAMES,examples):
  a=header(old,name);b=header(new,name);assert a==b
  atype=example.split(':=',1)[0].strip();dtype=re.sub(r'^theorem\s+\S+','',a).strip()
  assert normalized(atype)==normalized(dtype),name
  assert PREFIX+name in example
  declarations.append({'endpoint':PREFIX+name,'complete_public_declaration':a,'declaration_sha256':sha(a.encode()),'unchanged_byte_exact':True,'complete_audit_ascription':atype,'audit_type_equal_modulo_whitespace':True})
 prints=re.findall(r'^#print axioms (\S+)$',audit,re.M);assert prints==[PREFIX+n for n in NAMES]
 original_audit=ROOT/'c4_consumer_packet_preparation/packet/audits/P196Research70.BWideCFourResidue.lean.txt'
 assert original_audit.read_bytes()==bodies['BWideCFourResidueAudit.lean']
 assert log.count(': error:')==1 and ':118:4: error: type mismatch' in log
 assert '10 ^ i % 9 = 10 ^ (i % 1) % 9 : Prop' in log and '10 ^ i % 9 = 1 : Prop' in log
 assert log.count('sorryAx')==3
 capsule=ROOT/'c4_attempt_capsules/c4consumers_retry155_20261225T024607Z.zip'
 cr=ROOT/'c4_attempt_capsules/c4consumers_retry155_20261225T024607Z.receipt.json';receipt=json.loads(cr.read_bytes())
 assert receipt['bytes']==14678655 and receipt['sha256']=='47731f5d656d6ca5f5d97fe5ab12bc7f449659ba28b288b4dfa516e047b21ade'
 assert capsule.stat().st_size==14678655
 # Only the two diagnostic/source members are read; native acceptance is outside this review.
 with zipfile.ZipFile(capsule) as z:
  for member,wanted in [('evidence/P196Research70.BWideCFourResidue/compile.log',bodies['original_compile_failure.log']),('inputs/lean/P196Research70/BWideCFourResidue.lean',bodies['original_2db8ff7f.lean.txt'])]:
   assert z.namelist().count(member)==1 and z.read(member)==wanted
 preserved=[]
 for name,body in bodies.items():
  p=HERE/'inputs'/name;atomic(p,body);preserved.append(identity(p,body))
 atomic(HERE/'proof_only.patch',patch)
 findings=[
  {'id':'MODONE-1','status':'PASS_STATIC','finding':'The exact change is one local hpow proof replacement at original line118. Every byte outside that replacement is unchanged.'},
  {'id':'MODONE-2','status':'PASS_STATIC','finding':'The original compiler already gives the imported period lemma result 10^i%9 = 10^(i%1)%9. The reported mismatch is precisely the unreduced remainder exponent.'},
  {'id':'MODONE-3','status':'PASS_STATIC','finding':'hrem is the universally valid Nat remainder-one equality i%1=0, proved locally with omega. It is not a new public premise.'},
  {'id':'MODONE-4','status':'PASS_STATIC','finding':'congrArg applied to j -> 10^j%9 transports that same equality into 10^(i%1)%9 = 10^0%9. The first calc step reuses the identical accepted API invocation and period witness.'},
  {'id':'MODONE-5','status':'PASS_STATIC','finding':'10^0%9 is definitionally1 in Nat; rfl has the intended final equality. The calc chain targets exactly the unchanged hpow conclusion.'},
  {'id':'MODONE-6','status':'PASS_STATIC','finding':'All three complete public declarations, both imports, the private helper, namespace/options, SAME supplied t,L,m,e,a,b parameters and every later proof byte remain unchanged.'},
  {'id':'MODONE-7','status':'PASS_STATIC','finding':'The original1714-byte full audit is unchanged. Its three complete type ascriptions match the three declarations and its ordered axiom prints select exactly those endpoints.'},
  {'id':'MODONE-8','status':'BOUNDARY','finding':'The original failed log reports sorryAx through the elaboration failure. Those failed outputs establish no theorem acceptance. Repaired actual compilation, replay and observed axioms remain unmeasured.'}]
 review={'schema':'manager85-c4-value-modone-proof-delta-review-v1','status':'PASS_STATIC_EXACT_LOCAL_REPAIR_UNCOMPILED','reviewer':'manager85/ownership_audit','source_owner':'70 / authenticated continuation125','repair_author':'manager85 root','module':'P196Research70.BWideCFourResidue','source':inputs['BWideCFourResidue.lean'],'original_source':inputs['original_2db8ff7f.lean.txt'],'full_audit':inputs['BWideCFourResidueAudit.lean'],'original_full_audit':identity(original_audit),'original_compile_error':inputs['original_compile_failure.log'],'parent_source_commit':'9c6d2f89a39f6d06c8500324302ed3499b5f9848','actual_error_capsule':{'path':str(capsule),'bytes':14678655,'sha256':receipt['sha256'],'existing_preservation_receipt':identity(cr),'two_relevant_members_equal_local_inputs':True,'whole_capsule_reaudited_here':False,'native_or_physical_acceptance_inferred':False},'proof_replacements':1,'line_delta':changed,'exact_preimage':PREIMAGE,'exact_replacement':REPLACEMENT,'patch':identity(HERE/'proof_only.patch',patch),'imports':new_imports,'complete_public_declarations':declarations,'public_endpoint_count':3,'full_type_ascription_count':3,'axiom_print_selections':prints,'added_assumptions':[],'added_witnesses':[],'added_axiom_declarations':[],'hidden_scope_changes':[],'findings':findings,'blocking_static_findings':[],'acceptance_boundary':{'source_compilation':'NOT_RUN_UNCOMPILED','same_object_replay':'NOT_RUN','imported_full_audit':'NOT_RUN','actual_axiom_set':None,'new_accepted_module':False,'canonical_key':None,'p196_decided':False},'actions':{'native_invocations':0,'old_proof_replays':0,'source_edits':0,'controller_edits':0,'remote_actions':0},'input_identities':inputs,'review_program':identity(Path(__file__))}
 atomic(HERE/'review.json',encode(review))
 note='''# Value mod-one repair review

**PASS_STATIC_EXACT_LOCAL_REPAIR_UNCOMPILED**. Source628cab9c,7,311B. Original2db8 source, complete1714B auditbf973b65, imports 和 all three public declarations remain exactly bound.

The655B original compiler log reports one type mismatch at line118: the existing period lemma leaves i%1 in the exponent. The replacement explicitly proves i%1=0, transports that equality through j -> 10^j%9 with congrArg, 和 ends at10^0%9=1 by definitional reduction. It reuses the identical period-reduction theorem call. This supplies the missing equality step without a new premise, witness, or axiom declaration.

The single changed line expands to six lines inside local hpow. Every byte outside the replacement is unchanged. The general actual-successor residue formula 和 its nonzero/zero specializations still concern the SAME supplied canonical predecessor e. No carry or palindrome hypothesis was added.

All three original audit examples retain their complete types 和 ordered axiom prints. Original sorryAx output belongs to a failed compilation 和 provides no acceptance. The repair remains uncompiled; actual strict compilation, SAME-object replay 和 full imported audit are still required. This review does not audit physical native acceptance or the other two consumers.

Original source credit:70 / authenticated continuation125. Repair:manager85 root. Independent review:manager85/ownership_audit. Native calls, proof replay, source edits, controller edits 和 remote actions:0.
'''
 atomic(HERE/'review.md',note.encode())
 files=[identity(HERE/n) for n in ['review.json','review.md','audit_value_modone_delta.py','proof_only.patch']]+preserved
 atomic(HERE/'FILE_MANIFEST.json',encode({'schema':'manager85-value-modone-static-review-files-v1','status':review['status'],'files':files}))
 print(json.dumps({'status':review['status'],'review':identity(HERE/'review.json'),'program':identity(Path(__file__)),'patch':identity(HERE/'proof_only.patch'),'file_manifest':identity(HERE/'FILE_MANIFEST.json'),'blockers':[]},indent=2))
if __name__=='__main__':main()
