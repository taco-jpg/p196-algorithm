"""Version the established source-packet assembler; data-only, never a proof runner."""
from pathlib import Path
import re,textwrap
HERE=Path(__file__).resolve().parent
s=(HERE.parent/'completion22_source_preparation/assemble.py').read_text()
for old,new in [('completion22','__NEXT__'),('completion21','completion22'),('__NEXT__','completion23'),('Completion22','__NEXT__'),('Completion21','Completion22'),('__NEXT__','Completion23'),('source22','__NEXT__'),('source21','source22'),('__NEXT__','source23'),('original22','__NEXT__'),('original21','original22'),('__NEXT__','original23'),('accepted328','accepted337'),('accepted7','accepted9')]:s=s.replace(old,new)
def one(a,b):
 global s
 assert s.count(a)==1,(a,s.count(a));s=s.replace(a,b)
def many(a,b):
 global s
 assert a in s,a;s=s.replace(a,b)
one("TERM=PROV/'completion22_terminal_51691953119'","INPUT=HERE/'inputs'\nTERM=INPUT/'context'")
many('9eaa66c62331421b8e5930c1e83f231de44b4463a40aa9219f51ecdfdaf953a4','bcb6ba2f29971c04a54a67043661bfba7663a1ad33bfa1cbacc3ff42fbcdcd77')
many('7ed475dbae87c4b836537870a942cb7a7a7fe77f697f8370846fa5d1bc71e252','aceb78c006bd73d417ffc90df49daba74bc1ac5b1cc8c46bac1e08d5fc891d42')
many('7bf3f168f1e6d93d5b3c18fe2648b3025e51d099e760798c6332aa3a5452095d','b2fa6bff658023f511cccaff90cc4e2a86923f4dd42e8b30ecaef7d7d8885a55')
many("TERM/'original_metadata/new_target_gate/receipt.json'","TERM/'completion22_gate.json'")
many('395c36b489793e76e0fd9e3cdcbf697642e0790c4433e2397961acd249709591','6dba7203b4e75d532d8fbd6c0667ec94a33b88f20a490962f367f51bddee6866')
many('4b575fc48e1ff7d78a0ce4ea07f01ffd64c894b496ba242f039cf020ac10782a','7b5ed7690198316ec4e5a5376afc1c32ce2e87ea80d125980793428061379efe')
many("TERM/'increment/library_preservation_receipt.json'","INPUT/'root94d/completion22-terminal-51696466392-20261224/library_preservation_receipt.json'")
s=re.sub(r'\b328\b','337',s)
many('51691953119','51696466392');many('159792279434','159807220276');many('17811232309','17813351885')
many('3c234a434de1d22c3c1b88eddc077a2c8de55a66315cebec059c03d944e48763','d7fe0882ea9e69de10b25057f3538d35953da4f342311e9be4b4d1f43f2b0bd5')
one("len(nonpasses)==17 and gate['new_objects_checked']==7 and gate['endpoint_audits_checked']==13","len(nonpasses)==16 and gate['new_objects_checked']==9 and gate['endpoint_audits_checked']==20")
one("blocked_count==12,'Twelve actual blocked sources required'","blocked_count==11,'Eleven actual blocked sources required'")
one("original_zip=TERM/'transport/P196_Completion22_Original_51696466392.zip'", "# Original failed bytes were recovered from exact immutable evidence, not by a new download.")
start=s.index('def preserve_failed(');stop=s.index('\nwith zipfile.ZipFile(original_zip) as archive:',start)
s=s[:start]+'''def preserve_failed(entry,record,before):
    module=entry['module'];short=module.rsplit('.',1)[1]
    for f in entry['history_files']:cp(f['path'],'lineage/actual_failure_repairs/'+short+'/'+f['archive_path'],f['sha256'])
    evidence=INPUT/'failures22'/short
    receipt=read(evidence/'receipt.json',record['builder_receipt_sha256']);r=json.loads(receipt)
    need(r['source_sha256']==before['source_sha256'] and r['passed'] is False,'Failed receipt classification differs')
    source=read(evidence/'source.lean',before['source_sha256'])
    need(source==read(OLD/before['source_path'],before['source_sha256']),'Failed source differs from original selected bytes')
    put('lineage/actual_failures/'+short+'/receipt.json',receipt)
    put('lineage/actual_failures/'+short+'/source.before.lean.txt',source)
    step=next(x for x in r['steps'] if x['name']=='compile')
    log=read(evidence/'compile.log',step['log_sha256'])
    put('lineage/actual_failures/'+short+'/compile.log',log)
    return sha(receipt)
''' + s[stop:]
start=s.index('with zipfile.ZipFile(original_zip) as archive:');stop=s.index("\nfor entry in plan['new_targets']:",start)
block=s[start:stop];block=textwrap.dedent(block.split('\n',1)[1]);block=block.replace('preserve_failed(archive,entry,record,before)','preserve_failed(entry,record,before)')
s=s[:start]+block+s[stop:]
start=s.index('with zipfile.ZipFile(original_zip) as archive:');stop=s.index("need(all(coverage.get",start)
s=s[:start]+'''# Exact accepted import tuples are inherited from the separately verified337 core.
# No accepted object is copied, compiled or replayed by this source assembler.
prior=json.loads(read(OLD/'accepted328_core.json','9eaa66c62331421b8e5930c1e83f231de44b4463a40aa9219f51ecdfdaf953a4'))
prior_rows={r['module']:r for r in prior['pairs']}
need(len(prior_rows)==328 and all(accepted.get(m)==r for m,r in prior_rows.items()),'Original328 tuples changed')
new_passes=[r for r in gate['targets'] if r['status']=='PASSED']
need(len(new_passes)==9 and set(accepted)-set(prior_rows)=={r['module'] for r in new_passes},'Accepted9 union differs')
for r in new_passes:
    row=accepted[r['module']];before=old_rows[r['module']]
    need(row['source_sha256']==r['source_sha256']==before['source_sha256'] and row['object_sha256']==r['object_sha256'],'Original accepted9 tuple differs')
    need(row['imports']==before['imports'],'Original accepted9 import order differs')
for module in direct:
    row=accepted[module]
    need(all(re.fullmatch('[0-9a-f]{64}',row[k]) for k in ['source_sha256','object_sha256']),'Malformed accepted tuple')
    need(isinstance(row['imports'],list),'Malformed accepted import list')
''' + s[stop:]
one("'previous_accepted_count':321","'previous_accepted_count':328")
for a,b in [("'original_passes':7","'original_passes':9"),("'original_endpoint_audits':13","'original_endpoint_audits':20"),("'original_blocked':12","'original_blocked':11"),("'new_original_passes':7","'new_original_passes':9"),("'new_original_endpoint_audits':13","'new_original_endpoint_audits':20"),("'ten_ten_whole_prefix_follow_on_selected':False","'ten_ten_whole_prefix_follow_on_selected':True")]:one(a,b)
one("'actual_failure_sources_receipts_logs_preserved':repaired_count", "'actual_failure_sources_receipts_logs_preserved':repaired_count,'accepted_direct_tuple_validation':'Exact337 core; prior328 continuity plus original accepted9 gate/source/import tuples. No accepted object copying or proof execution.'")
start=s.index("'findings':['Only seventeen");stop=s.index(",'limitations':",start)
s=s[:start]+"'findings':['Only the sixteen original Completion22 nonpasses and fifteen independently reviewed new sources are selected.','All five actual failure histories and their reviewed successors are retained; the original OOM log does not identify a particular declaration or tactic.','The nine original successes are supplied exclusively through exact337, with no accepted source scheduled for a new proof.','Every selected import closes over exact337 and the ordered new sources. The full121-file predecessor source packet remains immutable.','The same-Q j17 and j18 relays, paired seventh ports and fifth-four whole-prefix consequences retain actual carries, full words and widths. No freely chosen port or changed returning word is introduced.','The scalar counterexample, nineteen-value word algebra and conditional head helper do not assert physical-cap or returning-word existence.']"+s[stop:]
start=s.index("put('README.md',b'");stop=s.index('\n\ninventory=',start)
s=s[:start]+'''put('README.md',enc_text := (f"# Completion23 source-only packet\\n\\n{module_count} selected modules / {endpoint_count} endpoint audits: {repaired_count} repaired actual failures, {blocked_count} unchanged blocked targets and {len(plan['new_targets'])} independently reviewed new modules. Exact337 supplies accepted dependencies; no accepted proof is selected again.\\n\\nAll original failures and reviews remain preserved. Every physical consumer retains its original same-Q return and actual shared-prefix premises. Scalar or conditional word-algebra endpoints do not assert physical-cap existence. All selected strict proof checks remain pending. No compiler, checker, numerical query or intake was run.\\n").encode())
''' + s[stop:]
one("put('source_transport/build_selection_plan.py',read(HERE/'build_selection_plan.py'))", "put('source_transport/build_selection_plan.py',read(HERE/'build_selection_plan.py'))\nput('source_transport/derive_assembly.py',read(HERE/'derive_assembly.py'))\nput('source_transport/stage_inputs.py',read(HERE/'stage_inputs.py'))")
for forbidden in ['zipfile.ZipFile(original_zip)','accepted328_core_sha256','original_completion21','seventeen original','Twelve actual blocked']:
 assert forbidden not in s,forbidden
(HERE/'assemble.py').write_text(s)
print('Prepared source-only assembler; proof execution is absent.')
