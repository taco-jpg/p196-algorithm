"""Selected-source metadata only. No proof, intake, subprocess, or query."""
from pathlib import Path
import hashlib, json, re
H=Path(__file__).resolve().parent
P=H.parent
O=P/'completion21_source_preparation/frozen'
T=P/'completion21_terminal_51691953119'
M='P196.UniformCapLeftTailDynamics.'
U='UniformCapLeftTailDynamics.'
sha=lambda b:hashlib.sha256(b).hexdigest()
enc=lambda j:(json.dumps(j,indent=2,sort_keys=True,ensure_ascii=False)+'\n').encode()
def need(ok,msg):
    if not ok:raise ValueError(msg)
def read(p,pin=None):
    b=Path(p).read_bytes();b.decode();need(pin is None or sha(b)==pin,'Pin differs '+str(p));return b
def rev(p,pin):
    j=json.loads(read(p,pin));need(any(str(j.get(k,'')).startswith('PASS') for k in ['status','verdict']),'Review not PASS '+str(p));return {'path':str(p),'sha256':pin}
core='9eaa66c62331421b8e5930c1e83f231de44b4463a40aa9219f51ecdfdaf953a4'
read(T/'accepted328_core.json',core)
old=json.loads(read(O/'manifest.json','7ed475dbae87c4b836537870a942cb7a7a7fe77f697f8370846fa5d1bc71e252'))
oldrows={r['module']:r for r in old['targets']}
gate=json.loads(read(T/'original_metadata/new_target_gate/receipt.json','7bf3f168f1e6d93d5b3c18fe2648b3025e51d099e760798c6332aa3a5452095d'))
need(gate['new_objects_checked']==7 and gate['endpoint_audits_checked']==13,'Actual partition')
rr=rev('/tmp/p196_completion21_two_root_repairs_static_review/review.json','7ce89abf8605f59d6ccdf73e7c3686e2acac06136f8f4efcdec4ac2b5a49f19f')
repair={
'RootEightPhaseNineFiveZeroPins':('/tmp/p196_completion21_root_repairs/RootEightPhaseNineFiveZeroPins','db1c713bcdf64b3b287f5bbc61631a2e4cddda4bdf67353dd06787eeb046c88c',rr,'Explicit actual outlet zero/nonzero split replaces unavailable by_contra.'),
'RootEightPhaseFiveTenZeroPins':('/tmp/p196_ten_zero_mod_repair_6c532c35','4f14454512a0f41a153dfddb372dd78963d9fe25d531496f5092e21be0332087',rev('/tmp/p196_ten_zero_mod_static_review_4f144545/review.json','de5a0cb43ce9ec7a50a5f7f2226e165da62e62dca7becdf4cec715ebfce9a642'),'Exact actual12 equation with exhaustive v8<10 versus>=10 quotient transport.'),
'RootEightClosingSeventeenWord':('/tmp/p196_closing_seventeen_word_completion21_repair','bda55d465d661dcceff4ac06ccf4ca900f3a2cf798307d852d922d1bc44b9624',rev('/tmp/p196_closing_seventeen_word_static_review_bda55d46/review.json','882bc80acc657909dfeb6674c2fc2d12e4918ff9750e2b10798c31075735ce65'),'Single reviewed empty-word last-element proof change; all eight headers retained.'),
'RootEightClosingSixEighteenOpening':('/tmp/p196_completion21_root_repairs/RootEightClosingSixEighteenOpening','1bd31d9dfb267d9f51441f24696fc5fbc5e76bd555f52cbc55203e6ebd2fbd0e',rr,'Actual frame1 bound normalization plus explicitly preventive frame3 companion.'),
'RootEightPhaseNineSixteenPairs':('/tmp/p196_completion21_root_repairs/RootEightPhaseNineSixteenPairs','aa273dff93bfec1f5533ec6462671d254ff1e0a5e40749501628316e85efd21b',rev('/tmp/p196_phase_nine_sixteen_let_static_review_aa273dff/review.json','df7d0dc71a6c21a5651ea1e375628d631493ee3d6afc4e46b225ce42ec9ee1de'),'Reviewed actual local-let transport with unchanged scalar counterexample.')}
previous=[]
for r in gate['targets']:
    if r['status']=='PASSED':continue
    mod=r['module'];short=mod.rsplit('.',1)[1];before=oldrows[mod]
    e={'module':mod,'reviews':[],'history_files':[]}
    if r['status']=='FAILED_NOT_ACCEPTED':
        d,pin,review,delta=repair[short];d=Path(d);p=d/(short+'.lean');read(p,pin)
        e.update(source_path=str(p),source_sha256=pin,reviews=[review],origin={'kind':'reviewed_actual_completion21_failure_repair','run':51691953119,'job':159792279434,'delta':delta,'own_compiler_checker_query_calls':0})
        for f in sorted(d.rglob('*')):
            if f.is_file() and f!=p and f.name!='independent_review.json' and f.suffix in ['.json','.txt','.log','.diff']:
                e['history_files'].append({'path':str(f),'archive_path':str(f.relative_to(d)),'sha256':sha(read(f))})
    else:
        need(r['status']=='BLOCKED_MISSING_ACCEPTED_IMPORTS','Unknown original status');p=O/before['source_path'];read(p,before['source_sha256'])
        e.update(source_path=str(p),source_sha256=before['source_sha256'],origin={'kind':'exact_unchanged_original21_blocked_source'})
    previous.append(e)
need(len(previous)==17 and len(repair)==5,'Original nonpasses')
new=[];lineage=[]
def evidence(p,name,pin=None):
    b=read(p,pin);lineage.append({'path':str(p),'archive_path':name,'sha256':sha(b)})
def add(short,p,pin,eps,rs,scope,origin):
    read(p,pin);new.append({'module':M+short,'source_path':str(p),'source_sha256':pin,'endpoints':eps,'reviews':rs,'scope':scope,'origin':origin})
def eps(*names):return [U+n for n in names]
r1=rev('/tmp/p196_phase_eight_sixteen_predecessor_static_review_1a80865b/review.json','ac8926638ba783d3b71295401ba88b667629f5c66222286670c03074cdec0306')
add('RootEightClosingSixEighteenPhaseEightPredecessor','/tmp/p196_phase_eight_sixteen_predecessor/RootEightClosingSixEighteenPhaseEightPredecessor.lean','1a80865ba2e9d03ea795303733ba454e6b5344615541c06c18e045e9fe86babc',eps('returning_phase8_sixteen_predecessor','returning_left_root_eight_fifth_six_eighteen_phase8_predecessor','checked_left_root_eight_fifth_six_eighteen_phase8_predecessor'),[r1],'new_reviewed_actual_phase8_predecessor',{'commit':'ff26d4070cb9997f2ed70e870623618fd295b2e7','prefix':'research/checkpoints/ffba-left-tail-verified52/six-eighteen-phase8-predecessor-source-20261224'})
r2=rev('/tmp/p196_six_eighteen_phase5_predecessor_static_review_b9e5df09/review.json','bc82d0bd7082e4d52bff476801f82a6b84362ccafc2d6199b818af75898c5fde')
add('RootEightClosingSixEighteenPhaseFivePredecessor','/tmp/p196_six_eighteen_phase5_predecessor/RootEightClosingSixEighteenPhaseFivePredecessor.lean','b9e5df093ee6055eca6f7c3f33c3cd3c1e257e84d355b8fa3e7ef3d46fcd35fb',eps('returning_left_root_eight_fifth_six_eighteen_phase5_predecessor','checked_left_root_eight_fifth_six_eighteen_phase5_predecessor'),[r2],'new_reviewed_actual_phase5_predecessor',{'commit':'ffda80aab52cb944af7a540a71d085ab3c220941','prefix':'research/checkpoints/ffba-left-tail-verified52/six-eighteen-phase5-predecessor-source-20261224'})
evidence('/tmp/p196_six_eighteen_phase5_predecessor_static_review_b9e5df09/accepted_support_bindings.json','phase5_predecessor/accepted_support_bindings.json')
d=Path('/tmp/p196_j17_eighteen_opening');reg=json.loads(read(d/'registry.json','f53f434b57dd225c888da40975355536980bc6823b319194802621bcaab93983'))
r3=rev(P/'j17_eighteen_opening_static_review_2faf_e203/review.json','e16dd444f49fba711f34cd83100c76aa6e709623b89aed22d09131287e0cb660')
for short,pin in [('RootEightClosingSeventeenOpeningEdges','2faf4776a442ee7fbd8233e830ff5dbdb8949dbacc74a237d28b1199001d09ad'),('RootEightClosingSeventeenEighteenPrefix','e203d3e2ffcd3f5ccfebee5d7153c99bc9f746fb88359ed813a76325c91dbfa8')]:
    add(short,d/(short+'.lean'),pin,reg['modules'][M+short],[r3],'new_reviewed_actual_j17_seventh18_prefix',{'commit':'c19c389db0be96b1d79f06d5a3235db6ba9ae5b0','prefix':'research/checkpoints/ffba-left-tail-verified52/closing-seventeen-eighteen-opening-source-20261224'})
for n in ['manifest.json','registry.json','raw_bound_arguments.diff','history/RootEightClosingSeventeenOpeningEdges.e219dd61.lean.txt']:evidence(d/n,'j17_opening/'+n)
evidence(P/'j17_eighteen_opening_static_review_2faf_e203/dependency_bindings.json','j17_opening/dependency_bindings.json')
d=Path('/tmp/p196_fifth_four_ten_ten_candidate');reg=json.loads(read(d/'registry.json','06a88e7f3527173dc0d973b66d2785b09c5648a2248997c55120f7558047166e'))['groups']['FifthFourTenTen']
r4=rev('/tmp/p196_ten_ten_arithmetic_static_review_1805b39f/review.json','83236ed941b35f53041293c2636d4430fc16d6c4ecbb650dbc507f384bc45ae7')
r5=rev(P/'fifth_four_ten_ten_actual_static_review_75d8_5f2b/review.json','a256e6899af52d0e797ffbca0161f6c461ccd9bc688b02b7a37f6eded78f2248')
for short,pin,rs in [('RootEightPhaseFiveTenTenArithmetic','1805b39fce65ea2c141eb34d956fe735bcc53697fc3407135a5edf8dba08674f',[r4]),('RootEightPhaseFiveTenTen','75d80a3b24a3f6b21fc3956b82c1cdc048bcc80a7d5f64475c6965681e74f224',[r5]),('RootEightFifthFourPhaseFive','5f2be3c153019c7f1f2e4b7e32302232fa93bce1ed4e7bc6ba29c8277ca3e733',[r5])]:
    names=[e for e in reg['endpoints'] if reg['endpoint_modules'][e]==M+short]
    add(short,d/(short+'.lean'),pin,names,rs,'new_reviewed_actual_ten_ten_classifier',{'complete_source_publication':'https://github.com/taco-jpg/p196-algorithm/issues/481#issuecomment-8037876745','native_manifest_sha256':'2cd47615bc3f4e7c6fb7f7dbd615a4b75fc148d266f372ffe2d3be99d0b054e6','original_source_status':'SOURCE_ONLY','whole_prefix_fourth_module_selected':False})
for n in ['manifest.json','registry.json']:evidence(d/n,'ten_ten_classifier/'+n)
evidence(P/'fifth_four_ten_ten_actual_static_review_75d8_5f2b/dependency_bindings.json','ten_ten_classifier/dependency_bindings.json')
d=Path('/tmp/p196_six_eighteen_closing_prefix');r6=rev(d/'independent_review.json','c03c90ec6d706e21faa083106ddf38fb18e00ec0ec9d30067738aba628212dd7')
add('RootEightClosingSixEighteenWordWitnesses',d/'RootEightClosingSixEighteenWordWitnesses.lean','1d875ea3e4dc22b2abc8f7e3c22afaf7c862c8ed3d5f746e8323aea3c3bb260c',eps('ClosingSixEighteenWordWitnesses.all_nineteen_closing_prefix_values'),[r6],'new_reviewed_word_algebra_only_witnesses',{'native_source_manifest_sha256':'70925b2af89a2e74a9821db8d2209b6d50c9aecd15b6d9ccaa14a15fb6e5fada','physical_cap_or_return_witness':False,'finite_word_algebra_only':True})
for n in ['source_manifest.json','review_adoption.json','analytic_findings.json']:evidence(d/n,'word_algebra_only/'+n)
plan={'schema':'p196-completion22-selection-plan/v1','accepted328_core_sha256':core,'original_completion21_source_commit':'4fd75f63073c6c05d5c21f476bbfd037f7f79572','original_completion21_activation_commit':'e1fe58899e008696f4accfb2540d50db897e2976','previous_targets':previous,'new_targets':new,'lineage_files':lineage,'expected_original_partition':{'passed':7,'failed':5,'blocked':12},'exclusions':['All actual Completion21 passes','All previously accepted321 modules','Separate unreviewed RootEightPhaseFiveTenTenPrefix follow-on','Superseded988/68f and rejected3864 history'],'compiler_calls':0,'checker_calls':0,'intake_calls':0,'numeric_queries':0}
need(len(new)==8,'Reviewed new source count')
(H/'selection_plan.json').write_bytes(enc(plan))
print(json.dumps({'previous_targets':len(previous),'new_targets':len(new),'new_endpoints':sum(len(e['endpoints']) for e in new),'selected_endpoints':sum(len(oldrows[e['module']]['endpoints']) for e in previous)+sum(len(e['endpoints']) for e in new),'plan_sha256':sha(enc(plan)),'lineage_files':len(lineage)},indent=2))
