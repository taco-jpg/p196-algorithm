from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase17_low_fourth_codegen_repair';O=R/'semantic_pending/phase17_low_fourth_instance_repair/packet';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin,parse
checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(n,s):
 p=P/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s);return pin(s)
def save(n,j):return txt(n,json.dumps(j,ensure_ascii=False,indent=2)+'\n')
module='P196.W20ScalarT240.Terminal17LowFourthAlgebra';api0=json.loads((O/'COMPLETE_API.json').read_text());before=next(s for s in api0['whole_sources'] if s['module']==module)['source_text'];ck('current rejected c957',pin(before)['git_blob']=='c957faad8e1857c3211d1779e86b2d91e41e12b0')
anchor='private instance (k : Fin 2) (w : Fin 19) (a b c d e : Fin 2) :\n    Decidable (Gate k w a b c d e) := by';replacement=anchor.replace('private instance','private noncomputable instance',1);ck('one exact Gate annotation target',before.count(anchor)==1);source=before.replace(anchor,replacement);source_path=D/'source/P196/W20ScalarT240/Terminal17LowFourthAlgebra.lean';source_path.parent.mkdir(parents=True,exist_ok=True);source_path.write_text(source)
own=parse(source,module,'source/'+module.replace('.','/')+'.lean.txt')[1];oldown={r['name']:r for r in api0['own']};changed=[]
for r in own:
 old=oldown[r['name']]
 if r['full']!=old['full']:changed.append(r['name'])
 if r['name']=='@source_instance_3':ck('Gate logical type unchanged',r['type'].replace('private noncomputable instance','private instance',1)==old['type']);ck('Gate constructive body exact',r['body']==old['body'])
 else:ck(r['name']+' exact full declaration',r['full']==old['full'])
ck('only private Gate codegen annotation changed',changed==['@source_instance_3']);ck('all public declarations byte-exact',all(r['full']==oldown[r['name']]['full'] for r in own if r['visibility']=='public'));ck('no oracle or additional axiom',not re.search(r'\b(?:sorry|admit|native_decide|classical)\b|Classical\.|^\s*axiom\s',source,re.M));ck('one noncomputable private instance only',source.count('noncomputable')==1)
for tag,pat in [('imports',r'^import .* $'),('options',r'^set_option .* $'),('prints',r'^#print axioms .* $')]:
 pat=pat.replace(' $','$');ck(tag+' exact',re.findall(pat,before,re.M)==re.findall(pat,source,re.M))
whole=copy.deepcopy(api0['whole_sources'])
for q in whole:
 if q['module']==module:q['source_text']=source;q['pin']=pin(source)
 txt(q['path'],q['source_text'])
by={q['module']:q for q in whole};called=copy.deepcopy(api0['called'])
for r in own+called:
 s=by[r['module']]['source_text'];sp=r['span'];n=r['module']+':'+r['name'];ck(n+' exact chars',s[sp['char_start']:sp['char_end']]==r['full']);ck(n+' exact bytes',s.encode()[sp['byte_start']:sp['byte_end']].decode()==r['full']);ck(n+' complete reconstruction',r['type']+r['separator']+r['body']==r['full'])
 for f in ['full','type','body']:ck(n+' '+f,pin(r[f])==r[f+'_pin'])
histroot=R/'root_pending/checkpoint272/native/low17_fourth_algebra_instance_first';ev={}
for n in ['SOURCE.lean.txt','RECEIPT.json','STDOUT.txt','STDERR.txt']:ev[n]=txt('history/rejected_c957/'+n,(histroot/n).read_text())
receipt=json.loads((histroot/'RECEIPT.json').read_text());out=(histroot/'STDOUT.txt').read_text();ck('retained failed exact c957 original',receipt['source_git_blob']==pin(before)['git_blob'] and receipt['exit_code']==1 and receipt['object_sha256'] is None);ck('sole codegen error retained',out.count('error:')==1 and 'instDecidableAnd.match_1' in out);ck('constructive certificate already reduced',"certificate' depends on axioms: [propext]" in out and 'sorryAx' not in out)
proj=copy.deepcopy(json.loads((O/'NATIVE_PROJECTION.json').read_text()));proj['schema']='P196_LOW_SEVENTEEN_FOURTH_GATE_CODEGEN_REPAIR_NATIVE_V1';proj['status']='CHANGED_PRIVATE_CODEGEN_ANNOTATION_NOT_INVOKED';proj['subjects'][0].update({'source':pin(source),'path':str(source_path),'status':'NOT_INVOKED'});proj['prior_rejected_originals']=[proj.pop('prior_rejected_original'),ev]
for r in proj['accepted_rows']:
 raw=pin(Path(r['path']).read_bytes());ck(r['module']+' accepted import unchanged',raw['bytes']==r['object']['bytes'] and raw['sha256']==r['object']['sha256'])
np=save('NATIVE_PROJECTION.json',proj);api=copy.deepcopy(api0);api['schema']='P196_LOW_SEVENTEEN_FOURTH_GATE_CODEGEN_REPAIR_API_V1';api['own']=own;api['whole_sources']=whole;ap=save('COMPLETE_API.json',api)
inv=save('EXACT_INVERSE.json',{'before':pin(before),'after':pin(source),'before_source':before,'after_source':source,'replacement':{'before':anchor,'after':replacement},'only_change':'Suppress executable code generation for the same constructive private Gate instance. Its logical type and body remain exact.','all_public_definitions_theorems_exact':True,'fourteen_other_full_blocks_exact':True,'imports_options_prints_exact':True})
pred=save('PREDECESSOR.json',{'handoff':pin((O/'HANDOFF.json').read_bytes()),'index':pin((O/'INDEX.json').read_bytes()),'api':pin((O/'COMPLETE_API.json').read_bytes()),'rejected_original':ev,'whole_module_accepted':False,'clean_certificate_audit_is_not_module_acceptance':True})
review=save('REVIEW.json',{'status':'OBSERVED_GATE_CODEGEN_REPAIR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':pin(source),'predecessor':pin(before),'counts':api['counts'],'scope':proj['scope'],'checks':{'passed':len(checks),'failed':0},'diagnosis':'The sole c957 original error is executable code generation for the private Gate decision instance. Its kernel certificate already reduces with only propext, but the whole module was rejected and has no object.','repair':'Add noncomputable only to that private Gate instance. This preserves its constructive body and all public predicate/theorem statements. The unchanged decide +kernel proof remains the acceptance gate; no classical oracle, axiom or native_decide is introduced.','authority':'Root explicitly authorized this code-generation suppression for the already constructive private instance, preserving kernel reduction and clean audits.','inverse':inv,'history':pred,'native_owner':'Root','author_native_calls':0,'query_calls':0,'accepted_source_replays':0})
comp=save('COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0});txt('CHECKER.py',Path(__file__).read_text());txt('BINDING_HELPERS.py',(R/'semantic_pending/root_cp262_moving_dual_peer/binding_helpers.py').read_text());files={str(p.relative_to(P)):pin(p.read_bytes()) for p in sorted(P.rglob('*')) if p.is_file() and str(p.relative_to(P)) not in ['INDEX.json','HANDOFF.json']};idx=save('INDEX.json',{'files':files});h=save('HANDOFF.json',{'status':'OBSERVED_GATE_CODEGEN_REPAIR_SOURCE_INTERFACE_CLOSED_NATIVE_PENDING','source':pin(source),'api':ap,'native_projection':np,'inverse':inv,'predecessor':pred,'review':review,'comparison':comp,'index':idx,'counts':dict(api['counts'],files=len(files)),'scope':proj['scope'],'checks':{'passed':len(checks),'failed':0},'native_owner':'Root','author_native_calls':0,'query_calls':0});print(json.dumps({'source':pin(source),'handoff':h,'index':idx,'api':ap,'native':np,'checks':len(checks)}))
