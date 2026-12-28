from pathlib import Path
import copy,json,re,sys
R=Path('/workspace/scratch/494839441414');D=R/'semantic_pending/phase21_global_carry';P=D/'packet';P.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(R/'semantic_pending/root_cp262_moving_dual_peer'))
from binding_helpers import pin
PRE='P196.W20ScalarT240.';accepted={};im={};checks=[]
def ck(n,v):checks.append({'name':n,'pass':bool(v)});assert v,n
def txt(p,s):
 q=P/p;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(s);return pin(s)
def save(p,x):return txt(p,json.dumps(x,ensure_ascii=False,indent=2)+'\n')
for p in [R/'semantic_pending/phase17_two_future/packet/NATIVE_PROJECTION.json',R/'semantic_pending/phase17_six_zero_future/coalesced/packet/NATIVE_PROJECTION.json']:
 data=json.loads(p.read_text())
 for r in data['accepted_rows']:
  if r['module'] in accepted:ck(r['module']+' shared original raw',accepted[r['module']]['object']==r['object'])
  else:accepted[r['module']]=copy.deepcopy(r)
 for m,deps in data['complete_import_map'].items():
  if m in im:ck(m+' consistent prior imports',im[m]==deps)
  im[m]=deps
limits=data['limits']
new_receipts=[
 ('checkpoint265','phase17_coalesced_algebra_instance_repair'),
 ('checkpoint265','phase17_coalesced_actual_first'),
 ('checkpoint266','phase17_one_four_algebra_first'),
 ('checkpoint266','phase17_one_four_actual_first'),
 ('checkpoint266','phase17_remaining_algebra_first'),
 ('checkpoint266','phase17_remaining_actual_first'),
 ('checkpoint267','phase17_two_algebra_first'),
 ('checkpoint267','phase17_two_actual_first'),
 ('checkpoint267','phase17_zero_five_algebra_first'),
 ('checkpoint267','phase17_zero_five_actual_first')]
native=[]
for cp,folder in new_receipts:
 nd=R/'root_pending'/cp/'native'/folder;receipt=json.loads((nd/'RECEIPT.json').read_text())
 source=Path(receipt['source']).read_text();sp=pin(source);obj=pin(Path(receipt['object']).read_bytes());m=receipt['module']
 ck(m+' exact accepted original',receipt['status']=='PASS' and receipt['exit_code']==0 and sp['git_blob']==receipt['source_git_blob'] and sp['sha256']==receipt['source_sha256'])
 ck(m+' raw matches original',obj['bytes']==receipt['object_bytes'] and obj['sha256']==receipt['object_sha256'])
 im[m]=re.findall(r'^import (\S+)$',source,re.M)
 rp=txt('prior/'+cp+'/'+folder+'/RECEIPT.json',(nd/'RECEIPT.json').read_text())
 for f in ['STDOUT.txt','STDERR.txt']:txt('prior/'+cp+'/'+folder+'/'+f,(nd/f).read_text())
 out=(nd/'STDOUT.txt').read_text();selectors=re.findall(r"^'([^']+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M)
 ck(m+' exact selector count',len(selectors)==len(re.findall(r'^#print axioms ',source,re.M)))
 ck(m+' no rejected output','sorryAx' not in out and 'ofReduceBool' not in out)
 accepted[m]={'module':m,'source':sp,'object':obj,'path':receipt['object'],'original_result':rp,'qualification':'ROOT_ACCEPTED_FIRST_OR_CHANGED_SOURCE_ORIGINAL','restoration_only':True,'actual_audit_count':len(selectors),'original_receipt_audit_count':receipt['axiom_prints']}
 native.append({'module':m,'source':sp,'receipt':rp,'raw':obj,'actual_audit_count':len(selectors),'original_receipt_audit_count':receipt['axiom_prints'],'elapsed_seconds':receipt['elapsed_seconds']})
hyd_path=R/'runtime_pending/checkpoint266/accepted_third_graph/HYDRATION.json';hyd=json.loads(hyd_path.read_text());hp=txt('prior/THIRDGRAPH_HYDRATION.json',hyd_path.read_text())
ck('ThirdGraph hydration exact pin',hp['git_blob']=='30c31a3a0140c5fcee80dfbcfe39d816529d63aa')
ck('ThirdGraph hydration no compiler',hyd['compiler_calls']==0 and hyd['subject_source_invocations']==0)
for r in hyd['objects']:
 m=r['module'];im[m]=r['imports']
 if m in accepted:ck(m+' identical hydrated existing raw',accepted[m]['object']==r['object'])
 else:
  accepted[m]=copy.deepcopy(r);accepted[m]['restoration_only']=True;accepted[m]['copy_authentication']=hp
source_path=D/'source/P196/W20ScalarT240/Terminal21CarryOneActual.lean';source=source_path.read_text();sp=pin(source)
ck('global source frozen',sp['git_blob']=='c11cff492ea9574d92483ce7300a6e157bb913e0')
module=PRE+'Terminal21CarryOneActual';im[module]=re.findall(r'^import (\S+)$',source,re.M)
prints=[{'module':module,'command':m.group(),'qualified_name':'W20ScalarT240.Terminal21CarryOne.'+m.group(1)} for m in re.finditer(r'^#print axioms (\S+)$',source,re.M)]
ck('three public audits',len(prints)==3)
order=[];visiting=set()
def visit(m):
 if m=='Std' or m in order:return
 ck(m+' acyclic',m not in visiting);visiting.add(m)
 for dep in im[m]:visit(dep)
 visiting.remove(m);order.append(m)
visit(module);objects=R/'root_pending/checkpoint235/native/objects'
selected={m:accepted[m] for m in order if m!=module}
for m,r in selected.items():
 p=objects/(m.replace('.','/')+'.olean');ck(m+' accepted object exists',p.is_file());ck(m+' exact raw',pin(p.read_bytes())==r['object']);r['path']=str(p);r['restoration_only']=True
scope={'subjects':1,'pending_imports':0,'accepted_originals':len(selected),'modules':len(order),'audits':len(prints)}
ck('exact1/56/57/3',scope=={'subjects':1,'pending_imports':0,'accepted_originals':56,'modules':57,'audits':3})
subject={'module':module,'source':sp,'path':str(source_path),'status':'NOT_INVOKED'}
projection=save('NATIVE_PROJECTION.json',{'schema':'P196_GLOBAL_PHASE21_NATIVE_PROJECTION_V1','status':'SOURCE_ONLY_NOT_INVOKED','scope':scope,'subjects':[subject],'accepted_rows':[selected[m] for m in order if m in selected],'dependency_order':order,'complete_import_map':{m:im[m] for m in order},'prints':prints,'limits':limits,'objects_root':str(objects),'native_owner':'Root','author_native_calls':0,'accepted_source_replays':0,'query_calls':0})
save('NATIVE_BINDINGS.json',{'schema':'P196_GLOBAL_PHASE21_NATIVE_BINDINGS_V1','newly_bound_accepted_originals':native,'third_graph_hydration':hp,'native_projection':projection,'native_calls':0})
save('NATIVE_COMPARISON.json',{'checks':checks,'passed':len(checks),'failed':0,'native_calls':0,'query_calls':0})
txt('NATIVE_CHECKER.py',Path(__file__).read_text())
print(json.dumps({'source':sp,'projection':projection,'scope':scope,'checks':len(checks),'failed':0}))
