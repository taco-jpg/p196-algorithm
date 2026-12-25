#!/usr/bin/env python3
"""Text-only pilot preparation; no runtime, proof, monitor, or generator is executed."""
import ast, copy, difflib, hashlib, json, pathlib, re

ROOT = pathlib.Path(__file__).resolve().parent
BASE = pathlib.Path('/workspace/scratch/d13-packet-query13-completion/native')
GEN = pathlib.Path('/dev/shm/d13-x07-block000-seed-repair')
HELPER = pathlib.Path('/dev/shm/d13-x07-remaining-seed-step-composition')
PKG = 'research/ci/d13_query13_seed_repair_pilot'
BRANCH = 'research/d13-query13-seed-repair-pilot-ci'
LANE = 'seed000'
PREFIX = 'd13-query13-seed-repair-pilot-'
REPORT = 'reports/research/Query13SeedRepairPilot/'
PARENT = '91627de4efbee1ae2fe0a616314391363710e994'
BASE_TREE = '9e4113866cc44994113841975227524ce4b5e930'
M0 = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedStepComposition'
M1 = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingSeedsBlock000'
LOOKUP = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup'
E0 = 'UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition.fiveAfter_of_steps'
E1 = 'UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeeds.Block000.certified'
ORDER = [M0, M1]
ENDPOINTS = {M0: [E0], M1: [E1]}
NAMESPACES = {m: es[0].rsplit('.', 1)[0] for m, es in ENDPOINTS.items()}
SCOPE = ('Compile only the new five-step composition helper and repaired, previously unaccepted RemainingSeedsBlock000. '
 'Copy exactly538 original accepted source/object pairs without compiling or replaying any accepted proof. '
 'Keep every saved array, all16 original seed statements, final certified endpoint, and strict/replay/audit limits unchanged. '
 'The repaired source uses five independent closed transitions per seed with96 #check progress diagnostics. '
 'The original failed source and stack-overflow receipt remain historical; complete Query13 coverage is not inferred.')

def enc(x): return json.dumps(x, indent=2, ensure_ascii=False) + '\n'
def read(p): return p.read_text()
def identity(s):
 b=s.encode();return {'blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'sha256':hashlib.sha256(b).hexdigest(),'bytes':len(b)}
def pin(path,s): return {'path':path,**identity(s)}
def checked(s,blob,sha,n):
 assert identity(s)=={'blob':blob,'sha256':sha,'bytes':n};return s
def replace(s,a,b,n=1):
 assert s.count(a)==n,(a[:80],s.count(a),n);return s.replace(a,b)
def assign(s,name,v):
 node=next(x for x in ast.parse(s).body if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in x.targets))
 old=''.join(s.splitlines(keepends=True)[node.lineno-1:node.end_lineno])
 return replace(s,old,name+' = '+repr(v)+'\n')
def functions(s):
 lines=s.splitlines(keepends=True)
 return {n.name:''.join(lines[n.lineno-1:n.end_lineno]) for n in ast.parse(s).body if isinstance(n,ast.FunctionDef)}
def delta(a,b):
 edits=[]
 # Line-based locations avoid quadratic matching of large frozen maps.
 al=a.splitlines(keepends=True);bl=b.splitlines(keepends=True)
 ap=[0];bp=[0]
 for x in al:ap.append(ap[-1]+len(x))
 for x in bl:bp.append(bp[-1]+len(x))
 for tag,i,j,k,l in difflib.SequenceMatcher(None,al,bl,autojunk=False).get_opcodes():
  if tag!='equal':edits.append({'old_start':ap[i],'old_end':ap[j],'new_start':bp[k],'new_end':bp[l],'old':a[ap[i]:ap[j]],'new':b[bp[k]:bp[l]]})
 f=a;r=b
 for e in reversed(edits):
  assert f[e['old_start']:e['old_end']]==e['old'];f=f[:e['old_start']]+e['new']+f[e['old_end']:]
  assert r[e['new_start']:e['new_end']]==e['new'];r=r[:e['new_start']]+e['old']+r[e['new_end']:]
 assert f==b and r==a
 return {'prior':identity(a),'current':identity(b),'edits':edits,'forward_exact':True,'inverse_exact':True}
def json_delta(a,b):
 ops=[]
 for k in a:
  if k not in b:ops.append({'op':'remove','key':k,'old':a[k]})
  elif a[k]!=b[k]:ops.append({'op':'replace','key':k,'old':a[k],'new':b[k]})
 for k in b:
  if k not in a:ops.append({'op':'add','key':k,'new':b[k]})
 f=copy.deepcopy(a);r=copy.deepcopy(b)
 for e in ops:
  if e['op']!='add':assert f[e['key']]==e['old']
  if e['op']=='remove':del f[e['key']]
  else:f[e['key']]=e['new']
 for e in reversed(ops):
  if e['op']!='remove':assert r[e['key']]==e['new']
  if e['op']=='add':del r[e['key']]
  else:r[e['key']]=e['old']
 assert f==b and r==a
 return {'operations':ops,'forward_exact':True,'inverse_exact':True}

def main():
 out=ROOT/'runtime';out.mkdir(exist_ok=True)
 context_raw=checked(read(BASE.parent/'preparation/CONTEXT538.json'),'a0d74104a112d71f5cd281b797cb5ebedc3a6273','ab211de0eae3a8964f4a6f94ff3b9cc989f1a6c61b8aeb4f52202741990182e0',3278060)
 context=json.loads(context_raw);assert len(context['modules'])==538 and len(context['files'])==1256
 base_caller_raw=checked(read(BASE/'source_pins_certificate010.json'),'a50539979319d89db6187322aedf257b77ce71c1','bceab378eb6d90cb93f9169c9563b793cac28ddb404f9fb8137e731a7b6dff12',5969786)
 base_caller=json.loads(base_caller_raw);assert base_caller['modules']==context['modules']
 helper=checked(read(HELPER/'RemainingSeedStepComposition_SOURCE01.lean'),'8001ed3efca074affc770fba9be57f3478734c8a','7656d8afef12e68f295b20cf143c78d250f95263071fbc54389997004b9f8aac',1176)
 result_raw=checked(read(GEN/'REPAIRED_RESULT.json'),'57683874857a555efbb1944efdb351ed4f0e3baa','31a7999e9e55fc2f15fab6f928dcbafe65d2e03222f4394ef2ce92b08dfcc4c5',196954)
 result=json.loads(result_raw);repair=result['source'];rp=identity(repair)
 assert {k:rp[k] for k in ('sha256','bytes')}==result['source_identity']=={'sha256':'82a3a0100b68bdce062bf1dc0bb7ef558c389f959fa34e7f1f566539126e05bd','bytes':90824}
 assert result['native_acceptance'] is None and result['module']==M1 and result['endpoints']==[E1]
 assert re.findall(r'^import (\S+)\s*$',repair,re.M)==[M0]
 assert len(re.findall(r'^#check explicit_step[0-4]\s*$',repair,re.M))==80
 assert len(re.findall(r'^#check explicit_five_scan\s*$',repair,re.M))==16
 assert re.findall(r'^#print axioms (\S+)\s*$',repair,re.M)==[E1]
 original=read(GEN/'inputs/original.txt')
 ops=result['delta']['operations'];forward=original.encode('utf-16-le');reverse=repair.encode('utf-16-le')
 assert len(ops)==17 and result['delta']['coordinate_system']=='UTF-16 code units'
 for e in reversed(ops):
  # Validate actual returned source edits without invoking the repair generator.
  a=2*e['start_utf16'];b=2*e['end_utf16'];old=e['old_text'].encode('utf-16-le');new=e['new_text'].encode('utf-16-le')
  assert forward[a:b]==old;forward=forward[:a]+new+forward[b:]
  a=2*e['new_start_utf16'];b=2*e['new_end_utf16']
  assert reverse[a:b]==new;reverse=reverse[:a]+old+reverse[b:]
  for label in ('old','new'):
   p=identity(e[label+'_text']);assert {k:p[k] for k in ('sha256','bytes')}==e[label+'_identity']
 assert forward.decode('utf-16-le')==repair and reverse.decode('utf-16-le')==original
 assert result['delta']['forward_exact'] and result['delta']['inverse_exact']
 sources={M0:helper,M1:repair};source_pins={m:identity(s) for m,s in sources.items()}
 assert all(m not in context['modules'] for m in ORDER)
 reached=set()
 def visit(m):
  if m in reached:return
  assert m in context['modules'];reached.add(m)
  for d in context['modules'][m]['imports']:
   if d.startswith('P196.'):visit(d)
 visit(LOOKUP);assert len(reached)==194
 closure={'schema':'p196-seed-repair-pilot-accepted-closure-v1','accepted_context':base_caller['accepted_context'],'target_order':ORDER,'direct_imports':{M0:[LOOKUP],M1:[M0]},'accepted_dependency_count':194,'modules':{m:context['modules'][m] for m in sorted(reached)},'accepted_proof_calls':0}
 wrapper=checked(read(BASE/'restore_accepted538.py'),'7f9cab992512a81cfce09257a93ded9320bb77f4','739b2fdaccb0d3dbf478567e64833ea443ae419b393028256a25418790bab523',17648)
 copy_base=json.loads(read(BASE/'COPY_PLAN.json'));cp=copy.deepcopy(copy_base)
 cp['cohorts']={LANE:{'target_order':ORDER,'audit_count':2}}
 cp['current_output_prefix']=PREFIX
 cp['scope']='Copy the unchanged original538 pairs; stage only new composition helper and repaired failed seed block.'
 original_roots=[]
 def roots(x):
  if isinstance(x,dict):
   if isinstance(x.get('original_output'),str):original_roots.append(x['original_output'])
   for y in x.values():roots(y)
  elif isinstance(x,list):
   for y in x:roots(y)
 roots(base_caller);roots(cp)
 new_output='/home/runner/work/_temp/'+PREFIX+LANE;assert new_output not in original_roots
 base_gate=read(BASE/'gate.py')
 gate=replace(base_gate,"DIR = REPO / 'research/ci/d13_query13_completion'","DIR = REPO / '"+PKG+"'")
 for name,value in [('TARGET_SOURCE_PINS',{m:p['sha256'] for m,p in source_pins.items()}),('TARGET_ENDPOINTS',ENDPOINTS),('TARGET_AUDIT_NAMESPACES',NAMESPACES),('LANE_TARGETS',{LANE:ORDER})]:gate=assign(gate,name,value)
 gate=replace(gate,"'d13-query13-completion-'",repr(PREFIX))
 gate=replace(gate,"        # Every new source prints exact fully qualified selectors in its pinned namespace.\n        assert row['audit_namespace'] == TARGET_AUDIT_NAMESPACES[module]\n        full = names\n","        # Qualify only simple local names; exact full endpoint equality remains required.\n        assert row['audit_namespace'] == TARGET_AUDIT_NAMESPACES[module]\n        full = [TARGET_AUDIT_NAMESPACES[module] + '.' + n if '.' not in n else n for n in names]\n")
 fnames=['sha','utc','atomic','query','imports','run','audit_axioms','download_pinned_artifact','verify_input_files','run_targets'];fo=functions(base_gate);fn=functions(gate)
 assert all(fo[n]==fn[n] for n in fnames);same={n:identity(fn[n]) for n in fnames}
 old_tuple="('certificate010', 'certificate011', 'certificate012', 'certificate013', 'certificate014', 'certificate015', 'certificate016', 'certificate017', 'certificate018', 'certificate019', 'certificate020', 'certificate021', 'certificate022', 'certificate023')"
 report=read(BASE/'make_report.py')
 for a,b in [(old_tuple,repr((LANE,))),("'d13-query13-completion-'",repr(PREFIX)),("'reports/research/Query13Completion/'",repr(REPORT)),("'research/ci/d13_query13_completion'",repr(PKG))]:report=replace(report,a,b)
 pub=read(BASE/'publish_lane.py')
 for a,b,n in [("'research/d13-query13-completion-ci'",repr(BRANCH),1),(old_tuple,repr((LANE,)),2),("'reports/research/Query13Completion/'",repr(REPORT),1),("'d13-query13-completion-'",repr(PREFIX),1),('Record actual missing Query13 certificate ','Record actual Query13 seed-repair pilot ',1)]:pub=replace(pub,a,b,n)
 for s in [gate,report,pub]:ast.parse(s)
 controller={'schema':'p196-seed-repair-pilot-controller-delta-v1','baseline_tree':BASE_TREE,'files':{'gate.py':delta(base_gate,gate),'make_report.py':delta(read(BASE/'make_report.py'),report),'publish_lane.py':delta(read(BASE/'publish_lane.py'),pub)},'unchanged_proof_functions':same,'unchanged_copy538':identity(wrapper),'target_order':ORDER,'audits':2,'native_invocations':0}
 failure={'status':'ORIGINAL_FAILED_UNACCEPTED_SOURCE_PRESERVED','run_id':51857425442,'run_attempt':1,'job_id':160324279144,'source_commit':'726a83dbfee82cc19a62ad5e412ff73d80828457','receipt_commit':'baae514f1990c19900dafd664411e95f493fe6fe','full_intake':{'blob':'1032c3c8c5e8ead721290a6b90b0ab860455f42b','sha256':'ec2796e26de465df92c80f56fbc457d1600caf13a495af66973040caa0cdbfd7','bytes':64540},'strict_log':{'blob':'af0b90964f39a52f7c348ea6bc6ac0e0777ad566','sha256':'1d585ca2457f796085080a27322dcd6d72331a0c7c93241d4a9ac6067ede21bd','bytes':36},'exit_code':-6,'seconds':31.63,'diagnostic':'Stack overflow; no source line or leaf hotspot identified.','accepted_preceding_rows':3,'unstarted_later_targets':12,'re_intake_here':False}
 manifest={'schema':'p196-seed-repair-pilot-source-v1','status':'SOURCE_GENERATED_NATIVE_PENDING','targets':[{'module':m,'source':source_pins[m],'imports':[LOOKUP] if m==M0 else [M0],'endpoints':ENDPOINTS[m]} for m in ORDER],'original_failed_source':result['input_pins']['original'],'first_result':identity(result_raw),'source_delta':identity(enc(result['delta'])),'generator':{'blob':'985b09496df8a6f7d9f18c6d503557260dbf5bda','sha256':'645d73a8190db891d36c7f5038f353feb86e343f4fbb1ac256807fee5f49fc9d','bytes':13192},'root_generator_review':{'blob':'8fc1878ff97b4f7e15b31852b473493d704e3638','sha256':'6139e569cf5669eef7eb0f1a8126b034e06f20aacfc39f9be9550b9ac6503347','bytes':1963},'root_first_result_commit':'b59dd746cfda844a403227e052761846c61a5432','generation_invocations':1,'generation_invocations_here':0,'original_failure':failure,'counts':result['counts'],'scope':SCOPE}
 texts={'gate.py':gate,'make_report.py':report,'publish_lane.py':pub,'COPY_PLAN.json':enc(cp),'ACCEPTED_CLOSURE.json':enc(closure),'CONTROLLER_DELTA.json':enc(controller),'SOURCE_MANIFEST.json':enc(manifest),'SOURCE_DELTA.json':enc(result['delta']),'ORIGINAL_FAILURE.json':enc(failure),'audits/RemainingSeedStepComposition.txt':E0+'\n','audits/RemainingSeedsBlock000.txt':E1+'\n'}
 for m,s in sources.items():texts['sources/'+m.replace('.','/')+'.lean']=s
 caller=copy.deepcopy(base_caller)
 caller.update(schema='p196-query13-seed-repair-pilot-plan-v1',status='PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT',branch=BRANCH,parent_commit=PARENT,lane=LANE,target_order=ORDER,targets={},files=copy.deepcopy(context['files']),controller_sha256=identity(gate)['sha256'],target_reachable_project_dependencies=sorted(reached),target_reachable_project_dependency_count=194,scope=SCOPE)
 caller['historical_completion_source_split']=caller['source_split'];caller['historical_completion_source_factoring']=caller['current_source_factoring']
 caller['copy_plan']=pin(PKG+'/COPY_PLAN.json',texts['COPY_PLAN.json'])
 caller['source_split']={'version':'seed000-five-separated-steps-source02','target_count':2,'audits':2,'source_manifest':pin(PKG+'/SOURCE_MANIFEST.json',texts['SOURCE_MANIFEST.json']),'all_arrays_unchanged':True,'original16_seed_statements_unchanged':True,'diagnostic_checks':96}
 caller['current_source_factoring']={'generator':manifest['generator'],'first_result':manifest['first_result'],'source_delta':pin(PKG+'/SOURCE_DELTA.json',texts['SOURCE_DELTA.json']),'controller_delta':pin(PKG+'/CONTROLLER_DELTA.json',texts['CONTROLLER_DELTA.json']),'native_status':'NOT_STARTED','target_count':2,'imported_audits':2,'accepted_dependencies':538,'original_failure':failure}
 for m in ORDER:
  p=source_pins[m];src='sources/'+m.replace('.','/')+'.lean'
  caller['targets'][m]={'source':src,'object':'lib/'+m.replace('.','/')+'.olean','source_sha256':p['sha256'],'source_bytes':p['bytes'],'source_blob':p['blob'],'imports':[LOOKUP] if m==M0 else [M0],'endpoints':ENDPOINTS[m],'audit_namespace':NAMESPACES[m],'public_source_path':PKG+'/'+src}
  caller['files'][src]={'sha256':p['sha256'],'bytes':p['bytes']}
 for name,s in texts.items():caller['public_files'][PKG+'/'+name]={k:v for k,v in identity(s).items() if k!='blob'}
 assert len(caller['files'])==1258 and caller['modules']==base_caller['modules']
 assert all(caller['public_files'][k]==v for k,v in base_caller['public_files'].items())
 caller_raw=enc(caller);texts['source_pins_'+LANE+'.json']=caller_raw
 # Workflow, receipts and independent metadata are appended below.
 workflow=read(BASE/'workflow.yml')
 for a,b,n in [('research-d13-query13-completion-ci','research-d13-query13-seed-repair-pilot-ci',3),('research/d13-query13-completion-ci',BRANCH,2),('research/ci/d13_query13_completion',PKG,5),('research/checkpoints/d13-query13-completion','research/checkpoints/d13-query13-seed-repair-pilot',1)]:workflow=replace(workflow,a,b,n)
 workflow=workflow.replace('d13-query13-completion-',PREFIX)
 match=re.search(r'        include:\n(.*?)    runs-on:',workflow,re.S);assert match
 matrix="        include:\n          - lane: "+LANE+"\n            pins: '"+identity(caller_raw)['sha256']+"'\n"
 workflow=workflow[:match.start()]+matrix+workflow[match.end()-len('    runs-on:'):]
 for a,b in [('a2f9154d9edbc65cc5c504fa954410acd54500483508235222f11f396b43039d',identity(report)['sha256']),('f0ce1b0c3765cd2f145e342b96b296fdbe033c1aac20c9593117c93b33e714a0',identity(pub)['sha256']),('798ada0c8c91fd668bfadc9402edfeffb0bb5754d14fd2b84e9d1ac451a29a4c',identity(texts['CONTROLLER_DELTA.json'])['sha256']),('Verify only this bounded missing-certificate cohort','Verify only the new composition and repaired seed block')]:workflow=replace(workflow,a,b)
 texts['workflow.yml']=workflow;texts['WORKFLOW_DELTA.json']=enc(delta(read(BASE/'workflow.yml'),workflow))
 texts['PINS_DELTA.json']=enc({'schema':'p196-seed-repair-pilot-caller-delta-v1','prior':identity(base_caller_raw),'current':identity(caller_raw),**json_delta(base_caller,caller)})
 texts['COPY_PLAN_DELTA.json']=enc({'schema':'p196-seed-repair-pilot-copy-plan-delta-v1','prior':identity(read(BASE/'COPY_PLAN.json')),'current':identity(texts['COPY_PLAN.json']),**json_delta(copy_base,cp),'groups_and_accepted_custody_unchanged':True})
 static={'schema':'p196-seed-repair-pilot-static-preparation-v1','status':'STATIC_ONLY_NATIVE_PENDING','context':identity(context_raw),'counts':{'accepted_modules':538,'accepted_files':1256,'new_targets':2,'audits':2,'input_files':1258,'reachable_accepted_modules':194,'preserved_public_pins':len(base_caller['public_files']),'current_public_pins':len(caller['public_files'])},'unchanged_proof_functions':same,'unchanged_restoration_helper':identity(wrapper),'current_output_root':new_output,'original_output_roots':sorted(set(original_roots)),'output_collision_absent':True,'caller_status_matches_gate':True,'syntax_only_python_asts':['gate.py','make_report.py','publish_lane.py'],'diagnostic_checks':96,'native_invocations':0,'monitor_evaluations':0,'helper_invocations':0,'object_decodes':0,'generator_invocations_here':0,'ref_actions':0}
 texts['STATIC.json']=enc(static)
 for name,s in texts.items():p=out/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
 summary={'directory':str(out),'package':PKG,'branch':BRANCH,'lane':LANE,'parent':PARENT,'basis_tree':BASE_TREE,'counts':static['counts'],'source_bindings':source_pins,'files':[pin(PKG+'/'+name,s) for name,s in texts.items()],'status':'STATIC_ONLY_PENDING_EXTERNAL_CONTROL_REVIEW','native_activation_permitted':False}
 (out/'BUILD_SUMMARY.json').write_text(enc(summary))
 print(enc({k:v for k,v in summary.items() if k not in ['files','source_bindings']}))

if __name__=='__main__':main()
