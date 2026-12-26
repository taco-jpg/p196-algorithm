"""Exact000 source core: original83/one module/full2; native entry requires genuine separately bound authority."""
import argparse 
from io import BytesIO 
import zipfile 
import copy 
import hashlib 
import json 
import os 
from pathlib import Path 
import re 
import signal 
import sys 
import time 
sys .dont_write_bytecode =True 
CONTROL_DIR =Path (__file__ ).resolve ().parent 
for control_name ,control_sha in (("original_gate.py","74e1e8bd962819ef1c4dc9e556765dba5c01b45d3e6429c2fb03e50870300bee"),("intake.py","22d0a5d09af330409a0a5c151e2a32f2105a6a2decf98dbb52e4d76f87e075c9"),("prefix83_intake_adapter.py","8f79ce6fca8d64d88433589576b97dc1975230f6a54c1cb7d09035124c5316e2"),("native_authority_adapter.py","8ef539c2f1cb24b1fb09052234c4398876b1ab90179c85a31a4fe738f5f2f42b"),):
 control_path =CONTROL_DIR /control_name 
 if control_path .is_symlink ()or hashlib .sha256 (control_path .read_bytes ()).hexdigest ()!=control_sha :
  raise ValueError ("Original reviewed control changed before import: "+control_name )
sys .path .insert (0 ,str (CONTROL_DIR ))
import original_gate as original 
import prefix83_intake_adapter as host_admission 
import native_authority_adapter as native_authority 
io =original .io 
need ,read ,sha ,load ,save =io .need ,io .read ,io .sha ,io .load ,io .save 
utc ,defer_interrupts =original .utc ,original .defer_interrupts 
environment ,audit =original .environment ,original .audit 
AS_LIMIT ,MODULE_BUDGET =original .AS_LIMIT ,original .MODULE_BUDGET 
CONTRACT_SHA ='48e824abaf1da4ca8bd0afaa6a07b08108df4fb2a7105c7bc318d34cba4030fc'
RUNTIME_ROOT =Path ('/workspace/scratch/075963184f49/manager88_k1_loaded11_gate/runtime')
ROOT =Path (__file__ ).resolve ().parent .parent 
def scope_digest (c ):
 raw=read(CONTROL_DIR/'evidence/SCOPE_CORE.json')
 need(sha(raw)=='d7d3a235e032cd479daeaa8385d02311228f7a5c0992826fecaf5e423cbedaaf','Literal reviewed scope changed')
 value=io.decode(raw)
 need(value=={k:c[k] for k in ('targets','accepted_imports','same_witness_contract')},'Literal scope projection changed')
 return sha(raw)
def packet(args,require_bound=True):
 c=load(args.packet/'input-manifest.json',args.expected_manifest)
 need(c['schema']=='manager257-exact000-disabled-native-1-2-v1','Wrong distinct exact000 contract')
 records={r['path']:r for r in c['files']}
 need(len(records)==len(c['files']) and io.inventory(args.packet)==set(records)|{'input-manifest.json'},'Closed exact000 packet inventory mismatch')
 for name,row in records.items():
  data=read(io.member(args.packet,name))
  need(len(data)==row['bytes'] and sha(data)==row['sha256'],'Closed packet member changed: '+name)
 contract=load(args.packet/'evidence/input-contract.json',CONTRACT_SHA)
 need(contract['schema']=='manager257-exact000-source-input-contract-v1','Wrong source contract schema')
 for key,value in contract.items():
  if key not in ('schema','source_scope_sha256','original196_decided'):
   need(c[key]==value,'Fixed exact000 source/input contract changed: '+key)
 need(c['native_scope_sha256']==contract['source_scope_sha256'] and c['p196_decided']==contract['original196_decided'] is False,'Source scope or unresolved196 boundary changed')
 need(c['accepted_imports']==host_admission.projected_rows(host_admission.file_json(args.packet,c['original83_metadata_record'])),'Exact original83 metadata projection changed')
 need(type(c['activation_enabled']) is bool and c['accepted_input_count']==83 and c['new_module_count']==1 and c['endpoint_count']==2 and c['full_audit_argument_count']==28 and c['new_native_stage_count_max']==3 and c['old_dependency_builds']==c['old_dependency_replays']==0 and c['allowed_axioms']==sorted(io.ALLOWED),'Wrong exact000 counts/native policy')
 need(c['canonical_gate'] is False and c['canonical_ledger_mutations'] is False and c['canonical_activation'] is False and c['new_canonical_kernel_key'] is None and c['new_trace_sha256'] is None and c['new_canonical_keys']==[None],'Standalone scope cannot acquire canonical state')
 need(c['current_host_admission'] is None and c['native_authorization'] is None and c['workflow_run'] is None,'Live admission/authorization must remain external actual records')
 need(c['execution_authority']==contract['execution_authority'],'Fixed source owner/executor identity changed')
 native_authority.allocation(args,c,require_bound=require_bound)
 known={r['module'] for r in c['accepted_imports']}
 need(len(known)==83 and len(c['targets'])==1 and sum(len(t['endpoints']) for t in c['targets'])==2,'Wrong83-input/one-target endpoint count')
 for row in c['accepted_imports']:
  need(set(row['imports'])<=known|{'Std'},'Unclosed accepted dependency')
 for t in c['targets']:
  need(t['module'] not in known and set(t['imports'])<=known|{'Std'},'Unknown, repeated, or non-topological target')
  source=read(io.member(args.packet,t['packet_source_path']));text=source.decode()
  need(len(source)==t['source_bytes'] and sha(source)==t['source_sha256'],'Reviewed exact000 source changed')
  need(re.findall(r'(?m)^import\s+([^\n]+)$',text)==t['imports'],'New source import order changed')
  for name,decl in t['expected_public_declarations'].items():
   start=text.index('theorem '+name.rsplit('.',1)[-1]);stop=text.index(':=',start)
   need(text[start:stop].rstrip()==decl,'Complete public declaration changed')
  snippet=read(io.member(args.packet,t['audit_path']));audit_text=snippet.decode()
  need(len(snippet)==t['audit_bytes'] and sha(snippet)==t['audit_sha256'],'Full imported audit changed')
  need(re.findall(r'(?m)^#print axioms[^\n]*',audit_text)==t['expected_axiom_commands'],'Complete imported axiom commands changed')
  for value in t['expected_imported_types']+t['expected_audit_applications']:
   need(value in audit_text,'Complete imported audit type or application omitted')
  known.add(t['module'])
 need(sum(sum(t['full_audit_argument_counts']) for t in c['targets'])==28,'Full exact000 audit argument count changed')
 need(c['native_scope_sha256']==scope_digest(c),'Exact83/1/2 literal source scope digest changed')
 return c
io .packet =packet 
def resolved_accepted_rows (args ,c ):
 return copy .deepcopy (c ['accepted_imports'])
def final_grant_binding (c ,a ):
 return native_authority .final_binding (c ,a )
def authorize (args ,c ):
 return native_authority .authorize (args ,c ,audit ,Path (__file__ ))
def materialize_accepted (args ,c ):
 h =host_admission .validate (args .native_authorization ,c ,require_bound =True )
 rows =resolved_accepted_rows (args ,c )
 for row in rows :
  for kind in ('source','object'):
   raw =read (io .member (Path (h ['inputs_root']),row [kind +'_path']))
   need (len (raw )==row [kind +'_bytes']and sha (raw )==row [kind +'_sha256'],'Current83 admitted donor bytes changed')
   dest =io .member (args .inputs ,row [kind +'_path'])
   need (not dest .exists (),'Native input destination already exists')
   io .copy (raw ,dest )
 save (args .output /'accepted-input-materialization.json',{'status':'EXACT83_EXISTING_PAIRS_COPIED_WITHOUT_NATIVE_WORK','accepted_input_count':83 ,'accepted_imports':rows ,'host_admission_sha256':args .native_authorization ['host_admission_sha256'],'original83_metadata_sha256':c ['original83_metadata_sha256'],'old_compilations':0 ,'old_replays':0 ,'canonical_trace_or_key_created':False })
 return rows 
def runtime (args ):
 r =load (args .runtime_receipt ,args .expected_runtime_receipt )
 need (args .expected_runtime_receipt =="0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f"and r ["status"]=="PASS_EXACT_1492_REGULAR_FILES_AND_12_SYMLINKS_NO_NATIVE_EXECUTION"and r ["original_runtime_root"]==str (RUNTIME_ROOT )and r ["checker_source_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f","Pinned runtime provenance mismatch")
 need (args .toolchain ==RUNTIME_ROOT /"toolchain"and args .checker ==RUNTIME_ROOT /"checker/.lake/build/bin/lean4checker","Unpinned executable paths")
 records ={x ["path"]:x for x in r ["regular_files"]}
 links ={x ["path"]:x ["target"]for x in r ["symlinks"]}
 actual_files ,actual_links =set (),{}
 for p in RUNTIME_ROOT .rglob ("*"):
  name =p .relative_to (RUNTIME_ROOT .parent ).as_posix ()
  if p .is_symlink ():actual_links [name ]=os .readlink (p )
  elif p .is_file ():actual_files .add (name )
 need (len (records )==1492 and len (links )==12 and actual_files ==set (records )and actual_links ==links ,"Runtime tree changed")
 for name ,row in records .items ():
  raw =read (io .member (RUNTIME_ROOT .parent ,name ))
  need (len (raw )==row ["bytes"]and sha (raw )==row ["sha256"],"Runtime file changed: "+name )
 need (sha (read (args .toolchain /"bin/lean"))==original .LEAN_SHA and sha (read (args .checker ))==original .CHECKER_SHA and not (args .toolchain /"lib/lean/P196").exists (),"Runtime binary/project-shadow mismatch")
 return {"status":"PASS_EXACT_READ_ONLY_RUNTIME","regular_file_count":1492 ,"symlink_count":12 ,"receipt_sha256":args .expected_runtime_receipt ,"shared_runtime_writes":0 }
def context (args ,c ,generated ):
 inputs =load (args .inputs /"input-context.json")
 need (inputs ["status"]=="EXACT_ACCEPTED83_INPUTS_READY"and inputs ["manifest_sha256"]==args .expected_manifest and inputs ["canonical_gate"]is False and not inputs ["native_invocations"],"Unaccepted input context")
 actual_rows ={r ["module"]:r for r in inputs ["accepted_imports"]}
 need (len (actual_rows )==len (inputs ["accepted_imports"])==83 ,"Accepted83 context count/duplicates changed")
 need (set (actual_rows )=={r ["module"]for r in resolved_accepted_rows (args ,c )},"Input context scope mismatch")
 expected_objects =set ()
 for row in resolved_accepted_rows (args ,c ):
  actual =actual_rows [row ["module"]]
  need (all (actual [k ]==v for k ,v in row .items ()),"Input provenance changed")
  for kind in ("source","object"):
   raw =read (io .member (args .inputs ,row [kind +"_path"]))
   need (sha (raw )==row [kind +"_sha256"]and len (raw )==actual [kind +"_bytes"],"Accepted input bytes changed: "+row ["module"])
  expected_objects .add (row ["object_path"])
 for target in c ["targets"]:
  src =io .member (args .inputs ,target ["source_path"])
  raw =read (src )
  need (sha (raw )==target ["source_sha256"]and len (raw )==target ["source_bytes"],"New source changed")
  obj =src .with_suffix (".olean")
  if target ["module"]in generated :
   need (sha (read (obj ))==generated [target ["module"]]["object_sha256"],"New object changed between stages")
   expected_objects .add (obj .relative_to (args .inputs ).as_posix ())
  else :
   need (not obj .exists (),"New object preexists its fresh compile")
 actual_objects =set ()
 for path in (args .inputs /"lean").rglob ("*"):
  need (not path .is_symlink (),"Project symlink")
  if path .is_file ()and path .suffix ==".olean":
   actual_objects .add (path .relative_to (args .inputs ).as_posix ())
  need (path .suffix !=".trace"and path .name !="kernel-replay-ok.json","Canonical state forbidden in standalone root")
 need (actual_objects ==expected_objects ,"Undeclared or missing project object")
 return {"status":"EXACT_INPUT_AND_GENERATED_OBJECTS_UNCHANGED","accepted_input_count":83 ,"generated_object_count":len (generated ),"input_context_sha256":sha (read (args .inputs /"input-context.json")),"sole_project_LEAN_PATH":str (args .inputs /"lean"),"generated":generated }
class Gate (original .Gate ):
 def __init__ (self ,args ,c ):
  self .args ,self .c =args ,c 
  self .cpu =min (os .sched_getaffinity (0 ))
  self .receipt ={'schema':'p196-exact000-one-module-two-endpoint-result-v1','status':'RUNNING','started_at_utc':utc (),'local_attempt_id':args .attempt_id ,'manifest_sha256':args .expected_manifest ,'native_scope_sha256':c ['native_scope_sha256'],'runtime_receipt_sha256':args .expected_runtime_receipt ,'execution_authority':c ['execution_authority'],'source_owners':[82 ],'native_task_id':args .native_authorization ['native_task_id'],'native_task_fence':args .native_authorization ['native_fence'],'native_allocation_event':args .native_authorization ['native_allocation_event'],'actual_current_scope_event':args .native_authorization ['current_scope_event'],'actual_priority_order_event':args .native_authorization ['priority_order_event'],'final_grant_event':args .native_authorization ['final_grant_event'],'final_grant_sha256':args .native_authorization ['final_grant_sha256'],'independent_review_sha256':args .native_authorization ['independent_review_sha256'],'current_host_admission_sha256':args .native_authorization ['host_admission_sha256'],'original83_metadata_sha256':c ['original83_metadata_sha256'],'accepted_input_count':83 ,'new_module_count':1 ,'endpoint_count':2 ,'old_dependency_builds':0 ,'old_dependency_replays':0 ,'canonical_gate':False ,'canonical_ledger_mutations':False ,'new_trace_sha256':None ,'new_canonical_kernel_key':None ,'p196_decided':False ,'modules':[],'resource_limits':{'address_space_bytes':AS_LIMIT ,'cpu_affinity':[self .cpu ],'module_proof_budget_seconds':MODULE_BUDGET ,'unconditional_cleanup_seconds_max':5 ,'total_per_module_proof_wall_seconds_upper_bound':1195 ,'LEAN_NUM_THREADS':1 }}
  self .persist ()
def run (args ,c ,gate ):
 native_authority.require_native_entry(args,c)
 runtime (args )
 env ,generated =environment (args ),{}
 lean =str (args .toolchain /"bin/lean")
 base =[lean ,"-j1","-DElab.async=false","-DwarningAsError=true"]
 for target in c ["targets"]:
  context (args ,c ,generated )
  io .packet (args )
  r ={"module":target ["module"],"status":"RUNNING","source_sha256":target ["source_sha256"],"source_bytes":target ["source_bytes"],"endpoints":target ["endpoints"],"stages":[],"canonical_gate":False ,"canonical_kernel_key":None ,"trace_sha256":None ,"input_context_sha256":sha (read (args .inputs /"input-context.json")),"previous_new_module_objects":dict (generated )}
  gate .receipt ["modules"].append (r )
  gate .persist ()
  src =io .member (args .inputs ,target ["source_path"])
  obj =src .with_suffix (".olean")
  stem =src .relative_to (args .inputs /"lean").with_suffix ("").as_posix ()
  deadline =time .monotonic ()+MODULE_BUDGET 
  try :
   gate .stage (r ,"compile",base +["-o",stem +".olean","-i",stem +".ilean","-c",stem +".c",stem +".lean"],env ,deadline )
   generated [target ["module"]]={"object_sha256":sha (read (obj )),"object_bytes":obj .stat ().st_size }
   r .update (generated [target ["module"]])
   save (args .output /target ["module"]/"after-compile.json",context (args ,c ,generated ))
   gate .stage (r ,"official-replay",[str (args .checker ),"--verbose",target ["module"]],env ,deadline )
   text =read (args .output /target ["module"]/"official-replay.log").decode ()
   need (re .findall (r"(?m)^replaying\s+(\S+)\s*$",text )==[target ["module"]],"Official checker must replay exactly this new module")
   save (args .output /target ["module"]/"after-replay.json",context (args ,c ,generated ))
   r ["same_object_official_replay"]=True 
   snippet =read (io .member (args .packet ,target ["audit_path"]))
   need (sha (snippet )==target ["audit_sha256"],"Audit snippet changed")
   audit_file =args .output /target ["module"]/"ImportedAudit.lean"
   io .copy (snippet ,audit_file )
   gate .stage (r ,"imported-audit",base +[str (audit_file )],env ,deadline )
   audit_text =read (args .output /target ["module"]/"imported-audit.log").decode ()
   r ["observed_axioms"]=audit (audit_text ,target ["endpoints"])
   save (args .output /target ["module"]/"after-audit.json",context (args ,c ,generated ))
   r .update (status ="PASS_SCOPED",imported_complete_type_ascriptions_passed =True ,predicate_body_printed =target ["predicate_type_and_body_print"],predicate_body_equality_separately_proved =False ,audit_sha256 =sha (snippet ))
  except BaseException as error :
   r .update (status ="FAILED_NOT_ACCEPTED",error ={"type":type (error ).__name__ ,"message":str (error )})
   raise 
  finally :
   with defer_interrupts ():
    r ["retained_generated_files"]=[]
    for suffix in (".olean",".ilean",".c"):
     file =src .with_suffix (suffix )
     if file .exists ():
      raw =read (file )
      r ["retained_generated_files"].append ({"path":file .relative_to (args .inputs ).as_posix (),"bytes":len (raw ),"sha256":sha (raw ),"accepted":r ["status"]=="PASS_SCOPED"})
    save (args .output /target ["module"]/"receipt.json",r )
    gate .persist ()
 gate .receipt .update (status ="PASS_SCOPED",accepted_new_module_count =1 ,audited_endpoint_count =2 ,project_dependency_input_count =83 )
 gate .persist ()
def main ():
 p =argparse .ArgumentParser (description =__doc__ )
 for n in ("packet","inputs","toolchain","checker","runtime-receipt","output","authorization"):
  p .add_argument ("--"+n ,type =Path ,required =True )
 for n in ("expected-manifest","expected-runtime-receipt","expected-authorization"):
  p .add_argument ("--"+n ,required =True )
 args =p .parse_args ()
 for k ,v in vars (args ).items ():
  if isinstance (v ,Path ):setattr (args ,k ,Path (os .path .abspath (v )))
 c =packet (args )
 a =authorize (args ,c )
 args .attempt_id =a ["attempt_id"]
 args .native_authorization =a 
 attempt =ROOT /"attempts"/args .attempt_id 
 need (args .inputs ==attempt /"inputs"and args .output ==attempt /"evidence"and not attempt .exists (),"Fresh isolated attempt required")
 before =runtime (args )
 attempt .mkdir (parents =True )
 args .inputs .mkdir ()
 args .output .mkdir ()
 io .copy (read (args .authorization ),args .output /"activation-authorization.json")
 for role in ("claim","independent_review","fresh_census","serialized_handoff","final_grant","host_admission","current_scope","priority_order"):
  io .copy (read (Path (a [role +"_path"])),args .output /(role +".json"))
 io .copy (read (args .packet /"input-manifest.json"),args .output /"input-manifest.json")
 allocation_path =c ['native_allocation_receipt']['path']
 for record in c ['files']:
  name =record ['path']
  if name .startswith ('evidence/')or name ==allocation_path :
   io .copy (read (io .member (args .packet ,name )),io .member (args .output ,name ))
 save (args .output /"runtime-before.json",before )
 accepted =materialize_accepted (args ,c )
 for target in c ["targets"]:
  io .copy (read (io .member (args .packet ,target ["packet_source_path"])),io .member (args .inputs ,target ["source_path"]))
 save (args .inputs /"input-context.json",{"status":"EXACT_ACCEPTED83_INPUTS_READY","manifest_sha256":args .expected_manifest ,"canonical_gate":False ,"native_invocations":0 ,"accepted_imports":accepted })
 progress =args .inputs /"lean"/"p196-prefix83-declaration-progress.jsonl"
 need (not progress .exists ()and not progress .is_symlink (),"Fresh declaration-progress file must be absent before native execution")
 save (args .output /"declaration-progress-before.json",{"schema":"manager181-prefix83-declaration-progress-before-v1","status":"ABSENT_BEFORE_FIRST_NATIVE_STAGE","path":str (progress ),"present":False ,"native_invocations":0 ,"source_sha256":c ["targets"][0 ]["source_sha256"]})
 gate =Gate (args ,c )
 interrupted_once =False 
 def interrupted (number ,frame ):
  nonlocal interrupted_once 
  if interrupted_once :return 
  interrupted_once =True 
  raise InterruptedError ("Received signal "+str (number ))
 signal .signal (signal .SIGTERM ,interrupted )
 signal .signal (signal .SIGINT ,interrupted )
 result =1 
 try :
  run (args ,c ,gate )
  result =0 
 except BaseException as error :
  gate .receipt .update (status ="FAILED_NOT_ACCEPTED",error ={"type":type (error ).__name__ ,"message":str (error )})
  print (type (error ).__name__ +": "+str (error ),file =sys .stderr ,flush =True )
 finally :
  with defer_interrupts ():
   try :
    save (args .output /"runtime-after.json",runtime (args ))
    packet (args )
   except BaseException as error :
    gate .receipt .update (status ="FAILED_NOT_ACCEPTED",postcheck_error ={"type":type (error ).__name__ ,"message":str (error )})
    result =1 
   gate .receipt ["finished_at_utc"]=utc ()
   gate .persist ()
 return result 
if __name__ =="__main__":
 sys .exit (main ())
