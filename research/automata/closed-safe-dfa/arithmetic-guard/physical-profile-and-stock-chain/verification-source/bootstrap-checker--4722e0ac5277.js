function reviewGuard28Bootstrap(input,H){
const rows=[];const eq=(label,a,b)=>rows.push({label,pass:H.equal(a,b)});const ok=(label,b)=>eq(label,!!b,true);
const {workflow,currentController,parentWorkflow,parentController,interfaceRaw,templateRaw,inverseRaw,pins}=input;
for(const [k,s] of Object.entries({workflow,currentController,parentWorkflow,parentController,interfaceRaw,templateRaw,inverseRaw}))eq("identity:"+k,H.textPin(s),pins[k]);
const d=JSON.parse(interfaceRaw),t=JSON.parse(templateRaw),v=JSON.parse(inverseRaw);
eq("inverse:before_text",v.before_utf8,parentWorkflow);eq("inverse:after_text",v.after_utf8,workflow);eq("inverse:before_pin",v.before,pins.parentWorkflow);eq("inverse:after_pin",v.after,pins.workflow);
let f=parentWorkflow;
for(let i=0;i<v.regions.length;i++){const r=v.regions[i],p=r.offset_utf16;
eq("inverse:forward_region:"+i,f.slice(p,p+r.before.length),r.before);eq("inverse:utf8_offset:"+i,H.textPin(f.slice(0,p)).bytes,r.offset_utf8);
ok("inverse:allowed_region:"+i,(r.before==="guard27"&&r.after==="guard28")||(r.before==="with40 copied providers and seven sources"&&r.after==="with41 copied providers and six sources")||(r.before==="Copy40 saved qualified providers, compile seven sources and audit91 types"&&r.after==="Copy41 saved qualified providers, compile six sources and audit67 types")||(r.before.startsWith("CONTROLLER_PIN=")&&r.after.startsWith("CONTROLLER_PIN=")));
f=f.slice(0,p)+r.after+f.slice(p+r.before.length);}
eq("inverse:forward_result",f,workflow);let rtext=workflow;
for(let i=v.regions.length-1;i>=0;i--){const r=v.regions[i],p=r.offset_utf16;eq("inverse:reverse_region:"+i,rtext.slice(p,p+r.after.length),r.after);rtext=rtext.slice(0,p)+r.before+rtext.slice(p+r.after.length);}
eq("inverse:reverse_result",rtext,parentWorkflow);
function def(s,n){const p=s.indexOf("def "+n+"(");if(p<0)throw Error(n);const re=/\ndef [A-Za-z_]/g;re.lastIndex=p+1;const m=re.exec(s);return s.slice(p,m?m.index+1:s.length);}
const g=def(currentController,"activation_guard"),old=def(parentController,"activation_guard");
eq("guard:literal_parent_except_filename",old.replaceAll("original-guard27-ACTIVATE.json","original-guard28-ACTIVATE.json"),g);
eq("workflow:full_controller_pin",JSON.parse(workflow.match(/CONTROLLER_PIN=(\{[^\n]+\})/)[1]),pins.currentController);
for(const [field,key] of [["controller","currentController"],["workflow","workflow"],["activation_template","templateRaw"]])eq("interface:primary:"+field,d.primary[field],pins[key]);
eq("interface:parent_controller",d.parent.controller,pins.parentController);eq("interface:parent_workflow",d.parent.workflow,pins.parentWorkflow);
for(const key of ["controller","workflow","authority","manifest","selection"])eq("template:"+key,t[key],d.primary[key]);
eq("template:stage_unbound",t.stage_commit,null);eq("template:retry",t.automatic_retry_allowed,false);eq("template:task",t.task,"root494839-original-guard28");
eq("interface:checkpoint",d.paths.checkpoint_root,"research/checkpoints/494839-original-guard28");eq("interface:workflow_path",d.paths.workflow_path,".github/workflows/research-494839-original-guard28-once.yml");eq("interface:activation_path",d.paths.activation_path,d.paths.checkpoint_root+"/ACTIVATE.json");eq("interface:no_activation",d.paths.activation_file_authored,false);
const ws={
read_only_permissions:"permissions:\n  contents: read\n  actions: read",main_push:"on:\n  push:\n    branches: [main]",exact_trigger:"      - research/checkpoints/494839-original-guard28/ACTIVATE.json",attempt_one:"if: github.run_attempt == 1",no_cancellation:"cancel-in-progress: false",bounded_job:"timeout-minutes: 360",
https_redirect:'if not newurl.startswith("https://"): raise RuntimeError("HTTPS redirect required")',token_removed_on_redirect:'if nxt is not None: nxt.remove_header("Authorization")',bounded_read:"raw=response.read(maximum+1)",bounded_size:"assert len(raw)<=maximum",bounded_time:"opener.open(req,timeout=60)",
activation_at_actual_commit:'act=get("contents/"+ACTIVATION_PATH+"?ref="+os.environ["GITHUB_SHA"],1024*1024)',activation_git_hash:'assert identity(activation_raw)["git_blob"]==act["sha"]',full_controller_identity:"assert identity(raw)==CONTROLLER_PIN",activation_controller_binding:'assert activation["controller"]==CONTROLLER_PIN',
temp_activation_write:'(root/"original-guard28-ACTIVATE.json").write_bytes(activation_raw)',temp_controller_write:'(root/"original-guard28-controller.py").write_bytes(raw)',exact_controller_exec:'run: python3 "$RUNNER_TEMP/original-guard28-controller.py"',artifact_always:"if: always()",artifact_root:"path: "+String.fromCharCode(36)+"{{ runner.temp }}/p196-original-guard28-"+String.fromCharCode(36)+"{{ github.run_id }}/",artifact_failure:"if-no-files-found: error",artifact_retention:"retention-days: 30"};
for(const [k,s]of Object.entries(ws))ok("workflow:"+k,workflow.includes(s));
const gs={actual_temp_read:'Path(os.environ["RUNNER_TEMP"])/"original-guard28-ACTIVATE.json"',uppercase_stage_controller:'CHECKPOINT_ROOT+"/CONTROLLER.py"',stage_authority:'CHECKPOINT_ROOT+"/AUTHORITY.json"',sole_activation_parent:'[p["sha"] for p in commit["parents"]]==[stage]',only_activation:'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH',added_activation_hash:'files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw)',first_workflow:'run["run_number"]==a["workflow_run_number"]==1',current_workflow:'run["path"]==WORKFLOW_PATH',stage_checks:'for path,pin in stage_files: check(content_at(path,stage),pin,"Prepared stage "+path)',freeze_gate:'PLAN_STATUS=="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"',authority_gate:'a["execution_authorized"] is True',whole_activation:'require(activation==expected,"Exact Root activation fields")'};
for(const[k,s]of Object.entries(gs))ok("guard:"+k,g.includes(s));
ok("guard:no_old_temp",!g.includes("original-guard27-ACTIVATE.json")&&!g.includes("original-guard26-ACTIVATE.json"));ok("workflow:no_old_temp",!workflow.includes("original-guard27-ACTIVATE.json")&&!workflow.includes("original-guard26-ACTIVATE.json"));ok("guard:no_lowercase_stage",!g.includes('CHECKPOINT_ROOT+"/controller.py"'));
ok("controller:disabled",currentController.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"'));ok("controller:output_root",currentController.includes('OUT=Path(os.environ["RUNNER_TEMP"])/("p196-original-guard28-"+os.environ["GITHUB_RUN_ID"])'));
for(const[k,x]of Object.entries({restored_qualified_objects:41,new_guard_sources:6,new_public_types:67,total_source_ordered_axioms:40,old_source_or_type_replays:0,new_external_archive_acquisitions:0}))eq("interface:count:"+k,d.counts[k],x);
eq("interface:five_freeze_fields",d.root_freeze_fields.length,5);eq("interface:execution_zero",Object.values(d.execution).every(x=>x===0),true);
return{schema:"P196_GUARD28_BOUNDED_BOOTSTRAP_DISTINCT_CHECKS_V1",count:rows.length,failures:rows.filter(x=>!x.pass),rows,execution:{workflow:0,controller:0,source:0,driver:0,provider:0,endpoint:0,archive:0,ref:0}};
}
