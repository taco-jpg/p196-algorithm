async function publishMainAdmittedNative(scope,rootPath,fullInterfaces){
const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),key="root797_main_root"+scope+"_accepted_publication",json=x=>JSON.stringify(x,null,2)+"\n";
const mainRoute=load("root797_main_route_state");
if(!mainRoute||mainRoute.schema!=="p196-root797-main-cas-route-state-v1"||mainRoute.enabled!==true||mainRoute.repository!=="taco-jpg/p196-algorithm"||mainRoute.branch!=="main"||mainRoute.ref!=="refs/heads/main"||typeof mainRoute.expected_sha!=="string"||!/^[0-9a-f]{40}$/.test(mainRoute.expected_sha)||typeof mainRoute.base_tree_sha!=="string"||!/^[0-9a-f]{40}$/.test(mainRoute.base_tree_sha))throw Error("Missing explicit reviewed main route binding");
if(load(key+"_published")){const done=load(key+"_published");if(done.branch!=="main"||done.route_ref!=="refs/heads/main")throw Error("Cached admission publication is not main");return done;}
if(load(key+"_candidate"))throw Error("Resume existing publication candidate without repeating charge");
const mainPrep=load("root"+scope+"_reviewed_preparation_published");
if(!mainPrep||mainPrep.branch!=="main"||mainPrep.route_ref!=="refs/heads/main"||typeof mainPrep.commit!=="string"||!/^[0-9a-f]{40}$/.test(mainPrep.commit))throw Error("Admission requires the actual main-route preparation");
if(!load(key+"_prepared")){
const a=load("root"+scope+"_root_component_admission"),d=load("root"+scope+"_decoded_native"),r=load("root"+scope+"_actual_receipt"),raw=load("root"+scope+"_actual_receipt_raw"),cf=load("root"+scope+"_controller_files"),spec=load("root"+scope+"_native_run_binding"),t=load("root"+scope+"_exact_target_specs")[0];
if(!a||a.root_independent_checks.some(x=>!x.pass)||!d.transport_verified||a.component_status!=="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT")throw Error("No actual admission");
if(!Array.isArray(fullInterfaces)||fullInterfaces.length!==t.literal_declarations)throw Error("Missing full arities");
const module=a.module,modulePath=module.split(".").join("/"),obj=d.files.find(x=>x.role==="admitted_leaf_object"),rec=d.files.find(x=>x.role==="complete_public_receipt");
if(d.files.filter(x=>x.role==="admitted_leaf_object").length!==1||raw!==rec.body)throw Error("Incomplete original evidence");
const ledger=load("root516_current_prior_accounting"),cp=load("root516_current_checkpoint"),costKey="unique_native"+scope+"_reconciliation";
if(ledger[costKey]||Object.entries(ledger).some(([k,v])=>k.includes("reconciliation")&&v?.run_id===spec.run_id)||cp.current_accepted_components["native"+scope])throw Error("Duplicate charge or admission");
function addDecimal(a,b){if(!/^\d+(?:\.\d+)?$/.test(a)||!/^\d+(?:\.\d+)?$/.test(b))throw Error("Invalid exact seconds");const [ai,af=""]=a.split("."),[bi,bf=""]=b.split("."),n=Math.max(af.length,bf.length),q=10n**BigInt(n),z=BigInt(ai)*q+BigInt(af.padEnd(n,"0")||"0")+BigInt(bi)*q+BigInt(bf.padEnd(n,"0")||"0");return n?z/q+"."+String(z%q).padStart(n,"0"):String(z);}
const before=ledger.all_column50_known_lower_bound_seconds,charge=r.current_runner_charge_seconds,after=addDecimal(before,charge);
const cost={schema:"p196-root-unique-native"+scope+"-charge-v1",run_id:spec.run_id,prior_known_lower_bound_seconds:before,actual_whole_wrapper_seconds:charge,new_known_lower_bound_seconds:after,complete_public_receipt:rec.identity,original_receipt:d.manifest.original_receipt,all_leaf_seconds_included_not_added_separately:true,reported_cumulative_total_not_added:r.all_column50_known_lower_bound_seconds,exact_total_seconds:null,old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"};
a.current_root_unique_cost=cost;a.current_source_control_publication=load("root"+scope+"_reviewed_preparation_published").commit;
const files={},add=(p,s)=>{files[rootPath+"/"+p]=s;};
add("LEAN_VERIFICATION.redacted.json",raw);add("ROOT_COMPONENT_ADMISSION.json",json(a));add("PUBLIC_TRANSPORT_MANIFEST.json",json(d.manifest));add("UNIQUE_RUN_COST.json",json(cost));
for(const x of d.files.filter(x=>["compile_log","default_replay_log","full_literal_audit_log"].includes(x.role)))add(x.path,x.body);
const parts=obj.parts.map(p=>{const path=rootPath+"/objects_encoded/"+module+".part"+String(p.order).padStart(3,"0")+".b64.txt";files[path]=p.body;const{body,...identity}=p;return{...identity,path};});
const transport={schema:"p196-original-object-base64-custody-v1",module,encoding:"base64",original_object:obj.identity,parts,decoding:"Concatenate base64 text parts in order then decode; nonfinal parts have no padding.",verified_roundtrip:true,original_native_run_id:spec.run_id,no_native_rerun:true};
add("OBJECT_TRANSPORT.json",json(transport));
for(const s of [".lean","Audit.lean"])add("source/"+modulePath+s,cf["source/"+modulePath+s+".txt"]);
const source=H.fingerprint(cf["source/"+modulePath+".lean.txt"]),audit=H.fingerprint(cf["source/"+modulePath+"Audit.lean.txt"]);
ledger[costKey]=cost;ledger.all_column50_known_lower_bound_seconds=after;ledger.known_lower_bound_seconds=after;
ledger.current_other_in_flight_runs=ledger.current_other_in_flight_runs.filter(x=>x.scope!==scope&&x.run_id!==spec.run_id);
cp.current_accepted_components["native"+scope]={scope,module,status:a.component_status,native:spec,path:rootPath,admission:H.fingerprint(files[rootPath+"/ROOT_COMPONENT_ADMISSION.json"]),complete_public_receipt:rec.identity,object:obj.identity,object_transport:H.fingerprint(files[rootPath+"/OBJECT_TRANSPORT.json"]),whole_wrapper_seconds:charge,source,audit,full_interfaces:fullInterfaces,source_queries:t.source_queries.length,audit_queries:t.audit_queries.length,native_intake_checks:a.root_independent_checks.length,publication:"SELF_AT_PUBLICATION"};
cp.pending_actual_runs=cp.pending_actual_runs.filter(x=>x.scope!==scope&&x.run_id!==spec.run_id);
cp.current_accepted_increment=cp.current_accepted_components["native"+scope];
if(scope==="237r1"){cp.source237_repair01_current.native=true;cp.source237_repair01_current.status="ADMITTED_ACTUAL_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT";cp.source237_current.current_native_result={scope,status:"ADMITTED",run_id:spec.run_id,head:spec.head};}
if(scope==="240r1"){cp.source240_repair01_current.native=true;cp.source240_repair01_current.status="ADMITTED_ACTUAL_COMPILE_DEFAULT_REPLAY_FULL_LITERAL_AUDIT";}
cp.known_current_lower_bound_seconds=after;cp.p196_status="UNRESOLVED";cp.coordination_cursor=load("root198_serotine_cursor");
files["research/checkpoints/root516-current/CHECKPOINT.json"]=json(cp);files["research/checkpoints/root516-current/ACCOUNTING.json"]=json(ledger);files["research/checkpoints/root797-main-route-helpers01/PUBLISH_ADMITTED_NATIVE_MAIN.js"]=load("root797_main_publish_admitted_native_code")+"\n";
store("root"+scope+"_unique_cost",cost);store("root"+scope+"_object_transport",transport);store("root516_current_prior_accounting",ledger);store("root516_current_checkpoint",cp);store("root198_current_known_lower_bound",after);
store(key+"_prepared",{files,rootPath,fullInterfaces,cost});
}
const p=load(key+"_prepared"),published=await eval("("+load("root797_main_publish_reviewed_files_code")+")")(key,p.files,"P196: admit exact corrected "+scope+" compile same-object replay and full literal audit");
const cp=load("root516_current_checkpoint");cp.current_accepted_components["native"+scope].publication=published.commit;store("root516_current_checkpoint",cp);store("root"+scope+"_accepted_publication",published);
return{...published,scope,known_lower_bound:p.cost.new_known_lower_bound_seconds,whole_charge:p.cost.actual_whole_wrapper_seconds};
}
