function independent231ControlReview(files,index){
const H=eval("(function(){"+load("root198_hash_helpers_code")+"})()"),checks=[];
const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});store("root231r2_current_peer_binding_checks",checks);if(!pass)throw Error(name);};
const eq=(a,b)=>H.canon(a)===H.canon(b),fpEq=(s,p)=>{if(typeof s!=="string"||!p)return false;const q=H.fingerprint(s);return ["bytes","sha256","git_blob_sha1"].every(k=>q[k]===p[k]);},j=p=>JSON.parse(files[p]);
const textDelta=j("EXACT_CONTROLLER_DELTA.json"),metadata=j("EXACT_METADATA_DELTA.json");
for(const kind of ["runner","workflow"]){
const path=kind==="runner"?"HOSTED_RUNNER.py":"HOSTED_WORKFLOW.yml.txt",before=files["history/executed231repair01/"+path],after=files[path],part=textDelta[kind];
ck(kind+" actual baseline whole identity",fpEq(before,part.before));ck(kind+" current whole identity",fpEq(after,part.after));
let forward=before,reverse=after;
for(const g of part.groups){ck(kind+" forward unique scope "+g.id,forward.split(g.before).length-1===g.occurrences);forward=forward.split(g.before).join(g.after);}
for(const g of [...part.groups].reverse()){ck(kind+" inverse unique scope "+g.id,reverse.split(g.after).length-1===g.occurrences);reverse=reverse.split(g.after).join(g.before);}
ck(kind+" full forward exact",forward===after);ck(kind+" full inverse exact",reverse===before);
}
const at=(o,path)=>path.reduce((a,k)=>a[k],o),has=(o,path)=>path.length?Object.hasOwn(at(o,path.slice(0,-1)),path.at(-1)):true;
const clone=x=>x===undefined?undefined:JSON.parse(JSON.stringify(x));
const put=(o,path,present,value)=>{if(!path.length){if(!present)throw Error("Absent root");return clone(value);}const p=at(o,path.slice(0,-1));if(present)p[path.at(-1)]=clone(value);else delete p[path.at(-1)];return o;};
const reorder=(o,path,keys)=>{const old=at(o,path);if(!eq(Object.keys(old).sort(),[...keys].sort()))throw Error("Key-order mismatch "+path.join("."));return put(o,path,true,Object.fromEntries(keys.map(k=>[k,old[k]])));};
let operationCount=0,orderCount=0;
for(const d of metadata.documents){
const beforeRaw=files["history/executed231repair01/"+d.path],afterRaw=files[d.path],a=JSON.parse(beforeRaw),b=JSON.parse(afterRaw);
ck(d.path+" prior whole bytes",fpEq(beforeRaw,d.before));ck(d.path+" current whole bytes",fpEq(afterRaw,d.after));
let forward=clone(a),reverse=clone(b);
for(const op of d.operations){if(has(a,op.path)!==op.before_present||has(b,op.path)!==op.after_present||(op.before_present&&!eq(at(a,op.path),op.before))||(op.after_present&&!eq(at(b,op.path),op.after)))throw Error("Operation mismatch "+d.path+":"+op.path.join("."));forward=put(forward,op.path,op.after_present,op.after);operationCount++;}
for(const op of [...d.operations].reverse())reverse=put(reverse,op.path,op.before_present,op.before);
for(const g of d.key_order_groups){forward=reorder(forward,g.path,g.after_keys);reverse=reorder(reverse,g.path,g.before_keys);orderCount++;}
ck(d.path+" every declared value operation exact",true,d.operations.length);
ck(d.path+" full forward byte-exact",JSON.stringify(forward,null,2)+"\n"===afterRaw);
ck(d.path+" full inverse byte-exact",JSON.stringify(reverse,null,2)+"\n"===beforeRaw);
}
ck("complete declared metadata delta",metadata.documents.length===11&&operationCount===354&&orderCount===22);
const input=j("INPUT_BINDINGS.json"),oldInput=j("history/executed231repair01/INPUT_BINDINGS.json"),act=j("ACTIVATION.TEMPLATE.json"),oldAct=j("history/executed231repair01/ACTIVATION.TEMPLATE.json"),queries=j("QUERY_EXPECTATIONS.json");
for(const [name,p] of Object.entries(input.pins)){const path=input.pin_paths[name];ck("operative input whole binding "+name,typeof path==="string"&&Object.hasOwn(files,path)&&fpEq(files[path],p),path);}
for(const field of ["resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification","count_joins"])ck("unchanged current "+field,eq(input[field],oldInput[field]));
for(const field of ["limits","runner_budget_seconds","provider_restoration","physical_custody_sha256","standard_pins_sha256","closed_manifest_pin"])ck("unchanged activation "+field,eq(act[field],oldAct[field]));
ck("fresh disabled authority",act.enabled===false&&act.activation_id===null&&act.approved_preparation_commit===null&&act.current_control_review_pin===null&&act.approved_task_id===null&&act.task===null);
ck("current owner and no consumed fence",eq(input.required_actual_actor,{owner:"bowen",agentNumber:797,task:null,fence:null,expiresAt:null}));
ck("input authority all absent",Object.values(input.authority).every(x=>x===null));
ck("immutable provider manifest exact",H.fingerprint(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).git_blob_sha1==="a466c54280cdc45914a67b4a02cd96fcc2800535");
ck("immutable historical identity exact",H.fingerprint(files["ACCEPTED_OBJECT_IDENTITIES_52.json"]).git_blob_sha1==="22d8cad491b35ace1f6bb29c0957dc94b5fc93aa");
ck("36 selected and52 history unchanged",eq(input.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
ck("current source exact final published repair",H.fingerprint(files["source/OneEightLow111SmallFourFiniteExit.lean.txt"]).git_blob_sha1==="f7d2a14756aa87a37946a174e4c14365c760da56");
ck("full audit unchanged",H.fingerprint(files["source/OneEightLow111SmallFourFiniteExitAudit.lean.txt"]).git_blob_sha1==="65c19c0485990942bab6c94a4d57dda036647a63");
ck("final source peer exact",H.fingerprint(files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="fb8f6826ed34f781032eb6e4b1b446650ce15158");
ck("complete actual baseline log exact",H.fingerprint(files["failure/original231repair01/COMPILE.log"]).git_blob_sha1==="572099a6d8568861f8d8611df0feb67e48e0222a");
ck("complete actual baseline public receipt exact",H.fingerprint(files["failure/original231repair01/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="bbad275d88b6242e0842b3054a5ff6f17f0cb6ab");
ck("all full interfaces and query counts",eq(queries.public_arities,[18,18,17])&&eq(queries.literal_arities,[18,18,17])&&queries.source_outputs===6&&queries.audit_outputs===6&&queries.full_literals===3&&queries.accepted_provider_queries===0);
ck("root review alias exact fetch retained",files["HOSTED_WORKFLOW.yml.txt"].includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'));
ck("current workflow activation path",files["HOSTED_WORKFLOW.yml.txt"].includes("small-four-finite-high-exit-core-hosted231-repair02/ACTIVATION.json"));
ck("historical error charges already closed",j("CLOSED_231_FAILURE_HISTORY.json").all_four_already_counted_once===true);
ck("permanent unknown exact",input.accounting.exact_total_seconds===null||input.accounting.exact_total===null);
ck("all132 custody bodies matched",index.members.length===132&&index.members.every(m=>fpEq(files[m.path],m)));
return{comparisons:checks.length,failed:checks.filter(x=>!x.pass),metadata_operations:operationCount,key_order_groups:orderCount};
}
