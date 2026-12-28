function checkCaller40(load,hash){
const c=load("n40:CALLER_DRAFT"),old=load("n40:BASELINE_CALLER"),ctx=load("n40:SELECTED414"),cfg=load("n40:CONFIG"),gate=load("n40:PROGRAM:gate").text,wrap=load("n40:PROGRAM:wrapper").text;
function literal(text,name){const m=new RegExp("^"+name+"\\s*=\\s*(?:frozenset\\(|set\\()?([\\[{])","m").exec(text);if(!m)throw Error("Missing JSON literal "+name);const start=m.index+m[0].length-1;let depth=0,quoted=false,escape=false;for(let i=start;i<text.length;i++){const ch=text[i];if(quoted){if(escape)escape=false;else if(ch==="\\")escape=true;else if(ch==='"')quoted=false;continue;}if(ch==='"'){quoted=true;continue;}if(ch==="{"||ch==="[")depth++;if(ch==="}"||ch==="]")depth--;if(depth===0)return JSON.parse(text.slice(start,i+1));}throw Error("Unclosed "+name);}
function scalar(text,name){const m=new RegExp("^"+name+"\\s*=\\s*['\"]([^'\"]+)['\"]","m").exec(text);if(!m)throw Error(name);return m[1];}
const checks=[];function ok(label,value,detail){checks.push({label,passed:Boolean(value),...(detail===undefined?{}:{detail})});}
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ok("operative caller status matches literal gate admission",c.status==="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT"&&gate.includes("assert c['status'] == '"+c.status+"'"));
ok("branch and native parent",c.branch===cfg.branch&&c.parent_commit===cfg.parent);
ok("current controller pin",c.controller_sha256===load("n40:PROGRAM:gate_pin").sha256);
ok("current context source and count",c.accepted_context.sha256===scalar(gate,"CONTEXT_SHA")&&c.verified_dependency_count===414&&equal(c.modules,ctx.modules));
for(const [field,constant] of [["expected_compiler_sha256","COMPILER_SHA"],["expected_checker_sha256","CHECKER_SHA"],["checker_source_commit","CHECKER_COMMIT"]])ok(field,c[field]===scalar(gate,constant));
ok("original bootstrap artifact",c.artifact.artifact_id===17797994107);
ok("all old public bindings retained",Object.entries(old.public_files).every(([p,v])=>equal(c.public_files[p],v)),Object.keys(old.public_files).length);
ok("every caller-bound new public path",load("n40:CALLER_PUBLIC_SOURCE_FILES").every(p=>equal(c.public_files[p.path],{sha256:p.sha256,bytes:p.bytes})),load("n40:CALLER_PUBLIC_SOURCE_FILES").length);
ok("restoration helper exact current identity",equal(c.restoration_helper,load("n40:PROGRAM:wrapper_pin")));
ok("publication helper gate and wrapper hash",c.publication_helper.sha256===scalar(gate,"PUBLICATION_HELPER_SHA")&&wrap.includes(c.publication_helper.sha256));
ok("plan publication identity",equal(c.publication_helper,load("n40:PROGRAM:publication_helper_pin")));
ok("lane/order current",c.lane==="chain"&&equal(c.target_order,literal(gate,"LANE_TARGETS").chain)&&equal(c.target_order,literal(wrap,"NEW")));
ok("40 disjoint current targets",Object.keys(c.targets).length===40&&c.target_order.length===40&&new Set(c.target_order).size===40&&c.target_order.every(n=>!ctx.modules[n]));
const shas=literal(gate,"TARGET_SOURCE_PINS"),ends=literal(gate,"TARGET_ENDPOINTS"),namespaces=literal(gate,"TARGET_AUDIT_NAMESPACES"),local=literal(gate,"LOCAL_LEAF_MODULES");
const ready=new Set(Object.keys(c.modules));
for(const [index,n] of c.target_order.entries()){const r=c.targets[n],p=c.public_files[r.public_source_path];ok("target "+index+" source binding",r.source==="sources/"+n.replaceAll(".","/")+".lean"&&r.object==="lib/"+n.replaceAll(".","/")+".olean"&&r.source_sha256===shas[n]&&p.sha256===r.source_sha256&&p.bytes===r.source_bytes);
ok("target "+index+" endpoint binding",equal(r.endpoints,ends[n])&&r.audit_namespace===namespaces[n]);
ok("target "+index+" imports topological",r.imports.filter(x=>x.startsWith("P196.")||local.includes(x)).every(x=>ready.has(x)));ready.add(n);}
ok("66 exact endpoint selectors",Object.values(c.targets).reduce((s,r)=>s+r.endpoints.length,0)===66);
ok("414 modules and1008 accepted files",Object.keys(ctx.modules).length===414&&Object.keys(ctx.files).length===1008);
ok("1048 exact staged map",Object.keys(c.files).length===1048&&equal(c.files,load("n40:STAGED_FILES")));
ok("227 accepted import closure",c.target_reachable_project_dependency_count===227&&equal(c.target_reachable_project_dependencies,load("n40:GRAPH").accepted));
ok("old42 group appended once",c.accepted_after322_groups.length===34&&old.accepted_after322_groups.every((g,i)=>equal(g,c.accepted_after322_groups[i]))&&equal(c.accepted_after322_groups.at(-1),load("n42s3ci:COPY_GROUP")));
ok("historical base411 preserved",equal(c.base411_context,old.base411_context)&&c.base411_context.sha256===scalar(wrap,"BASE411_SHA"));
ok("new base412 pinned to prior accepted context",equal(c.base412_context,old.accepted_context)&&c.base412_context.sha256===scalar(wrap,"BASE412_SHA"));
ok("old42 API dictionaries exact",equal(c.original42_inputs_api,c.accepted_after322_groups.at(-1).original_publication_helper)&&equal(c.original42_caller_envelope,c.accepted_after322_groups.at(-1).original_caller_envelope));
for(const [field,planName,helperName,op] of [["selected_hosted_dual_copy","dual_plan","selected_hosted_helper",cfg.copy_operation_id],["selected_hosted_adjacent_copy","adjacent_plan","selected_adjacent_helper",cfg.adjacent_copy_operation_id]]){const v=c[field],plan=load("n40:"+planName),body=load("n40:PROGRAM:"+helperName).text;ok(field+" current plan and helper",equal(v.plan,load("n40:"+planName+"_pin"))&&equal(v.helper,load("n40:PROGRAM:"+helperName+"_pin")));ok(field+" exact operation",plan.copy_operation_id===op&&body.includes(op));ok(field+" actual guard contract",plan.native_guard===cfg.guard&&(helperName==="selected_hosted_helper"?body.includes("assert plan['native_guard'] and plan['independent_controls_peer']"):body.includes("assert plan['native_guard'] == '"+cfg.guard+"'")));ok(field+" exact outer context",equal(v.outer_context,c.accepted_context));}
ok("no old proof or main mutation",c.dependency_compilation_permitted===false&&c.dependency_replay_repeated===false&&c.main_mutation_permitted===false);
ok("two original unknown attempts retained",c.interrupted_native_attempts.length===2&&equal(c.interrupted_native_attempts,old.interrupted_native_attempts));
ok("external acyclic publication components absent from caller",!c.public_files[cfg.package+"/source_pins_chain.json"]&&!c.public_files[cfg.package+"/CALLER_ENVELOPE.json"]&&!c.public_files[cfg.workflow_path]&&!c.public_files[cfg.package+"/CHECKOUT_PATHS.txt"]);
return {schema:"p196.remaining40-current-caller-admission.v1",status:checks.every(x=>x.passed)?"PASS_METADATA_ONLY":"FAIL",count:checks.length,checks,caller:hash(load("n40:CALLER_DRAFT_TEXT")),program_peer:load("n40:ROW_PROGRAM_PEER_NOTICE").peer,initial_checker_correction:load("n40:CALLER_DRAFT_CHECKER_INITIAL_ERROR"),original_calls:0,helper_invocations:0,native_calls:0};
}
