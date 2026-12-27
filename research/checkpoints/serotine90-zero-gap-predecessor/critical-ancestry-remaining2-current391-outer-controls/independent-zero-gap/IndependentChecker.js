function reviewRemainingTwoCurrent391OuterSource(I,U){
"use strict";
const checks=[];
function need(v,label){if(!v)throw Error("Remaining-two outer source peer: "+label);checks.push(label);}
function equal(a,b,label){need(U.equalLosslessValues(a,b),label);}
function ident(r){return {bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256};}
function identity(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
function exact(record,expected,label){U.assertIdentity(ident(record),ident(expected),label);checks.push(label);}
function wrap(role){if(typeof I.refs[role]!=="string"||!I.pool[I.refs[role]])throw Error("Missing complete source "+role);return I.pool[I.refs[role]];}
function body(role){return wrap(role).body;}
function json(role){return JSON.parse(body(role));}
function contains(s,t,label){need(s.includes(t),label);}
function once(s,a,b,label){const at=s.indexOf(a);need(at>=0&&s.indexOf(a,at+a.length)<0,label+" exact unique original");return s.slice(0,at)+b+s.slice(at+a.length);}
function methods(s,name){const lines=s.split("\n"),result=[];for(let i=0;i<lines.length;i++){const m=/^(\s*)def ([A-Za-z_]\w*)\(/.exec(lines[i]);if(m&&m[2]===name){let end=i+1;for(;end<lines.length;end++){const x=lines[end];if(x.trim()&&!x.trim().startsWith("#")&&x.length-x.trimStart().length<=m[1].length)break;}result.push(lines.slice(i,end).join("\n"));}}need(result.length===1,"One literal producer method "+name);return result[0];}
function objectKeys(src){need(src[0]==="{"&&src.at(-1)==="}","Static object body");let quote=null,escape=false,braces=0,parens=0,brackets=0,start=1,parts=[];for(let i=0;i<src.length;i++){const c=src[i];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}if(c==="'"||c==='"'||c.charCodeAt(0)===96){quote=c;continue;}if(c==="{")braces++;if(c==="}")braces--;if(c==="(")parens++;if(c===")")parens--;if(c==="[")brackets++;if(c==="]")brackets--;if((c===","&&braces===1&&parens===0&&brackets===0)||(i===src.length-1)){const p=src.slice(start,i).trim();if(p)parts.push(p);start=i+1;}}return parts.map(p=>{const m=/^([A-Za-z_]\w*)\s*:/.exec(p);need(!!m,"Explicit static bridge key "+p.slice(0,70));return m[1];});}
need(I.schema==="p196-remaining2-current391-outer-independent-source-input-v1"&&I.source_only===true,"Exact source-only complete input");
equal(I.review_scope.current_originals,null,"No future actual-original fixture");
for(const k of ["actual_invocations","decoder_invocations","fixture_invocations","native_invocations","old_gate_invocations","provider_original_requests"])need(I.review_scope[k]===0,"No prohibited execution "+k);
for(const [key,p]of Object.entries(I.pool)){need(typeof p.body==="string","Whole body held "+key);const actual=identity(p.body);exact(actual,p.record,"Full source byte identity "+key);need(actual.computed_git_blob===key,"Content-addressed source pool key "+key);}
for(const [role,key]of Object.entries(I.refs))need(!!I.pool[key],"Recoverable complete source role "+role);
const V=body("final-verifier"),T=json("final-template"),C=json("final-contract"),R=json("final-recipe");
const H=body("producer:host_source"),S=json("producer:host_spec"),W=body("producer:host_workflow"),A=json("producer:inactive_activation");
const N=body("producer:native_controller"),NS=json("producer:native_scope"),NB=json("producer:native_inactive");
const PA=json("producer:parent_authority"),PP=json("producer:parent_peer"),D=body("decoder"),DI=json("decoder-inverse");
const NV=body("native-verifier"),NT=json("native-template"),NC=json("native-contract");
const originalV=body("verifier"),construction=json("construction"),correction=json("correction");
const pins={
"final-verifier":"78ec00ec147f01150ef0505423513e18995ebca9",
"final-template":"39980b4bf697521e90ad45f1f514fd0aeed8dd74",
"final-contract":"bf26c64813af03f53bfdc9445389fc293a3baedb",
"final-recipe":"dbecc0558aebbf8aa0b3d53cbfe4d1ea5a365e75",
"decoder":"1b5ad6755234173bf52b886faee91b1a9e83a2a0",
"native-verifier":"0b3e2eec2894ddb590442e21d7ff1bc32431e90c",
"producer:host_source":"177f731551fdc9edd2ac233021e584b53b22292b",
"producer:host_spec":"81b9841ad3bbdad34deeb84aaac4e78c28e1ff78",
"producer:host_workflow":"597eb1ee3ef6c2f24a57fad2b57a96a64bbd84ab",
"producer:inactive_activation":"542e3dcb6ed362409f8d61bc47f259495a56d111",
"producer:native_controller":"af8118189fc6fa5d61b9c6a8d3321217af5eba09",
"producer:native_scope":"c14bab37835f9813e4a0f6632fbb636e910024af",
"producer:native_inactive":"d0152e66c3b04e12fdb9066e9932a5b406f586b5",
"producer:parent_authority":"b6fe6400cfa719ab471bea1ef00a966f88e44662",
"producer:parent_peer":"cf43740d6192936a207f984d212e359c4e8eba87"};
for(const [role,pin]of Object.entries(pins))need(I.refs[role]===pin,"Exact independently selected "+role);
new Function(V);new Function(D);checks.push("Both selected JavaScript programs parse; their entries are not invoked");
need(V.startsWith("function verifyRemainingTwoCurrent391Outer(I,U){"),"Final outer public entry");
need(D.startsWith("function decodeRemainingTwoBindingInputOriginals(log,U,expected)"),"Final separate-decoder public entry");
const fm=/const FIXED=(\{[^\n]+\});/.exec(V);need(!!fm,"Literal complete outer FIXED map");const F=JSON.parse(fm[1]);
equal(Object.keys(F).sort(),Object.keys(T.fixed).sort(),"Fixed/template exact nine roles");
need(Object.keys(F).length===9,"Exactly nine full frozen producer/authority roles");
for(const [role,p]of Object.entries(T.fixed)){exact(identity(p.body),p.record,"Template full "+role);exact(p.record,F[role],"Executable/template role "+role);exact(p.record,wrap("producer:"+role).record,"Complete selected producer input "+role);need(p.body===body("producer:"+role),"Identical selected producer body "+role);}
equal(C.selected,F,"Final contract exact source map");
exact(T.source_verifier,wrap("final-verifier").record,"Template exact final reader");
exact(R.frozen_reader,wrap("final-verifier").record,"Recipe exact final reader");
exact(R.frozen_template,wrap("final-template").record,"Recipe exact final template");
exact(C.separate_decoder,wrap("decoder").record,"Contract exact separate decoder");
exact(C.native_actual_reader,wrap("native-verifier").record,"Contract final native0b3e reader");
need(C.generic_decoder.computed_git_blob===I.refs["generic-decoder"],"Unchanged generic native decoder role");
need(T.source_entry==="verifyRemainingTwoCurrent391Outer(I,U)","Exact template entry");
need(T.status==="SOURCE_ONLY_FUTURE_CURRENT_EXECUTION_UNBOUND","Unbound current template status");
equal(Object.keys(T.execution).sort(),["source_commit","base_commit","run_id","job_id","attempt","terminal_outcome"].sort(),"Six current execution fields supplied externally");
for(const [k,v]of Object.entries(T.execution))need(v===null,"Current execution remains NULL "+k);
for(const k of ["runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original"])need(T[k]===null,"Current original/authority remains NULL "+k);
need(T.original_log_acquisition_requests===0&&T.current_output_archive_body_requests===0&&T.current_output_archive_bodies_held===false,"Template records no original acquisition");
need(C.future_execution===null&&R.current===null&&R.current_originals===null,"Contract and recipe no invented current data");
for(const k of ["actual_invocations","decoder_invocations","fixture_invocations","provider_requests","native_calls"])need(C[k]===0,"Contract source-only "+k);
need(C.mathematical_admission===false&&R.unavailable_bytes_are_not_synthesized===true&&R.success_is_not_assumed===true&&R.no_old_gate_replay===true,"No premature native acceptance or original synthesis");


exact(identity(construction.before.body),construction.before.record,"Whole retained accepted donor reader");
exact(identity(construction.after.body),construction.after.record,"Whole initial Root construction");
need(construction.before.body===body("donor-outer")&&construction.after.body===originalV,"Construction exact full old and initial new bodies");
const fragmentNames=["Remaining2OuterHelpers","Remaining2OuterFixedBody","Remaining2OuterExecution","Remaining2OuterMarkers","Remaining2OuterTransport","Remaining2OuterValidation","Remaining2OuterResult"];
equal(Object.keys(construction.fragments),fragmentNames,"All seven complete source construction fragments");
let last=-1;
for(const name of fragmentNames){const f=construction.fragments[name];need(typeof f==="string"&&f.length>0,"Whole construction fragment "+name);const at=originalV.indexOf(f);need(at>last&&originalV.indexOf(f,at+f.length)<0,"Unique ordered construction fragment "+name);last=at;}
const first=originalV.indexOf(construction.fragments[fragmentNames[0]]);
need(originalV.slice(0,first)+fragmentNames.map(k=>construction.fragments[k]).join("\n")+"\n}\n"===originalV,"Complete construction reassembles every selected source byte");
for(const name of ["norm","text","code","authored","replaceOnce"]){
 const token="function "+name+"(",start=originalV.indexOf(token),old=construction.before.body.indexOf(token);
 need(start>=0&&old>=0,"Inherited byte primitive found "+name);
 const end=originalV.indexOf("\n}\n",start)+3,oldEnd=construction.before.body.indexOf("\n}\n",old)+3;
 need(originalV.slice(start,end)===construction.before.body.slice(old,oldEnd),"Literal accepted original-byte primitive "+name);
}
need(I.positioned_final_reader_delta.length===4,"Four complete positioned final-reader edits");
let rebuilt=originalV;
for(const [i,e]of I.positioned_final_reader_delta.entries()){need(Number.isSafeInteger(e.position)&&rebuilt.slice(e.position,e.position+e.before.length)===e.before,"Forward exact source span "+i);rebuilt=rebuilt.slice(0,e.position)+e.after+rebuilt.slice(e.position+e.before.length);}
need(rebuilt===V,"All final reader bytes reconstructed; no extra source change");
for(const [i,e]of [...I.positioned_final_reader_delta].reverse().entries()){need(rebuilt.slice(e.position,e.position+e.after.length)===e.after,"Reverse exact source span "+i);rebuilt=rebuilt.slice(0,e.position)+e.before+rebuilt.slice(e.position+e.after.length);}
need(rebuilt===originalV,"Complete reader inverse returns initial source");
exact(identity(correction.old_source.body),correction.old_source.record,"Correction whole old reader");
exact(identity(correction.new_source.body),correction.new_source.record,"Correction whole intermediate reader");
need(correction.old_source.body===originalV&&correction.new_source.body===body("count-fixed-verifier"),"Initial source correction history retained");
const CC=json("context-correction");
exact(identity(CC.old_source.body),CC.old_source.record,"Context correction whole before");
exact(identity(CC.new_source.body),CC.new_source.record,"Context correction whole after");
need(CC.old_source.body===body("count-fixed-verifier")&&CC.new_source.body===V,"Exact final context-normalization correction history");
need(correction.acceptance_condition_changes===0&&correction.bridge_changes===0&&correction.original_data_changes===0,"Ordering/source-pin correction does not alter acceptance or original data");
need(CC.original_data_changed===false&&CC.scope_changed===false,"Identity-map correction keeps originals and mathematical scope");
contains(originalV,"checks,check_count:checks.length,execution:e,selected:FIXED,","Original premature count remains in history");
need(!V.includes("checks,check_count:checks.length")&&V.trimEnd().endsWith("check_count:checks.length\n};\n\n}"),"Final check count evaluates after every result normalization");
need(V.lastIndexOf("norm(")<V.lastIndexOf("check_count:checks.length"),"No post-count normalization can add hidden checks");
let oldTemplate=json("template"),countTemplate=json("count-fixed-template");
const expectedTemplate=JSON.parse(JSON.stringify(oldTemplate));
for(const role of ["host_source","host_workflow","inactive_activation"])expectedTemplate.fixed[role]=T.fixed[role];
expectedTemplate.source_verifier=countTemplate.source_verifier;
equal(expectedTemplate,countTemplate,"Only three producer roles and reader pin changed in initial template correction");
const expectedFinalTemplate=JSON.parse(JSON.stringify(countTemplate));expectedFinalTemplate.source_verifier=T.source_verifier;
equal(expectedFinalTemplate,T,"Final template changes only selected context-corrected reader pin");
const oldContract=json("contract"),nativePinContract=json("contract-nativefinal");
const expectedContract=JSON.parse(JSON.stringify(oldContract));expectedContract.native_actual_reader=C.native_actual_reader;
equal(expectedContract,nativePinContract,"Native final pin metadata transition is exact");
const expectedFinalContract=JSON.parse(JSON.stringify(nativePinContract));expectedFinalContract.selected=C.selected;
equal(expectedFinalContract,C,"Contract only propagates corrected producer identities");
const oldRecipe=json("recipe"),expectedRecipe=JSON.parse(JSON.stringify(oldRecipe));expectedRecipe.frozen_reader=R.frozen_reader;expectedRecipe.frozen_template=R.frozen_template;
equal(expectedRecipe,R,"Recipe only propagates exact selected reader/template");
exact(identity(DI.old_source),DI.old_record,"Whole donor separate decoder");
exact(identity(DI.new_source),DI.new_record,"Whole final separate decoder");
need(DI.new_source===D&&DI.old_source===body("donor-decoder"),"Complete decoder inverse body joins");
need(DI.replacements.length===10,"Ten named literal decoder substitutions");
let ds=DI.old_source,positioned=[];
for(const [i,r]of DI.replacements.entries()){
 const chunks=ds.split(r.from);need(chunks.length-1===r.count&&r.count>=1,"Exact decoder occurrence count "+i);
 let out="",cursor=0;
 for(let j=0;j<r.count;j++){const at=ds.indexOf(r.from,cursor);positioned.push({stage:i,before:r.from,after:r.to});out+=ds.slice(cursor,at)+r.to;cursor=at+r.from.length;}
 ds=out+ds.slice(cursor);
}
need(ds===D,"All final decoder bytes reproduced by literal substitutions");
for(const [i,r]of [...DI.replacements].reverse().entries()){need(ds.split(r.to).length-1===r.count,"Reverse decoder occurrence count "+i);ds=ds.split(r.to).join(r.from);}
need(ds===DI.old_source,"Complete decoder inverse returns exact donor");
for(const k of ["actual_invocations","fixture_invocations","provider_requests","native_actions"])need(DI[k]===0,"Decoder was source-only "+k);
equal(S.native_limits,NS.limits,"Producer and native exact resource limits");
equal(S.native_group_caps,NS.native_group_caps,"Producer and native unchanged group caps");
equal(S.runtime,NS.runtime,"Producer and native exact R95 configuration");
equal(NS.prior_native_costs,{attempts:3,wall_seconds:201,cpu_seconds:152},"Exact conservative391 cumulative charge");
equal(S.native_prior_debits,NS.prior_native_costs,"Producer same cumulative charge");
equal(PA.charged_prior_native_costs,NS.prior_native_costs,"Final Root authority same cumulative charge");
equal(NS.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Finite1200 wall and CPU caps");
equal(S.component.native_counts,NS.counts,"Outer scope and native exact counts");
need(NS.targets.length===2&&NS.infrastructure.length===0&&NS.counts.new_full_endpoints===4&&NS.counts.explicit_arguments===15&&NS.counts.native_stages===6,"Two modules four full endpoints15 arguments six stages");
need(NS.counts.retained_parent_objects===2&&NS.counts.retained_parent_context_files===5&&NS.counts.initial_context_objects===2&&NS.counts.initial_context_files===9&&NS.counts.final_context_objects===4&&NS.counts.final_context_files===11,"Exact accepted2/5 initial2/9 final4/11 context");
for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","infrastructure_compiles","canonical_ledger_entries_added"])need(NS.counts[k]===0,"No repeated accepted proof or ledger action "+k);
const normalizeMap=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,ident(v)]));
equal(normalizeMap(S.accepted_context),normalizeMap(NS.parent391.accepted_context),"Both accepted context identity maps normalized");
equal(normalizeMap(S.accepted_context),normalizeMap(PA.accepted_context),"Exact final391 accepted projection authority");
contains(V,'same(Object.fromEntries(Object.entries(spec.accepted_context).map(([k,v])=>[k,norm(v)])),Object.fromEntries(Object.entries(scope.parent391.accepted_context).map(([k,v])=>[k,norm(v)]))',"Executable fixed context equality normalizes both record formats");
need(Object.keys(S.accepted_context).length===5&&Object.keys(S.accepted_context).filter(k=>k.endsWith(".olean")).length===2,"Two retained binary objects and five complete context files");
equal(S.excluded_uncompiled_context_paths,PA.excluded_uncompiled_context_paths,"Only four pending source/audit texts excluded");
need(S.excluded_uncompiled_context_paths.length===4,"Four pending text omissions");
need(PA.state==="ROOT_AND_PEER_REVIEWED_CURRENT391_FIRST_TRIPLE_ONLY"&&PA.full_batch_admission===false,"Genuine391 first-triple-only authority");
need(PP.status==="PASS_INDEPENDENT_EXACT_FIRST_MODULE_TWO_FULL_ENDPOINTS_ONLY"&&PP.whole_component_admission===false,"Genuine391 independent first-only review");
equal(NS.parent391.execution,PA.execution,"Native exact historical391 execution");
const originalStage=U.parseLosslessJSON(PA.original_stage03_original.body).value;
exact(identity(PA.original_stage03_original.body),PA.original_stage03_record,"Whole original stage03 bytes retained by Root authority");
need(Object.keys(originalStage.context_after).length===9,"Genuine original nine-file epoch");
for(const [name,pin]of Object.entries(S.accepted_context))exact(originalStage.context_after[name],pin,"Accepted byte projection from complete original epoch "+name);
equal(Object.keys(originalStage.context_after).filter(k=>!Object.hasOwn(S.accepted_context,k)).sort(),S.excluded_uncompiled_context_paths.slice().sort(),"No extra omitted original context file");


const preflight=methods(H,"source_preflight"),prepare=methods(H,"prepare_direct_inputs"),bind=methods(H,"prepare_component_binding"),nativeRun=methods(H,"execute_component"),main=methods(H,"main"),collector=methods(H,"collect"),exporter=methods(H,"export_original_component_binding"),runtime=methods(H,"materialize_runtime");
const nativeRunBody=methods(N,"run"),nativeClose=methods(N,"close_receipt");
const cfg=S.host_binding_export;
equal(cfg.members,["receipts/current-component-binding.json","receipts/host-current391-input-validation.json"],"Separate binding/input originals have distinct exact names");
equal(C.separate_originals,cfg.members,"Contract exact producer export members");
need(C.native_originals===49&&NS.output_contract.success_raw_members===49&&NS.output_contract.separate_host_originals===2,"Native49 stays separate from host2");
need(cfg.prefix==="ANCESTRY_REMAINING2_HOST_BINDING"&&cfg.schema==="p196-critical-ancestry-remaining2-host-original-binding-input-export-v1","Exact separate transport namespace");
need(cfg.first_transfer_id===9400000000&&cfg.maximum_files===2,"Two bounded current transfer IDs9400000000/1");
need(cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384&&cfg.per_file_bytes===1048576&&cfg.total_original_bytes===2097152&&cfg.console_bytes===4194304&&cfg.wall_seconds===20,"Literal independent framing resource bounds");
for(const k of ["native_raw_members_added","original_bytes_rewritten","missing_originals_synthesized","provider_requests","native_processes"])need(cfg[k]===0,"Separate exporter zero action "+k);
for(const [field,value]of Object.entries({source_marker:"ANCESTRY_REMAINING2_SOURCE",custody_marker:"ANCESTRY_REMAINING2_CUSTODY",failure_marker:"ANCESTRY_REMAINING2_HOST_FAILURE",native_attempt_marker:"ANCESTRY_REMAINING2_ATTEMPT"})){
 need(C[field]===value,"Exact output marker contract "+field);
 contains(field==="native_attempt_marker"?nativeClose:H,value,"Marker literal in corresponding producer "+field);
 contains(V,value,"Marker literal in selected outer reader "+field);
}
for(const token of ['"new_source_compiles":2','"same_object_replays":2','"full_audits":2','"full_endpoints":4','"explicit_arguments":15','"planned_accepted_context_objects":2','"restored_project_objects":0','"accepted_first_module_native_runs":0','"older_archive_extractions":0','"provider_requests":0'])contains(main,token,"Literal source preflight marker field "+token);
need(S.source_preflight_count===S.source_files.length+3&&S.source_files.length===15,"All15 sources plus three current host files in preflight");
contains(preflight,"require_parent(spec)","Source parent authority prerequisite before any intake");
contains(V,"s.selected_files===spec.source_preflight_count","Reader uses literal producer source count");
need(A.state==="INACTIVE_SOURCE_ONLY"&&A.base_commit===null&&A.root_host_review===null&&A.fresh_carrier_clearance===null,"Producer activation remains genuinely inactive");
need(A.controller_git_blob===F.host_source.computed_git_blob&&A.spec_git_blob===F.host_spec.computed_git_blob&&A.workflow_git_blob===F.host_workflow.computed_git_blob,"Inactive producer quartet byte pins");
for(const pin of [F.host_source.computed_git_blob,F.host_spec.computed_git_blob])contains(W,pin,"Workflow exact selected source pin "+pin);
for(const [needle,label]of [
['same(activation,{...inactive,state:"ROOT_BOUND_CURRENT391_FIRST_PREFIX_FOR_REMAINING_TWO"',"Exact active state from inactive"],
['same(I.activation_delta.parents,[e.base_commit]',"Single observed clean-base parent"],
['delta.length===2&&new Set(delta.map(r=>r.path)).size===2',"Exactly two actual activation paths"],
['activeRow.before===null',"Workflow addition only"],
['activationRow.before.sha===norm(I.fixed.inactive_activation.record).computed_git_blob',"Exact old inactive binding"],
['activationRow.after.sha===norm(I.activation.record).computed_git_blob',"Exact original active binding"],
['rootSourceReview.schema==="p196-root179-remaining2-complete-source-approval-v1"',"Mandatory actual Root source review schema"],
['same(rootSourceReview.selected,FIXED',"Root source review must bind all nine sources"],
['clearance.schema==="p196-root179-remaining2-current391-first-intake-clearance-v1"',"Mandatory first391 intake clearance schema"],
['clearance.base_commit===e.base_commit',"Fresh clearance actual clean base"],
['clearance.original_archive_requests_before_activation===0&&clearance.archive_body_held===false',"No prior current391 archive intake"],
['job.id===e.job_id&&job.run_id===e.run_id&&job.run_attempt===1&&job.head_sha===e.source_commit',"Current actual source/run/job"],
['job.workflow_name===spec.workflow.name&&job.name===spec.workflow.job_name',"Exact actual workflow and display job"],
['I.original_log_acquisition_requests,1',"Honest explicit nonzero initiated LOG count"],
['I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false',"Output archive remains unrequested"],
['U.assertIdentity(logRecord,norm(I.original_log.record)',"Whole original LOG hash before parsing"],
['return {raw,record:U.rawIdentity(bytes),value:U.parseLosslessJSON(raw).value',"Lossless raw marker parsing"],
['actualPathsObserved||e.terminal_outcome==="FAILURE"',"Unavailable runner paths only in genuine failure"]
])contains(V,needle,label);
const titles=["Checkout exact isolated sources","Verify exact remaining-two scope and current391 admission before any request","Authenticate one current391 primary and run only the remaining two triples","Preserve whole current391 and complete or partial current originals","Upload whole current391 primary and remaining-two evidence"];
for(const title of titles){contains(W,title,"Actual workflow step "+title);contains(V,title,"Reader literal step "+title);}
need(C.root_source_approval_schema==="p196-root179-remaining2-complete-source-approval-v1"&&C.first_intake_clearance_schema==="p196-root179-remaining2-current391-first-intake-clearance-v1","Exact required future Root control schemas");
contains(V,'artifacts.total_count<=1',"Only primary output descriptor admitted");
contains(W,"critical-ancestry-remaining2-current391-","Exact primary upload naming");
contains(V,'primary.name==="critical-ancestry-remaining2-current391-"+e.run_id+"-"+e.attempt',"Exact primary execution-specific name");
contains(V,"primary.workflow_run.id===e.run_id&&primary.workflow_run.head_sha===e.source_commit","Actual artifact workflow/source join");
contains(V,'primary.id!==p.artifact.id',"New output distinct from sole consumed391 input");
contains(V,'I.original_log.body.includes("Artifact ID is "+primary.id)',"Original upload artifact-ID evidence");
contains(V,"primary.digest.slice(7)","Original upload digest joins metadata");
contains(V,'steps.upload.conclusion!=="success"',"Absent artifact cannot accompany reported upload success");
const bindObject=bind.slice(bind.indexOf("binding = {")+10,bind.indexOf('require(set(binding)'));
const producerBindingKeys=[...bindObject.matchAll(/"([a-z_]+)"\s*:/g)].map(m=>m[1]);
equal([...new Set(producerBindingKeys)].sort(),Object.keys(NB).sort(),"Exactly24 producer binding keys match literal native inactive contract");
need(Object.keys(NB).length===24,"Native binding exact24 fields");
contains(V,'same(b,expected,"Exact 24-field native binding',"Whole runtime binding comparison rejects extra changes");
contains(V,'host_input_validation_record:b.host_input_validation_record',"New direct validation role replaces old Foundation-copy");
contains(bind,'"host_input_validation_record":native_pin(self.host_input_validation_record)',"Producer binds original direct validation identity");
contains(V,"U.assertIdentity(norm(b.host_input_validation_record),inputOriginal.record","Reader binds the same exact exported validation original");
const receiptPart=prepare.slice(prepare.indexOf("receipt = {"),prepare.indexOf('member = self.spec["input_validation"]["export_member"]'));
const receiptKeys=new Set([...receiptPart.matchAll(/"([a-z_][a-z_0-9]*)"\s*:/g)].map(m=>m[1]));
const validation=V.slice(V.indexOf("if(inputOriginal){"),V.indexOf("const parentNative="));
for(const m of validation.matchAll(/\br\.([a-z_][a-z_0-9]*)/g))need(receiptKeys.has(m[1]),"Actual reader field is emitted by original receipt "+m[1]);
for(const k of ["root_admission_record","independent_review_record","current391_authority_record","original_stage03_record","native_original_records","separate_original_records","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions","historical_archive_endpoint_requests","provider_requests_by_native_component","native_processes_by_reader"])need(receiptKeys.has(k),"Every dynamically selected validation field exists "+k);
need(S.input_validation.export_member===cfg.members[1]&&S.input_validation.input_member==="authority/host-current391-input-validation.json","Same original validation is exported and supplied to native component");
contains(prepare,'len(self.input_manifest) == 40',"Exactly40 preserved identities before self-receipt");
contains(prepare,'len(seen) == 41',"Direct41 input bijection");
contains(V,'Object.keys(expectedInputs).length===40&&r.input_file_count===41',"Reader exact40+1 direct-input contract");
const direct=[
 ...Object.keys(S.accepted_context).map(k=>"context/"+k),
 ...Object.keys(S.parent.native_original_records).map(k=>"originals/native/"+k),
 ...Object.keys(S.parent.separate_original_records).map(k=>"originals/host/"+k),
 "authority/root-admission.json","authority/independent-review.json",S.input_validation.input_member];
need(direct.length===41&&new Set(direct).size===41,"Five accepted files,31 native,2 host,3 authority input set");
equal(direct.slice().sort(),NS.direct_input_paths.slice().sort(),"Producer direct41 matches complete native supplier path contract");
contains(validation,"same(r.original_stage03_context,stage03.context_after","Complete original nine-file epoch compared losslessly");
contains(validation,'r.accepted_context_objects===2&&r.accepted_context_files===5',"Only accepted2/5 projection is supplied");
contains(validation,"r.payload_files===417&&r.regular_files===418&&r.all_original_members_authenticated===true","Exact sole391 whole inventory evidence");
contains(validation,"r.failed_stage04_process_is_null===true&&r.failed_stage04_context_after_is_null===true&&r.failed_second_object_installed===false","Failure04 unknown epoch and failed object remain excluded");
contains(validation,"r.charged_integers_are_measurements===false","Conservative charges remain distinct from measured decimals");
contains(validation,"same(r.measured_current391_cost_lexemes,authority.measured_current_cost_lexemes","Exact prior measured lexemes retained");
contains(runtime,'regular_file_count"] == 4672',"Producer exact R95 runtime file count");
contains(validation,"rm.regular_file_count===4672","Reader same R95 count");
contains(validation,"rm.manifest_sha256===spec.runtime.manifest_sha256","Reader exact R95 manifest digest");
contains(validation,"rm.runtime_root===materialization.runtime_root","Reader actual local runtime root");
contains(V,'input_root:I.runner_temp+"/"+spec.paths.inputs_directory',"Only observed runner-derived input root");
contains(V,'runtime_root:I.runner_temp+"/"+spec.paths.runtime_directory',"Only observed runner-derived runtime root");
contains(V,'whole_current_carrier_custody:I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.archive',"Exact physical391 protected archive path");
contains(nativeRun,"gate.protected_inputs[str(path)]","Producer protects original carrier, runtime and binding/input originals during native");
contains(nativeRun,"gate.close_receipt(failure)","Producer preserves partial native records through close");
contains(nativeRun,"gate.run()","Only frozen remaining-two component is delegated");
contains(nativeRun,'set(gate.raw_exporter.completed) == expected_raw',"Producer success requires exact native49 export set");


const expectedNative=[...NS.output_contract.extra_native_members];
for(const phase of ["before-native","after-native"]){const name="compiler-"+phase;expectedNative.push(name+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+name+"/"+tail);}
const stageNames=[];
for(let i=1;i<=6;i++){const name=String(i).padStart(2,"0")+"-"+["compile","replay","audit"][(i-1)%3];stageNames.push(name);for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+name+"/"+tail);for(const dir of ["stage-inputs","stage-results"])expectedNative.push(dir+"/"+name+".json");}
need(expectedNative.length===49&&new Set(expectedNative).size===49,"Literal49 success originals without invented byte/chunk/empty counts");
equal(stageNames,NS.output_contract.native_stage_prefixes,"Fresh01 through06 stages only");
equal(NS.output_contract.extra_native_members,["accepted391-parent-validation.json","critical-ancestry3-remaining2-acceptance.json","attempt-result.json"],"Exactly three native nonstage originals");
for(const name of NS.output_contract.extra_native_members){contains(N,name,"Exact native producer extra "+name);contains(V,name,"Outer reader same native original "+name);}
contains(V,'for(const phase of ["before-native","after-native"])',"Both original compiler observations remain required");
contains(V,'for(let i=1;i<=6;i++)',"Exactly six prospective native stages");
for(const [needle,label]of [
['native.file_count===native.files.length',"Native extraction index reported count"],
['new Set(native.files.map(f=>f.member)).size===native.files.length',"Native index one-to-one member mapping"],
['expectedNative.includes(file.member)',"No unknown native raw member"],
['U.decodeCanonicalBase64(file.base64)',"Native raw bytes are decoded canonically"],
['U.rawIdentity(raw),norm(file.record)',"Every native raw member whole-byte hash"],
['file.begin_line<file.complete_line&&file.complete_line<=lines.length',"Original indexed native frames within whole LOG"],
['same(begin,complete',"Complete native header equality"],
['begin.transfer===file.transfer&&begin.member===file.member',"Indexed native transfer and member"],
['begin.chunk_bytes===32768',"Literal native exporter chunk bound"],
['begin.chunks===Math.ceil(raw.length/32768)',"Actual chunk count derived from original bytes"],
['U.parseLosslessJSON(U.utf8Decode(raw)).value',"Every native JSON original parsed losslessly"],
['native.raw_bytes<=25165824',"Original aggregate generic decoder byte bound"],
['native.status==="COMPLETE_HASH_JOINED_EXPORTED_MEMBERS"',"Literal complete generic decoder status"],
['empty(native.errors)&&empty(native.missing_members)&&empty(native.incomplete_transfers)',"No incomplete native originals can enter full success"],
['native.summary_checks.every(x=>x.valid===true&&empty(x.unrecovered_completed_members))',"Complete raw summary joins"],
['native.files.length===49&&expectedNative.every(n=>own(nativeFiles,n))',"Full native49 exact membership"],
['U.assertIdentity(norm(native.original_log),logRecord',"Native decoder original whole LOG identity"],
['U.assertIdentity(norm(bindings.original_log),logRecord',"Separate decoder same whole LOG identity"]
])contains(V,needle,label);
for(const [needle,label]of [
['normalize(expected.log_record)',"Separate decoder mandatory whole original LOG pin"],
['Number.isSafeInteger(expected.run_id)&&expected.run_id>0&&expected.attempt===1',"Separate decoder actual run/attempt mandatory"],
['frameBytes<=4194304&&frameCount<=180',"Separate decoder finite frame/console limits"],
['v.transfer_id-9400000000',"Separate decoder two fixed transfer slots"],
['slot>=0&&slot<2&&v.member===members[slot]',"Separate decoder exact slot/member mapping"],
['v.run_id===String(expected.run_id)&&v.attempt===String(expected.attempt)',"Genuine environment-string run/attempt"],
['v.native_acceptance_claimed===false&&v.chunk_raw_bytes===12288',"Separate export cannot grant native acceptance"],
['r.bytes>0&&r.bytes<=1048576',"Separate nonempty original per-file cap"],
['v.chunks===Math.ceil(r.bytes/12288)',"Exact separate transfer extent"],
['U.decodeCanonicalBase64(v.base64)',"Separate chunk canonical base64"],
['offset===raw.length',"Exact reconstructed separate original length"],
['U.assertIdentity(record,normalize(t.begin.record)',"Reassembled separate original identity"],
['U.equalBytes(U.utf8Encode(body),raw)',"No lossy UTF8 replacement"],
['U.parseLosslessJSON(body)',"Original separate JSON preserves numeric lexemes"],
['total<=2097152',"Separate total original-byte cap"],
['expected.require_both===true',"Explicit strict successful decoder mode"],
['files.length===2&&incomplete.length===0&&reports.length===1',"Strict mode requires both originals and report"],
['report.native_raw_members_added===0',"Correct genuine export field; no legacy spelling"],
['report.missing_originals.length===0',"Strict mode no missing originals"],
['report.export_errors.length===0',"Strict mode no export errors"]
])contains(D,needle,label);
for(const [needle,label]of [
['bindings.frame_count===bindingFrames.length',"Whole LOG separate frame count"],
['bindings.frame_bytes===bindingFrames.reduce',"Whole LOG separate byte count"],
['same(bindings.reports,actualReports',"No rewritten original EXPORT report"],
['begin.length===1&&complete.length===1',"One BEGIN/COMPLETE for each complete original"],
['rows[0]===begin[0]&&rows[rows.length-1]===complete[0]',"Ordered separate whole transfer"],
['same(b,z',"Separate complete header equals BEGIN"],
['b.run_id===String(e.run_id)&&b.attempt==="1"', "Current environment strings stay exact"],
['chunks.length===b.chunks',"Every separate chunk is present"],
['v.index===j&&v.count===b.chunks',"Ordered chunk indices and total"],
['v.base64.length<=exportCfg.chunk_base64_bytes',"Bounded canonical encoded separate chunk"],
['U.equalBytes(reconstructed,bytes)',"Exact original body matches whole console bytes"],
['originalBindings[f.member]={record,body:f.body,value:U.parseLosslessJSON(f.body).value}',"Original body retained and parsed losslessly"],
['same(r.caps,exportCfg',"Whole literal exporter caps joined"],
['r.raw_frame_console_bytes===bindingFrames.filter(x=>x.kind!=="EXPORT")',"Producer byte counter excludes only final EXPORT frame"],
['same(Object.keys(r.files).sort(),bindings.files.map(f=>f.member).sort()', "Report/decoder complete-member bijection"],
['r.missing_originals.every(n=>exportCfg.members.includes(n)&&!own(r.files,n))',"No synthesized missing host original"],
['empty(bindings.incomplete)&&empty(r.missing_originals)&&empty(r.export_errors)',"Complete separate export requires no missing/error state"]
])contains(V,needle,label);
for(const token of ["BOTH_CURRENT_BINDING_AND_INPUT_VALIDATION_ORIGINALS_EXPORTED","PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE","raw_original_bytes_read","raw_frame_console_bytes","native_raw_members_added"]){contains(exporter,token,"Producer complete/partial export field "+token);contains(V,token,"Outer corresponding exact exporter field "+token);}
contains(exporter,'files[member] = record',"Only completely emitted originals enter producer report");
contains(exporter,'missing.append(member)',"Absent originals remain explicit producer missing markers");
contains(exporter,'errors.append({"member": member',"Interrupted exporter preserves its exact failure classification");
contains(exporter,'emit("EXPORT"', "Producer exports the original complete report");
for(const token of ["current391_parent_artifact","whole_current391_verified","exact_runtime_archive_verified","request_counts","fallback_upload_paths","native_acceptance"]){contains(collector,token,"Collector emits expected current custody marker "+token);}
for(const [needle,label]of [
['c.status==="COMPLETE_OUTPUT_INVENTORY"&&c.unverified_files===0&&c.custody_errors===0&&empty(c.fallback_upload_paths)',"Complete custody requires exact zero diagnostics"],
['c.request_counts.parent_storage_transfers<=c.request_counts.parent_archive_endpoint_requests',"Observed storage cannot precede endpoint"],
['fullHostCandidate=e.terminal_outcome==="SUCCESS"',"Success is solely an explicit observed terminal candidate"],
['source!==null&&hostFailure===null&&completeCustody',"Successful host requires source/no failure/full custody"],
['c.whole_current391_verified===true&&c.exact_runtime_archive_verified===true',"Successful exact carrier/runtime custody"],
['same(c.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}',"Successful exact one metadata/endpoint/storage intake"],
['nativeReady&&completeNative49&&parentNative!==null&&acceptance!==null&&attempt!==null',"Successful candidate requires all49+2 including receipts"],
['attempt.failure===null&&attempt.completed_prefix_requires_separate_root_and_peer_admission===false',"No partial batch promoted to whole success"],
['Object.keys(attempt.accepted_fresh_modules).length===2',"Exactly two fresh candidates on whole success"],
['Object.keys(attempt.completed_stage_records).length===6&&empty(attempt.raw_export_errors)',"Complete six native stage records and raw error-free export"],
['same(am.failure,attempt.failure',"Whole original attempt failure marker join"],
['same(am.accepted_fresh_modules,Object.keys(attempt.accepted_fresh_modules).sort()', "Original attempt marker exact completed-candidate list"],
['nativeReady=haveBoth&&completeBindingExport&&source!==null&&currentCarrier!==null&&actualPathsObserved',"No bridge without full current original bindings/paths"],
['"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',"Partial failure remains nonadmission"],
['mathematical_admission:false,current_project_object_admission:false',"Outer review grants no mathematical/project object credit"],
['canonical_replay_key:null,canonical_ledger_entries_added:0',"No canonical ledger side effect"],
['actual_or_native_execution_by_verifier:0,provider_requests_by_verifier:0,decoder_invocations_by_verifier:0',"Outer reader performs no external or native operation"]
])contains(V,needle,label);
const bs=V.indexOf("const bridge=nativeReady?{"),be=V.indexOf("}:null;",bs);
need(bs>=0&&be>bs,"Complete conditional native bridge source");
const bridgeKeys=objectKeys(V.slice(bs+"const bridge=nativeReady?".length,be+1));
equal(bridgeKeys,C.native_input_bridge_fields,"Executable exactly22-field contract bridge");
equal(bridgeKeys,Object.keys(NT.external_expected),"Executable bridge matches unchanged selected native reader template");
need(bridgeKeys.length===22&&new Set(bridgeKeys).size===22,"Exactly22 unique mandatory native external roles");
for(const key of bridgeKeys)need(NT.external_expected[key]===null,"Selected native template future field remains NULL "+key);
contains(V,"host_actual_output_review:null","Actual host review pin is filled only after genuine review is saved");
contains(V,"component_binding_original:{record:currentBinding.record,body:currentBinding.body}","Exact binding original body/record passed to native reader");
contains(V,"host_input_validation_original:{record:inputOriginal.record,body:inputOriginal.body}","Exact validation original body/record passed to native reader");
contains(V,"current_carrier_expected:currentCarrier,materialization_paths:materialization","Same observed physical carrier and local paths");
contains(V,"raw_file_records:Object.fromEntries(Object.entries(nativeFiles).map(([n,r])=>[n,r.record]))","Complete original extraction index passed to native");
need(!bridgeKeys.includes("foundation_copy_original"),"No stale current Foundation-copy bridge role");
contains(NV,"host_input_validation_original","Native reader consumes exact new validation role");
contains(NV,"completed_prefix_requires_separate_root_and_peer_admission","Native partial acceptance remains separately gated");
contains(R.steps.join("\n"),"replacing only host_actual_output_review","Recipe only fills saved actual review identity after outer execution");
contains(R.steps.join("\n"),"request independent admission","Final native and independent admission required");
need(!/fetch\s*\(|XMLHttpRequest|tools\.|exec_command|spawn_agent/.test(V+D),"Selected readers have no provider, shell, agent or network invocation");
const result={
 schema:"p196-remaining2-current391-outer-independent-source-checks-v1",
 status:"PASS_INDEPENDENT_SOURCE_ONLY_FINAL_OUTER_AND_BINDING_INPUT_DECODER",
 selected:{reader:wrap("final-verifier").record,template:wrap("final-template").record,contract:wrap("final-contract").record,recipe:wrap("final-recipe").record,decoder:wrap("decoder").record,producer:F},
 source_pool_bodies:Object.keys(I.pool).length,complete_source_roles:Object.keys(I.refs).length,
 final_reader_positioned_edits:I.positioned_final_reader_delta.length,decoder_literal_stages:DI.replacements.length,
 native_success_members:expectedNative,separate_original_members:cfg.members,bridge_fields:bridgeKeys,
 original391_projection:{accepted_objects:2,accepted_files:5,complete_original_epoch_files:9,uncompiled_texts_omitted:4,direct_inputs:41},
 current_native_scope:{modules:2,endpoints:4,arguments:15,stages:6,native_originals:49,host_originals:2,initial:[2,9],final:[4,11],prior:{attempts:3,wall_seconds:201,cpu_seconds:152},caps:{wall_seconds:1200,cpu_seconds:1200}},
 source_corrections:I.known_source_corrections,
 current_execution:null,actual_invocations:0,decoder_invocations:0,fixture_invocations:0,native_invocations:0,old_gate_invocations:0,original_provider_requests:0,
 authorship_disclosure:I.review_scope.authorship_disclosure,mathematical_admission:false,
 qualification:"Source/interface validation only. No future LOG, success fixture, current decoder or current actual reader was invoked; all original output and mathematical admission checks remain pending genuine execution.",
 checks
};result.check_count=checks.length;return result;
}
