return function check(H,inputRaw,raw){
"use strict";
let checks=0;const groups={};let group="whole_inputs";
function need(v,m){checks++;groups[group]=(groups[group]||0)+1;if(!v)throw Error(m);}
function sorted(v){return Array.isArray(v)?v.map(sorted):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v;}
function eq(a,b){return JSON.stringify(sorted(a))===JSON.stringify(sorted(b));}
function ascii(s){return s.replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function enc(v){return ascii(JSON.stringify(sorted(v),null,2)+"\n");}
function flat(v){if(v===null||typeof v!=="object")return ascii(JSON.stringify(v));if(Array.isArray(v))return "["+v.map(flat).join(", ")+"]";return "{"+Object.keys(v).sort().map(k=>ascii(JSON.stringify(k))+": "+flat(v[k])).join(", ")+"}";}
function pin(v){return H.pin(v);}
function goodPin(p){return p&&eq(Object.keys(p).sort(),["bytes","git_blob","sha256"])&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&typeof p.git_blob==="string"&&/^[0-9a-f]{40}$/.test(p.git_blob)&&typeof p.sha256==="string"&&/^[0-9a-f]{64}$/.test(p.sha256);}
const I=JSON.parse(inputRaw);need(I.schema==="p196.public-full.common03-measured-data-input.v1","input schema");
need(eq(Object.keys(raw).sort(),Object.keys(I.inputs).sort()),"exact input role domain");
for(const [k,p] of Object.entries(I.inputs)){need(goodPin(p)&&typeof raw[k]==="string"&&eq(pin(raw[k]),p),"whole input "+k);}
const J=k=>JSON.parse(raw[k]),summary=J("summary"),execution=J("execution"),custody=J("custody"),assessment=J("assessment"),delivery=J("delivery"),controls=J("controls"),native=J("native_input");
const target={commit:"09ba20ed4e311a3aff58ee99c63c56d46b18230f",tree:"4786488432d04cc2d9b09577772a367b4ee2fea9",lean_tree:"5fa6e4f639ddea7b55ff360eb034c0b1af605d3f"};
const counts={expected_input_files:8228,expected_lean_files:8218,expected_modules:7525,expected_registry_fragments:688};
const provider={GITHUB_EVENT_NAME:"push",GITHUB_JOB:"measure",GITHUB_REF:"refs/heads/organization/synthetic-migration-fixtures-01",GITHUB_REPOSITORY:"taco-jpg/p196-algorithm",GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:"53100477551",GITHUB_SHA:"24d0121017bb16a15d7adb757d01e65649931e58",GITHUB_WORKFLOW:"Measure and retain current native sources"};
group="provider_and_status";
need(eq(summary.provider,provider)&&eq(execution.provider,provider)&&eq(custody.custody_provider,{...provider,GITHUB_JOB:"custody"}),"same-run exact providers");
need(eq(summary.snapshot,target)&&eq(execution.snapshot,target)&&eq(summary.counts,counts),"exact current target and counts");
need(summary.status==="SOURCE_AND65_CASES_ONLY_NATIVE_UNSELECTED"&&execution.status===summary.status&&summary.source_only===true&&execution.source_only===true,"source-only successful status");
need(summary.native_execution===false&&summary.native_selection_created===false&&summary.Root_native_acceptance===null&&summary.original_product_admission===null&&execution.native_execution===false&&execution.Root_acceptance===null,"no native credit");
need(execution.private_restore===false&&execution.protected_cache_selected===false&&execution.final_repository_acceptance===false&&execution.remote_ref_writes===false,"no cross-run authority");
need(eq(execution.measurement,I.inputs.summary)&&eq(execution.measurement_input,summary.measurement_controls["measurement.json"])&&eq(custody.source_measurement_input,execution.measurement_input),"source summary/config joins");
need(custody.source_job.id===164432145586&&custody.source_job.run_id===53100477551&&custody.source_job.head_sha===provider.GITHUB_SHA&&custody.source_job.status==="completed"&&custody.source_job.conclusion==="success","original source job success");
need(eq(custody.source_assessment,I.inputs.assessment)&&custody.status===assessment.status&&assessment.source_guard_satisfied===true&&assessment.source_conclusion==="success"&&custody.source_guard_satisfied===true,"exact custody assessment");
need(custody.native_acceptance===false&&custody.Root_native_acceptance===null&&custody.remote_ref_writes===0&&custody.all_regular_member_CRCs_read===true&&custody.complete_members===121,"custody retained source scope");
need(custody.journal.same_run_ZIP_requests===1&&custody.journal.original_LOG_requests===0&&custody.journal.original_native_product_ZIP_requests===0&&custody.journal.original_artifact_endpoint_requests===0&&custody.journal.remote_ref_writes===0&&custody.journal.pending_immutable_write===null,"one current custody acquisition no original products");
need(execution.phases.length===14&&execution.phases.every(p=>p.status==="PASSED"&&goodPin(p.identity)),"all14 source phases");
need(summary.fixture_cases===65&&summary.fresh_compilation_required===7525&&summary.fresh_official_replays_required===7525&&summary.literal_audits_required===5,"future native gates");
const outputNames=["current-inputs-before.json","current-graph-and-weights.json","current-four-plan.json","current-shared-plan.json","current-registry.json","current-source-domain.json","current-inputs-after.json"];
group="whole_outputs_and_parts";
need(eq(Object.keys(summary.files).sort(),[...outputNames].sort())&&eq(Object.keys(delivery.files).sort(),[...outputNames].sort()),"seven output domain");
let total=0,partCount=0;const partNames=new Set();
for(const name of outputNames){const body=raw[name],p=pin(body),d=delivery.files[name];need(eq(summary.files[name],p)&&eq(I.inputs[name],p)&&eq(d.identity,p),"whole output identity "+name);need(body.length===p.bytes&&p.bytes<=16777216,"ASCII bounded output "+name);need(eq(custody.published["measurement/"+name].identity,p)&&custody.published["measurement/"+name].whole_readback===true,"custody whole output "+name);let at=0;for(const part of d.parts){need(part.offset===at&&Number.isSafeInteger(part.end)&&part.end>at&&part.end-at<=262144&&/^parts\/[0-9]{4}\.part$/.test(part.path)&&!partNames.has(part.path),"complete ordered part span");partNames.add(part.path);need(eq(pin(body.slice(at,part.end)),part.identity),"complete part bytes");need(eq(custody.published["measurement/"+part.path].identity,part.identity)&&custody.published["measurement/"+part.path].whole_readback===true,"whole published part");at=part.end;partCount++;}need(at===p.bytes,"whole part inverse");total+=p.bytes;}
need(total===15663596&&partCount===62&&delivery.total_bytes===total&&delivery.part_count===partCount&&total<=67108864,"complete finite delivery");
need(delivery.max_output_bytes===16777216&&delivery.max_total_output_bytes===67108864&&delivery.part_bytes===262144,"literal delivery bounds");
need(eq(summary.delivery,I.inputs.delivery)&&eq(assessment.parts,{outputs:7,parts:62,whole_output_bytes:15663596}),"delivery report joins");
group="cases_and_controls";
need(eq(summary.controls,controls.files),"all source control pins");
for(const [role,n,file] of [["case25",25,"test_public_full.py"],["case40",40,"test_public_schedule.py"],["case12",12,"test_publish_measurement.py"]]){
 const report=J(role),methods=[...raw["source_"+role].matchAll(/^\s+def (test\d+_[A-Za-z0-9_]+)\(/gm)].map(m=>m[1]).sort();
 need(methods.length===n&&new Set(methods).size===n&&eq(report.methods,methods),"exact original test names "+role);
 need(report.expected===n&&report.ran===n&&report.status==="PASSED"&&report.errors.length===0&&report.failures.length===0&&report.skipped.length===0&&report.native_execution===false,"all current cases "+role);
 const cp=role==="case12"?custody.custody_controls[file]:summary.controls[file];need(eq(cp,pin(raw["source_"+role])),"literal case source "+role);
 const path=role==="case25"?"measurement/owned-cases.json":role==="case40"?"measurement/shared-owned-cases.json":"custody-owned-cases.json";
 need(eq(custody.published[path].identity,I.inputs[role])&&custody.published[path].whole_readback===true,"whole current case report "+role);
}
need(eq(J("case12").publisher_source,custody.custody_controls["publish_measurement.py"])&&eq(J("case12").test_source,I.inputs.source_case12),"actual custody source report");
for(const [role,i] of [["phase1",0],["phase2",1]]){const p=J(role);need(eq(execution.phases[i].identity,I.inputs[role])&&p.status==="PASSED"&&p.returncode===0&&typeof p.returncode==="number"&&p.complete_streams===true&&p.overflow===false&&p.interrupted_signal===null&&Object.keys(p.cleanup.remaining).length===0,"whole actual case phase "+role);}
need(eq(J("call_index"),{calls:[],count:0,stream_bytes:0}),"zero actual native calls");
for(const [role,name] of [["native_common","public_common.py"],["native_products","public_products.py"],["native_schedule","public_schedule.py"]])need(eq(pin(raw[role]),summary.controls[name]),"literal current algorithm "+role);
group="complete_source_domain";
const before=J("current-inputs-before.json"),after=J("current-inputs-after.json"),domain=J("current-source-domain.json"),gw=J("current-graph-and-weights.json"),reg=J("current-registry.json"),four=J("current-four-plan.json"),shared=J("current-shared-plan.json");
need(eq(before.files,after.files)&&eq(before.source,after.source)&&after.unchanged===true,"complete unchanged before/after");
need(eq(before.source.snapshot,target)&&eq(domain.snapshot,target)&&eq(gw.snapshot,target),"all source snapshots");
need(eq(domain.counts,counts)&&domain.native_acceptance===false&&domain.inherited_replay_keys===0,"source domain bounds/status");
need(Object.keys(before.files).length===8228&&Object.keys(before.files).filter(p=>p.startsWith("lean/")).length===8218,"complete selected input file counts");
need(eq(pin(enc(before.files)),before.source.input_inventory),"whole current input inventory pin");
const modules={};let registryCount=0;
for(const [path,row] of Object.entries(before.files)){
 need(row.mode==="100644"&&goodPin(row.identity)&&!path.startsWith("/")&&!path.split("/").some(x=>!x||x==="."||x===".."),"typed regular source "+path);
 if(path.startsWith("lean/P196/")&&path.endsWith(".lean")){const n=path.slice(5,-5).replaceAll("/",".");need(!Object.hasOwn(modules,n),"distinct native module");modules[n]=row.identity.sha256;need(gw.weights[n]===row.identity.bytes,"actual source byte weight "+n);}
 if(path.startsWith("lean/registry.d/")&&path.endsWith(".json"))registryCount++;
}
need(Object.keys(modules).length===7525&&registryCount===688&&eq(modules,domain.modules_sha256),"exact module/hash/fragment domains");
for(const [p,v] of Object.entries(native.native_files))need(eq(before.files[p].identity,v),"native current control "+p);
for(const a of native.audits)need(eq(before.files[a.path].identity,a.identity),"literal current audit "+a.name);
need(native.audits.length===5&&native.toolchain===reg.toolchain&&eq([...reg.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"].sort()),"toolchain/axiom domain literal");
const regModules=new Set();for(const row of Object.values(reg.projects))for(const n of row.modules)regModules.add(n);
need(Object.keys(reg.projects).length===688&&eq([...regModules].sort(),Object.keys(modules).sort()),"complete registry coverage");
const registryHash=pin(flat(reg)).sha256,sourceHash=pin(flat({modules,registry:registryHash,toolchain:reg.toolchain})).sha256;
need(registryHash===domain.registry_sha256&&registryHash===gw.registry_sha256,"literal registry semantic encoding");
need(sourceHash===domain.source_tree_sha256&&sourceHash===gw.source_tree_sha256&&sourceHash===before.source.source_tree_sha256,"complete source tree semantic encoding");
const changed={"lean/P196/DigitCarry/Centres/CompanionRuns/Overflow.lean":{bytes:5475,sha256:"3687545516c3537ef9ba4a8fc80ac76be518e901e16591e36268d3f1682f89d1",git_blob:"502da8ce407a4f69aa06945845cca902eb38f0a7"},"lean/P196/Periodic/UniformFamilies/RegularNoReturn/Schema.lean":{bytes:4899,sha256:"c6f11852513bec45974a442c85b7379b00a2ed7eb0e9432ed44c640e2bb8a6f9",git_blob:"6c4e5ce87ec56ed46fec14d720cd5e4d1ebddde5"}};
for(const [p,v] of Object.entries(changed))need(eq(before.files[p].identity,v),"exact repaired source "+p);
group="exact_graph_and_four_plan";
const names=Object.keys(modules).sort(),graph=gw.graph,weights=gw.weights;
need(eq(Object.keys(graph).sort(),names)&&eq(Object.keys(weights).sort(),names),"full graph/weight domains");
const reverse=Object.fromEntries(names.map(n=>[n,[]])),degree={};
for(const n of names){need(Number.isSafeInteger(weights[n])&&weights[n]>=0&&Array.isArray(graph[n])&&new Set(graph[n]).size===graph[n].length&&graph[n].every(d=>Object.hasOwn(graph,d)),"typed local dependencies "+n);degree[n]=graph[n].length;for(const d of graph[n])reverse[d].push(n);}
const ready=names.filter(n=>degree[n]===0);let seen=0;while(ready.length){const n=ready.pop();seen++;for(const c of reverse[n])if(--degree[c]===0)ready.push(c);}
need(seen===7525,"complete acyclic graph");
const graphHash=pin(enc(graph)).sha256;need(graphHash===summary.graph_sha256&&graphHash===four.graph_sha256&&graphHash===shared.graph_sha256,"semantic graph hash exact");
const own=[[],[],[],[]],totals=[0,0,0,0],cmp=(a,b)=>weights[b]-weights[a]||(a<b?-1:a>b?1:0);
for(const n of [...names].sort(cmp)){let i=0;for(let j=1;j<4;j++)if(totals[j]<totals[i])i=j;own[i].push(n);totals[i]+=Math.max(1,weights[n]);}
function sum(ns){let n=0;for(const x of ns)n+=weights[x];return n;}
const parts4=own.map((xs,i)=>{const closure=new Set(xs),pending=[...xs];while(pending.length)for(const d of graph[pending.pop()])if(!closure.has(d)){closure.add(d);pending.push(d);}return{partition:i,targets:[...xs].sort(),closure:[...closure].sort(),target_source_bytes:sum(xs),closed_source_bytes:sum(closure)};});
const expect4={schema:"p196.public-full.four-compilation-closures.v1",module_count:7525,graph_sha256:graphHash,partitions:parts4,native_acceptance:false,inherited_replay_credit:0};
need(eq(four,expect4)&&raw["current-four-plan.json"]===enc(expect4),"literal deterministic four plan whole");
group="exact_shared_prefix_plan";
const mult=Object.fromEntries(names.map(n=>[n,0]));for(const p of parts4)for(const n of p.closure)mult[n]++;
const common=new Set(names.filter(n=>mult[n]>1)),indeg={},children={};for(const n of common){need(graph[n].every(d=>common.has(d)),"closed common supplier "+n);indeg[n]=graph[n].length;children[n]=[];}for(const n of common)for(const d of graph[n])children[d].push(n);
const heap=[];function push(n){heap.push(n);let i=heap.length-1;while(i>0){const p=(i-1)>>1;if(cmp(heap[p],heap[i])<=0)break;[heap[i],heap[p]]=[heap[p],heap[i]];i=p;}}function pop(){const n=heap[0],x=heap.pop();if(heap.length){heap[0]=x;let i=0;while(true){let j=2*i+1;if(j>=heap.length)break;if(j+1<heap.length&&cmp(heap[j+1],heap[j])<0)j++;if(cmp(heap[i],heap[j])<=0)break;[heap[i],heap[j]]=[heap[j],heap[i]];i=j;}}return n;}
for(const n of common)if(indeg[n]===0)push(n);const ordered=[];while(heap.length){const n=pop();ordered.push(n);for(const c of children[n].sort())if(--indeg[c]===0)push(c);}
need(ordered.length===common.size&&common.size===6605,"exact current common domain/order");
const parts=[];for(let i=0;i<32;i++){const xs=ordered.slice(Math.floor(ordered.length*i/32),Math.floor(ordered.length*(i+1)/32));parts.push({index:i,kind:"common",job:"common"+String(i).padStart(2,"0"),targets:[...xs].sort(),topological_targets:xs,predecessors:Array.from({length:i},(_,j)=>j),new_source_bytes:sum(xs)});}
for(let j=0;j<4;j++){const xs=parts4[j].closure.filter(n=>!common.has(n));parts.push({index:32+j,kind:"downstream",job:"tail"+j,targets:xs,topological_targets:null,predecessors:Array.from({length:32},(_,i)=>i),original_partition:j,new_source_bytes:sum(xs)});}
const owners={},proofs=[];for(const p of parts){const prior=new Set(p.predecessors.flatMap(i=>parts[i].targets)),fresh=new Set(p.targets),domainSet=new Set([...prior,...fresh]);for(const n of fresh){need(!prior.has(n)&&!Object.hasOwn(owners,n)&&graph[n].every(d=>domainSet.has(d)),"one complete dependency-closed owner "+n);owners[n]=p.index;}if(p.kind==="common"){const done=new Set(prior);for(const n of p.topological_targets){need(graph[n].every(d=>done.has(d)),"topological source "+n);done.add(n);}}proofs.push({index:p.index,prerequisite_modules:prior.size,fresh_modules:fresh.size,closed_source_bytes:sum(domainSet),dependency_closed:true});}
const expectS={schema:"p196.public-full.closed-prefix-schedule.v1",status:"SOURCE_PLAN_NO_NATIVE_ACCEPTANCE",module_count:7525,graph_sha256:graphHash,literal_four_plan:pin(enc(expect4)),common_batches:32,common_modules:common.size,exclusive_modules:7525-common.size,common_topological_order:ordered,parts,module_owners:owners,proofs,scheduled_compilation_memberships:7525,duplicated_compilation_memberships:0,largest_common_new_modules:Math.max(...parts.slice(0,32).map(p=>p.targets.length)),largest_downstream_new_modules:Math.max(...parts.slice(32).map(p=>p.targets.length)),native_acceptance:false,inherited_replay_credit:0,elapsed_success:null};
need(Object.keys(owners).length===7525&&eq(shared,expectS)&&raw["current-shared-plan.json"]===enc(expectS),"whole literal shared plan reproduction");
need(summary.common_modules===6605&&summary.exclusive_modules===920&&summary.common_batches===32&&summary.total_batches===36&&assessment.common_modules===6605&&assessment.exclusive_modules===920,"all actual schedule reports join");
return{schema:"p196.public-full.common03-measured-data-result.v1",status:"PASS_COMPLETE_CURRENT_SOURCE_DATA_JOIN_ONLY",input:pin(inputRaw),checks,groups,whole_inputs:Object.keys(raw).length,whole_input_bytes:Object.values(I.inputs).reduce((s,p)=>s+p.bytes,0),target,provider,whole_outputs:summary.files,complete_parts:{count:partCount,total_bytes:total,all_parts_compared_to_whole_output:true,independent_original_archive_acquisition:false},counts,graph_sha256:graphHash,source_tree_sha256:sourceHash,registry_sha256:registryHash,schedule:{common_modules:6605,exclusive_modules:920,common_batches:32,total_batches:36,jobs:37,edges:660,common_target_counts:parts.slice(0,32).map(p=>p.targets.length),tail_target_counts:parts.slice(32).map(p=>p.targets.length),scheduled_compilation_memberships:7525,duplicated_compilation_memberships:0},actual_owned_cases:{source:65,custody:12,native_calls:0},required_future_native:{fresh_compilations:7525,fresh_official_same_object_replays:7525,literal_audits:5,first_job:"common00",old_products:[],inherited_replay_credit:0},qualification:"This pure JavaScript data replay authenticates and joins already-retained actual source-measurement outputs and reports. It does not execute Python or Lean, does not acquire an original Action endpoint, does not admit any old compilation product, and supplies no current native acceptance."};
};