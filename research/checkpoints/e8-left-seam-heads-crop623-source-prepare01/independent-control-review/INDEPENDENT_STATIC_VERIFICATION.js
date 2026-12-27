// Independent read-only JavaScript verification. No Lean/Python/runtime/original operation is performed.
async function auditSources(q){
const H=eval(load("RootRecoveryUtilitiesSource")), G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
const canon=x=>JSON.stringify(H.canon(x)),eq=(a,b)=>canon(a)===canon(b);
const p=load(q+"packet").json,b=load(q+"bundle"),all=load(q+"payloads"),desc=load(q+"closed_source_descriptor").json,C=load(q+"constants");
const checks=load(q+"checks"), evidence={schemas:[],sources:[],reviews:[],dependency_walks:[],left_repair:{}};
function ck(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok){store(q+"checks",checks);throw Error(name);}}
const pin3=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
function bound(d,label){const a=b[d.path];ck(label+" complete local payload",!!a&&eq(a.pin,pin3(d)),{path:d.path,pin:pin3(d)});return a;}
const original=b["dependencies/ORIGINAL622_MODULES.json"].json;
const crop=all[p.checkpoint+"/references/ACTUAL_CROP623_MODULES.json"].json;
const req=load(q+"required_records").json, rec=req.records, names=Object.keys(rec).sort(),modules=p.target_order;
ck("accepted forest sizes",Object.keys(original).length===622&&Object.keys(crop).length===623);
for(const [m,r] of Object.entries(original))ck("Crop preserves original622 complete record "+m,eq(crop[m],r));
const cropOnly=Object.keys(crop).filter(m=>!(m in original));
ck("Crop has exactly its admitted single added record",eq(cropOnly,["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]));
ck("required map100 equals input closure complete records",names.length===100&&eq(rec,load(q+"input_closure").json.records));
ck("required map does not include Crop or any pending target",cropOnly.every(m=>!(m in rec))&&modules.every(m=>!(m in rec)));
for(const [m,r] of Object.entries(rec))ck("required original/current accepted complete equality "+m,eq(r,original[m])&&eq(r,crop[m]));
ck("descriptor source order",eq(desc.target_order,modules)&&eq(desc.targets.map(t=>t.module),modules));
for(let i=0;i<modules.length;i++){
 const m=modules[i],t=desc.targets[i],s=p.source_files[i],cfg=p.current_source_reviews[m],a=Object.values(b).find(z=>z.pin.git_blob===s.git_blob);
 ck(m+" exact selected complete source",!!a&&eq(a.pin,pin3(s))&&eq(a.pin,pin3(t)));
 const S=bound(cfg.packet,m+" packet"),A=bound(cfg.api,m+" API"),D=bound(cfg.dependencies,m+" deps"),R=bound(cfg.peer,m+" genuine"),U=bound(cfg.custody,m+" custody");
 ck(m+" schema adapters exact",S.json.schema===cfg.packet_schema&&A.json.schema===cfg.api_schema&&D.json.schema===cfg.dependencies_schema&&R.json.schema===cfg.peer_schema&&U.json.schema===cfg.custody_schema);
 ck(m+" exact packet source shape and pin",eq(S.json.source,cfg.packet_source_expected)&&eq(pin3(S.json.source),a.pin));
 ck(m+" exact genuine subject and status",R.json.status===cfg.peer_status&&eq(pin3(R.json.source),a.pin)&&eq(pin3(R.json[cfg.peer_packet_field]),S.pin));
 ck(m+" exact genuine count",cfg.peer_count_path.reduce((o,k)=>o[k],R.json)===cfg.check_count);
 ck(m+" exact custody fields",eq(U.json,cfg.custody_expected_fields));
 ck(m+" accepted100 supplier fields",eq(D.json[cfg.records_field],rec));
 const oldPending=D.json.pending_suppliers||{};
 ck(m+" preserved historical pending document",eq(oldPending,cfg.historical_pending_sources));
 let total=0;for(const cs of cfg.check_sets){const z=bound(cs,m+" genuine checkset").json;ck(m+" genuine full check set "+cs.path,z.schema===cs.schema&&Array.isArray(z.checks)&&z.checks.length===cs.count&&z.checks.every(c=>c[cs.pass_field]===cs.pass_value));total+=cs.count;}
 ck(m+" complete genuine check total",total===cfg.check_count);
 const imports=[...a.text.matchAll(/^import[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)].map(x=>x[1]);
 const options=[...a.text.matchAll(/^set_option[^\r\n]*$/gm)].map(x=>x[0]);
 const ns=[...a.text.matchAll(/^namespace[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)].map(x=>x[1]);
 const ends=[...a.text.matchAll(/^end[ \t]+([A-Za-z0-9_.]+)[ \t]*$/gm)].map(x=>x[1]);
 ck(m+" complete source imports/options/scope",eq(imports,t.imports)&&eq(imports,A.json.imports)&&eq(options,t.options)&&eq(options,A.json.options)&&eq(ns,[t.namespace])&&eq(ends,[t.namespace]));
 const prints=[...a.text.matchAll(/^#print axioms ([A-Za-z0-9_.'\u00a0-\uffff]+)[ \t]*$/gm)].map(x=>x[1].includes(".")?x[1]:t.namespace+"."+x[1]);
 ck(m+" exact namespace-contained print order",eq(prints,t.endpoints)&&eq(prints,s.endpoints)&&a.text.lastIndexOf("#print axioms")<a.text.lastIndexOf("end "+t.namespace));
 ck(m+" raw inherited forbidden-token scan",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(a.text));
 const pub=A.json[t.api_public_types_field];ck(m+" reviewed public list count",pub.length===t.endpoints.length&&[5,3,3][i]===pub.length);
 const decs=A.json.declarations;
 for(const row of t.intended_types){
  const pp=pub.find(x=>x[t.api_endpoint_fields.name]===row.endpoint);
  ck(row.endpoint+" complete reviewed type identity",!!pp&&pp[t.api_endpoint_fields.statement]===row.statement&&row.source_header===row.statement&&eq(G.textPin(row.statement),row.statement_pin));
  ck(row.endpoint+" exact unique declared source header",a.text.split(row.source_header).length===2&&a.text.includes(row.source_header+" := by"));
 }
 for(const d of decs){
  const head=d.header||d.type||d.type_text; const def=d.definition||d.definition_text;
  if(head!==undefined)ck(m+" own declaration header slice "+d.name,a.text.slice(d.start_utf16,d.type_end_utf16).trimEnd()===head.trimEnd());
  if(def!==undefined)ck(m+" own declaration definition slice "+d.name,a.text.slice(d.start_utf16,d.end_utf16).trimEnd()===def.trimEnd());
 }
 const earlier=new Set(modules.slice(0,i)),seen=new Set(),pending=new Set(),active=new Set(),edges=[];
 function walk(x){
  if(!x.startsWith("P196."))return;
  if(earlier.has(x)){pending.add(x);if(active.has(x))throw Error("pending cycle");active.add(x);for(const z of desc.targets.find(t=>t.module===x).imports)walk(z);active.delete(x);return;}
  ck(m+" import belongs to accepted context "+x,!!crop[x]&&!modules.includes(x));
  if(seen.has(x))return;seen.add(x);for(const z of crop[x].imports)walk(z);
 }
 for(const z of imports)walk(z);
 const required=[...seen].sort(),predecessors=[...pending].sort();
 ck(m+" computed closure exact100",eq(required,names)&&eq(required,t.required_project_dependency_names)&&eq(required,req.per_target[m].names));
 ck(m+" computed pending ancestors",eq(predecessors,[...t.pending_same_cohort].sort())&&eq(predecessors,[...s.pending_same_cohort].sort()));
 evidence.dependency_walks.push({module:m,imports,required_names:required,pending_ancestors:predecessors,required_records:rec});
 evidence.sources.push({module:m,source:a.pin,api:A.pin,packet:S.pin,endpoints:prints,imports,options,public_types:t.intended_types});
 evidence.reviews.push({module:m,review:R.pin,custody:U.pin,check_count:total,status:R.json.status,record_count:names.length,settled_math_reproved:false});
}
const old=b["history/LEFT_FAILED_SOURCE.lean"],now=Object.values(b).find(z=>z.pin.git_blob===p.source_files[0].git_blob),inv=b["history/LEFT_REPAIR_EXACT_INVERSE.json"].json,qual=b["specification/LEFT_REPAIR_QUALIFICATION.json"].json;
ck("LEFT repair qualification exact old/current",eq(qual.historical_source,old.pin)&&eq(qual.current_source,now.pin)&&eq(qual.exact_inverse,b["history/LEFT_REPAIR_EXACT_INVERSE.json"].pin));
let f=old.text;for(const r of [...inv.regions].sort((a,b)=>b.old_start_utf16-a.old_start_utf16)){
ck("LEFT old exact repair region "+r.declaration,f.slice(r.old_start_utf16,r.old_start_utf16+r.old_text.length)===r.old_text);
f=f.slice(0,r.old_start_utf16)+r.new_text+f.slice(r.old_start_utf16+r.old_text.length);}
ck("LEFT two-region forward restores full repaired source",f===now.text);
let rev=now.text;for(const r of [...inv.regions].sort((a,b)=>b.new_start_utf16-a.new_start_utf16)){
ck("LEFT new exact repair region "+r.declaration,rev.slice(r.new_start_utf16,r.new_start_utf16+r.new_text.length)===r.new_text);
rev=rev.slice(0,r.new_start_utf16)+r.old_text+rev.slice(r.new_start_utf16+r.new_text.length);}
ck("LEFT two-region reverse restores full failed source",rev===old.text&&inv.regions.length===2&&eq(inv.regions.map(r=>r.declaration).sort(),["high_append_cut","low_append_cut"]));
const A=b["sources/LEFT/SOURCE_API.json"].json;
for(const d of A.declarations)ck("LEFT all old headers retained "+d.name,old.text.includes(d.header));
for(const d of A.public_endpoints)ck("LEFT all public whole definitions retained "+d.name,old.text.includes(d.definition));
ck("LEFT27 headers and5 public declarations",A.declarations.length===27&&A.public_endpoints.length===5);
evidence.left_repair={old:old.pin,current:now.pin,qualification:qual,regions:inv.regions,all_headers:27,whole_public:5,full_forward:true,full_reverse:true};
const freeze=load(q+"api").json.functions.find(x=>x.name==="freeze").current.text;
ck("freeze first-use and intent guards preserved",["Preserve previous freeze attempt","Preserve existing local source branch","Staged paths differ","Frozen source parent or tree differs from intent","remote_ref_mutations","new_acceptance_claimed"].every(s=>freeze.includes(s)));
ck("freeze exact current output counts",freeze.includes('"target_count": 3, "printed_endpoints": 11')&&freeze.includes('"required_project_dependencies": 100'));
store(q+"source_predicate_evidence",evidence);store(q+"checks",checks);return{total:checks.length,source_count:3,endpoints:11,records:100,reused_source_checks:evidence.reviews.reduce((a,x)=>a+x.check_count,0)};}

async function auditRuntime(q){
const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource"));
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),checks=load(q+"checks"),p=load(q+"packet").json,C=load(q+"constants"),old=load(q+"baseline_constants"),a=load(q+"api").json,fn=Object.fromEntries(a.functions.map(x=>[x.name,x.current.text])),wf=load(q+"workflow").text;
const all={...load(q+"payloads"),...load(q+"inherited_texts")},bindings=load(q+"independent_whole").runtime_checkout,byPath=Object.fromEntries(bindings.map(x=>[x.path,x])),consumers=[];
function ck(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok){store(q+"checks",checks);throw Error(name);}}
function ordinary(role,d){const x=all[d.path];ck("runtime consumer descriptor exact "+role,!!x&&x.pin.bytes===d.bytes&&x.pin.sha256===d.sha256&&!!byPath[d.path]);consumers.push({role,path:d.path,pin:x.pin,source_domain:"CONTROLS"});}
for(const [role,d]of Object.entries(C.HELPERS))ordinary(role,d);
for(const [role,d]of Object.entries(C.ARTIFACTS))ordinary(role+" parts_manifest",d.parts_manifest);
ordinary("current input plan",C.ORIGINAL_INTAKE.plan);
for(const d of C.SOURCE_CONTROL_BINDINGS)ordinary(d.role,{path:d.control_path,sha256:d.sha256,bytes:d.bytes});
ordinary("driver",load(q+"outer_plan").json.runner);
ordinary("static inputs",{path:C.C11+"/STATIC_FILES.json",...{sha256:load(q+"static_inputs").pin.sha256,bytes:load(q+"static_inputs").pin.bytes}});
const st=load(q+"static_inputs").json;
for(const d of st.bundle_files)ordinary("current bundle file",{path:p.checkpoint+"/"+d.path,sha256:d.sha256,bytes:d.bytes});
for(const d of st.maintenance_files)ordinary("fixed maintenance evidence",{path:C.C11+"/"+d.path,sha256:d.sha256,bytes:d.bytes});
const base=all[C.ARTIFACTS.base.parts_manifest.path].json,delta=all[C.ARTIFACTS.delta.parts_manifest.path].json;
ck("base parts13 exact complete manifest",base.parts.length===13&&base.archive_sha256===C.ARTIFACTS.base.archive.sha256&&base.archive_bytes===C.ARTIFACTS.base.archive.bytes);
ck("Crop parts57 exact complete original manifest",delta.parts.length===57&&delta.original_member_sha256===C.ARTIFACTS.delta.archive.sha256&&delta.original_member_bytes===C.ARTIFACTS.delta.archive.bytes&&delta.original_member_git_blob_created===false);
let n=0;for(let j=0;j<base.parts.length;j++){
 const d=base.parts[j],path=C.ARTIFACTS.base.parts_manifest.path.replace(/[^/]+$/,"")+d.path,e=byPath[path]?.entry;
 ck("base part metadata and contiguous count "+j,d.index===j&&d.path==="part-"+String(j).padStart(3,"0")+".bin"&&!!e&&e.type==="blob"&&e.mode==="100644"&&e.size===d.bytes);
 n+=d.bytes;consumers.push({role:"opaque base part",path,git_blob:e.sha,sha256:d.sha256,bytes:d.bytes,opaque_body_read:false});
}
ck("base parts total",n===base.archive_bytes);
n=0;for(let j=0;j<delta.parts.length;j++){
 const d=delta.parts[j],e=byPath[d.path]?.entry;
 ck("Crop part metadata and contiguous coverage "+j,d.offset===n&&!!e&&e.sha===d.git_blob_sha&&e.type==="blob"&&e.mode==="100644"&&e.size===d.bytes);
 ck("Crop part exact manifest sibling path "+j,d.path===C.ARTIFACTS.delta.parts_manifest.path.replace(/[^/]+$/,"")+"part-"+String(j).padStart(3,"0")+".bin");
 n+=d.bytes;consumers.push({role:"opaque Crop part",path:d.path,git_blob:e.sha,sha256:d.sha256,bytes:d.bytes,offset:d.offset,opaque_body_read:false});
}
ck("Crop exact total and no predicted whole checkout",n===236498828&&n===delta.original_member_bytes&&!byPath[C.ARTIFACTS.delta.logical_archive_path]);
const bun=C.SOURCE_BINDING.bundle,be=byPath[bun.path]?.entry;ck("original source bundle identity metadata",!!be&&be.size===bun.bytes&&be.sha==="dc5937637d549d15cb614e094bcc56ae25b57a3d");consumers.push({role:"original source bundle",path:bun.path,git_blob:be.sha,sha256:bun.sha256,bytes:bun.bytes,opaque_body_read:false});
ck("all runtime consumers plus outer/WF exhaust137 selectors",eq([...new Set([...consumers.map(x=>x.path),C.C11+"/plan.json",C.WORKFLOW])].sort(),p.checkout_paths.slice().sort()));
const input=all[C.ORIGINAL_INTAKE.plan.path];ck("entire actual input plan unchanged",eq(input.json,C.INPUT_PLAN_VALUE)&&input.pin.sha256===C.ACCEPTED.source_plan_sha256&&eq(C.ACCEPTED,old.ACCEPTED));
for(const k of ["HELPERS","ARTIFACTS","SOURCE_BINDING","ORIGINAL_INTAKE","SOURCE_CONTROL_BINDINGS","LIMITS","NEW_GATE","UTILITY","LEGACY","RESULT_INTAKE","INPUT_VALIDATOR_PATH","INPUT_VALIDATOR_SHA","ORIGINAL_RUNTIME","ORIGINAL_NATIVE_LIMITS","NATIVE_RESULT_INTAKE","TOOLS_TREE","CATALOG_SHA","VERIFY_SHA"]){ck("unchanged inherited runtime authority "+k,eq(C[k],old[k]));}
ck("fixed current c458 and restore48add",C.INPUT_VALIDATOR_SHA==="54798043c8c6743f44e7556f093414652963230fcf2fb361bf99d61c6c627e26"&&C.HELPERS.delta_content.sha256==="a0b48d107fc983b6b2b5ac8c387f1af675cce058cbb8b824b21313923a8b8390");
ck("exact pinned descriptor contract",fn.pinned.includes('set(binding) == {"path", "sha256", "bytes"}')&&fn.pinned.includes('type(binding["bytes"]) is int and binding["bytes"] >= 0')&&eq(a.call_contracts.pinned.exact_key_set,["path","sha256","bytes"])&&a.call_contracts.pinned.zero_bytes_allowed===true);
const mp=Object.fromEntries(st.maintenance_files.map(d=>[d.path.split("/").at(-1),all[C.C11+"/"+d.path]]));
const rr=mp["reused-original-maintenance-tests.receipt.json"],reuse=mp["maintenance-tests-reuse.receipt.json"],stdout=mp["reused-original-maintenance-tests.stdout.log"],stderr=mp["reused-original-maintenance-tests.stderr.log"];
ck("maintenance original receipt exact pass and logs",rr.json.status==="PASSED"&&rr.json.exit_code===0&&rr.json.stdout_sha256===stdout.pin.sha256&&rr.json.stderr_sha256===stderr.pin.sha256);
ck("maintenance104 unchanged tools and0 newtest/proof",reuse.json.original_receipt_sha256===rr.pin.sha256&&reuse.json.current_tools_tree===C.TOOLS_TREE&&reuse.json.original_tools_tree===C.TOOLS_TREE&&reuse.json.new_test_invocations===0&&reuse.json.proof_calls===0&&stderr.text.includes("Ran 104 tests")&&stderr.text.trimEnd().endsWith("OK"));
ck("all4 maintenance in new C11 namespace",st.maintenance_files.every(x=>byPath[C.C11+"/"+x.path]&&fn.validate_static.includes("maintenance_files")));
ck("checkout branch workflow and literal guard aligned",wf.includes("branches: ["+C.BRANCH+"]")&&wf.includes("CONTROL_REL: "+C.C11)&&wf.includes("path: e8-left-seam-heads-crop623-checkout")&&fn.common.includes('"e8-left-seam-heads-crop623-checkout"'));
ck("workflow source tuple uses only original base checkout",wf.includes("ref: "+C.BASE)&&wf.includes("persist-credentials: false")&&!wf.includes("ref: "+C.SOURCE));
ck("workflow exact current outer SHA",wf.includes("FOUNDATION_PLAN_SHA256: '"+load(q+"outer_plan").pin.sha256+"'"));
ck("all three workflow driver calls carry same source-repo",([...wf.matchAll(/--source-repo "\$GITHUB_WORKSPACE\/([^"]+)"/g)].map(m=>m[1])).every(x=>x==="e8-left-seam-heads-crop623-checkout")&&([...wf.matchAll(/--source-repo "\$GITHUB_WORKSPACE\/([^"]+)"/g)]).length===3);
ck("workflow all3 phases externally bounded1260",([...wf.matchAll(/timeout --signal=TERM --kill-after=30s 1260s python3/g)]).length===3);
ck("first attempt and immutable context preserved",a.functions.find(x=>x.name==="first_attempt").whole_unchanged&&fn.first_attempt.includes('current["run_attempt"] == 1')&&fn.first_attempt.includes('runs["total_count"] == len(runs["workflow_runs"]) == 1')&&fn.common.includes('"push"'));
ck("no artifact or ownlog download in preparer first guard",!fn.first_attempt.includes("/artifacts")&&!fn.first_attempt.includes("/logs"));
ck("source maintenance exact zero proof scope guard",fn.source_maintenance.includes("0 new/changed Lean file(s), 0 removed module(s); building 0 module(s); auditing 0 project(s)")&&fn.source_maintenance.includes("[axioms] 0 endpoints checked"));
ck("runtime permission read-only and concurrency preserved",wf.includes("contents: read")&&wf.includes("actions: read")&&!wf.includes("contents: write")&&wf.includes("cancel-in-progress: false"));
ck("fresh CI path matched by push filter",wf.includes(C.C11+"/**")&&load(q+"independent_whole").additions.some(x=>x.path===C.C11+"/hosted_primitive_two_prepare.py"));
for(const key of ["current_source_freeze","current_source_commit","current_source_tree","current_bundle","current_frozen_plan","native_result"])ck("future actual output remains null "+key,p[key]===null);
ck("no acceptance credited",p.accepted_new_modules===0&&p.accepted_new_endpoints===0&&p.source_only===true);
store(q+"runtime_consumer_evidence",{consumers,complete_consumers:consumers.length,workflow_checkout_count:137,base_parts:13,crop_parts:57,opaque_body_reads:0,sourceproof_actions:0,all_actual_control_paths_exact:true,whole:load(q+"independent_whole").candidate});
store(q+"checks",checks);return{checks:checks.length,consumers:consumers.length};
}

async function auditWhole(q){
const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),tr=eval("("+load("pg_sixth03_tree_fn")+")"),resolve=eval("("+load("pg_three_native_resolve_fn")+")");
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const cfg=load(q+"config"),pa=load(q+"packet"),p=pa.json,author=load(q+"whole").json,checks=load(q+"checks"),payloads=load(q+"payloads");
function ck(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok){store(q+"checks",checks);throw Error(name);}}
const meta=load(q+"candidate_metadata"),parent=load(q+"parent_metadata"),donor=load(q+"executed_baseline_metadata");
ck("fresh candidate identity",meta.sha===cfg.candidate&&meta.tree.sha===cfg.tree&&eq(meta.parents.map(x=>x.sha),[cfg.parent]));
ck("fresh fixed parent tree",parent.sha===cfg.parent&&parent.tree.sha===cfg.parent_tree);
ck("fresh actually executed donor tree",donor.sha===p.actually_executed_baseline.head&&donor.tree.sha===p.actually_executed_baseline.tree);
const files=[...p.files,{path:p.additional_self_path,...pa.pin}],byPath=Object.fromEntries(files.map(f=>[f.path,f]));
ck("79 additive files unique",files.length===79&&Object.keys(byPath).length===79);
const trie={children:{}};
for(const f of files){const parts=f.path.split("/");ck("safe expected file path "+f.path,parts.every(z=>z&&z!=="."&&z!=="..")&&!f.path.startsWith("/"));let t=trie;for(const name of parts.slice(0,-1)){t.children[name]??={children:{}};t=t.children[name];}ck("unique trie leaf "+f.path,!t.children[parts.at(-1)]);t.children[parts.at(-1)]={file:f};}
const nodes=[],normalize=es=>es.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>a.path.localeCompare(b.path));
async function rec(path,base,t){
 const b=base?await tr(base):{tree:[]};const map=Object.fromEntries(b.tree.map(e=>[e.path,{path:e.path,mode:e.mode,type:e.type,sha:e.sha}]));
 for(const [name,k]of Object.entries(t.children)){
  if(k.file){ck("no parent overwrite "+k.file.path,!map[name]);map[name]={path:name,mode:"100644",type:"blob",sha:k.file.git_blob};}
  else{ck("parent child is directory "+path+"/"+name,!map[name]||map[name].type==="tree");map[name]={path:name,mode:"040000",type:"tree",sha:await rec(path?path+"/"+name:name,map[name]?.sha||null,k)};}
 }
 const entries=Object.values(map),sha=G.treeHash(entries),observed=await tr(sha);
 ck("fresh full expected canonical node "+(path||"/"),observed.sha===sha&&!observed.truncated&&eq(normalize(observed.tree),normalize(entries)),{path,sha,old:base,entries:entries.length});
 const a=author.changed_nodes.find(n=>n.path===path);ck("author node matches independent reconstruction "+(path||"/"),!!a&&a.tree===sha&&eq(normalize(a.entries),normalize(entries)));
 nodes.push({path,before_sha:base,before_entries:normalize(b.tree),sha,expected_entries:normalize(entries),fresh_complete_metadata:observed});return sha;
}
const predicted=await rec("",cfg.parent_tree,trie);
ck("independent overlay reproduces entire candidate tree",predicted===cfg.tree&&nodes.length===29&&author.changed_nodes.length===29);
const additions=[];
for(const f of files){const z=await resolve(cfg.tree,f.path),a=payloads[f.path];ck("fresh ordinary candidate binding "+f.path,z.exists&&z.entry.type==="blob"&&z.entry.mode==="100644"&&z.entry.sha===f.git_blob&&z.entry.size===f.bytes);ck("candidate leaf full text custody "+f.path,!!a&&a.pin.git_blob===f.git_blob&&a.pin.bytes===f.bytes&&a.pin.sha256===f.sha256);additions.push({path:f.path,pin:a.pin,chain:z.chain,entry:z.entry});}
const wf=load(q+"workflow").text,m=wf.match(/          sparse-checkout: \|\n([\s\S]*?)\n      - name:/);ck("unique literal sparse checkout block",!!m&&(wf.match(/sparse-checkout: \|/g)||[]).length===1);
const sparse=m[1].split("\n").filter(x=>x.trim()).map(x=>x.trim().replace(/^\//,""));
ck("actual workflow137 exact selected paths",sparse.length===137&&new Set(sparse).size===137&&eq(sparse,p.checkout_paths));
const inv=load(q+"runtime_inventory").json.paths,byInv=Object.fromEntries(inv.map(x=>[x.path,x])),inherited=load(q+"inherited_texts"),bindings=[];
for(const path of sparse){
 const row=byInv[path];ck("workflow path has complete current binding "+path,!!row);
 const z=await resolve(cfg.tree,path);ck("fresh runtime checkout regular leaf "+path,z.exists&&z.entry.type==="blob"&&z.entry.mode==="100644"&&z.entry.sha===row.git_blob,{path,sha:z.entry?.sha});
 if(!byPath[path]){
  const [old,base]=await Promise.all([resolve(donor.tree.sha,path),resolve(cfg.parent_tree,path)]);
  ck("inherited runtime leaf equals executed donor and fixed parent "+path,old.exists&&base.exists&&old.entry.sha===z.entry.sha&&base.entry.sha===z.entry.sha&&old.entry.mode===z.entry.mode&&base.entry.mode===z.entry.mode);
 }
 const text=payloads[path]||inherited[path];
 if(text)ck("runtime ordinary payload exact bytes "+path,text.pin.git_blob===z.entry.sha&&text.pin.bytes===z.entry.size);
 else ck("opaque runtime metadata only "+path,row.opaque_body_unread===true);
 bindings.push({path,entry:z.entry,chain:z.chain,origin:byPath[path]?"NEW_CURRENT_EXACT_ALIAS":"INHERITED_EXECUTED_AND_PARENT",body_read:!!text});
}
ck("exact opaque and ordinary runtime counts",bindings.filter(x=>!x.body_read).length===71&&bindings.filter(x=>x.body_read).length===66);
const bp=load(q+"baseline_packet").json,bc=load(q+"baseline_constants"),donorBindings=[];
const donorPaths=[
 {path:bc.C11+"/hosted_primitive_two_prepare.py",pin:bp.controls.driver},
 {path:bc.WORKFLOW,pin:bp.controls.workflow},
 {path:bc.C11+"/plan.json",pin:bp.controls.outer_plan},
 {path:bc.C11+"/STATIC_FILES.json",pin:bp.controls.static_inputs},
 {path:bp.checkpoint+"/bundle/proof_plan.json",pin:bp.controls.proof_plan},
 {path:bp.checkpoint+"/bundle/specification/THREE_SOURCE_TARGET_DESCRIPTOR.json",pin:bp.controls.closed_source_descriptor}
];
for(const f of donorPaths){const z=await resolve(donor.tree.sha,f.path);ck("actual donor control bound "+f.path,z.exists&&z.entry.type==="blob"&&z.entry.sha===f.pin.git_blob&&z.entry.size===f.pin.bytes);donorBindings.push({path:f.path,pin:f.pin,entry:z.entry,chain:z.chain});}
const result={schema:"e8-left-seam-heads-source-prepare01-independent-whole-candidate-v1",status:"PASS_COMPLETE_CANONICAL_TREE_AND_RUNTIME_CHECKOUT",candidate:cfg.candidate,tree:cfg.tree,parent:cfg.parent,parent_tree:cfg.parent_tree,complete_commit_metadata:meta,parent_metadata:parent,executed_donor_metadata:donor,independent_prediction:predicted,additions,addition_count:additions.length,complete_changed_nodes:nodes,changed_node_count:nodes.length,runtime_checkout:bindings,runtime_checkout_count:bindings.length,actually_executed_controls:donorBindings,overwrites:0,deletions:0,unlisted_changes:0,opaque_body_reads:0,ref_actions:0};
store(q+"independent_whole",result);store(q+"checks",checks);return{checks:checks.length,additions:additions.length,nodes:nodes.length,checkout:bindings.length};
}
