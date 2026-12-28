import fs from "node:fs";
import path from "node:path";
import { createHash } from "node:crypto";
const H=text=>{const b=Buffer.from(text,"utf8");return {bytes:b.length,sha256:createHash("sha256").update(b).digest("hex"),git_blob:createHash("sha1").update("blob "+b.length+"\0").update(b).digest("hex")};};
function checkProjectRetry(I,H){
 const C=[],ck=(name,pass)=>{C.push({name,pass:pass===true});if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const apply=(obj,frames,reverse=false)=>{const o=JSON.parse(JSON.stringify(obj));for(const f of (reverse?frames.slice().reverse():frames)){let p=o;for(const k of f.path.slice(0,-1))p=p[k];const k=f.path.at(-1),be=reverse?f.after_exists:f.before_exists,bv=reverse?f.after:f.before,ae=reverse?f.before_exists:f.after_exists,av=reverse?f.before:f.after;if(Object.hasOwn(p,k)!==be||(be&&!eq(p[k],bv)))throw Error("Frame before "+f.path.join("."));if(ae)p[k]=av;else delete p[k];}return o;};
 ck("actual_core",I.actual.sha==="100db472c581e41edc1a23532cfb64fbcde7970c"&&I.actual.tree.sha==="f4691493c47cfc980f68c9821bb1c86e1dcbfe95");
 ck("sole_retired_parent",I.actual.parents.length===1&&I.actual.parents[0].sha==="9c98dde751f3904d263b633eb41632f4b0bb80cc");
 ck("eight_pairs",I.delta.pairs.length===8);
 for(const pair of I.delta.pairs){
  const a=I.before[pair.file],b=I.current[pair.file];
  ck("before_pin_"+pair.file,eq(H(a),pair.before_pin));
  ck("after_pin_"+pair.file,eq(H(b),pair.after_pin));
  if(pair.kind==="json-frames"){
   ck("forward_"+pair.file,eq(apply(JSON.parse(a),pair.frames),JSON.parse(b)));
   ck("inverse_"+pair.file,eq(apply(JSON.parse(b),pair.frames,true),JSON.parse(a)));
  }else{
   let f=a,r=b;for(const x of pair.frames){if(f.split(x.before).length!==2)throw Error("Nonunique forward");f=f.replace(x.before,x.after);}
   for(const x of pair.frames.slice().reverse()){if(r.split(x.after).length!==2)throw Error("Nonunique reverse");r=r.replace(x.after,x.before);}
   ck("forward_"+pair.file,f===b);ck("inverse_"+pair.file,r===a);
  }
 }
 ck("exact_ten_core_paths",eq(I.diff.map(x=>x.path).sort(),[...I.delta.pairs.map(x=>I.prefix+"/"+x.file),I.prefix+"/project-closure-retry/REPAIR_DELTA.json",I.prefix+"/project-closure-retry/PARENT_NORMALIZATION.json"].sort()));
 const before=I.before["prepare_next_history_gate.py"],source=I.current["prepare_next_history_gate.py"];
 const blocks=s=>{const d=[...s.matchAll(/^(?:def|class)\s+([A-Za-z0-9_]+)/gm)].map(m=>({name:m[1],at:m.index}));return Object.fromEntries(d.map((x,i)=>[x.name,s.slice(x.at,d[i+1]?.at??s.length)]));};
 const ba=blocks(before),bb=blocks(source);ck("twenty_eight_python_blocks",Object.keys(ba).length===28&&eq(Object.keys(ba),Object.keys(bb)));
 for(const n of Object.keys(ba))ck("literal_python_block_"+n,ba[n]===bb[n]);
 const methods=s=>{const d=[...s.matchAll(/^    def\s+([A-Za-z0-9_]+)/gm)].map(m=>({name:m[1],at:m.index}));return Object.fromEntries(d.map((x,i)=>[x.name,s.slice(x.at,d[i+1]?.at??s.length)]));};
 const ma=methods(ba.NativeGate),mb=methods(bb.NativeGate);ck("seven_native_methods",Object.keys(ma).length===7&&eq(Object.keys(ma),Object.keys(mb)));
 for(const n of Object.keys(ma))ck("literal_native_method_"+n,ma[n]===mb[n]);
 ck("literal_strict_stage",eq(H(mb.stage),I.delta.native_stage));
 ck("sixty_eight_roles",Object.keys(I.contract.roles).length===68&&I.leaves.length===68);
 for(const[role,p]of Object.entries(I.contract.roles)){
  const name=p.path.slice(I.prefix.length+1),text=I.roles[name],leaf=I.leaves.find(x=>x.role===role)?.leaf;
  ck("whole_current_role_"+role,eq(H(text),pin(p)));
  ck("actual_git_leaf_"+role,leaf?.type==="blob"&&leaf.sha===p.git_blob&&leaf.size===p.bytes);
 }
 const readJsonAssignment=(s,name)=>{const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error(name);const start=m.index+m[0].length;let depth=0,quote=false,escape=false;for(let j=start;j<s.length;j++){const ch=s[j];if(quote){if(escape)escape=false;else if(ch==="\\")escape=true;else if(ch==='"')quote=false;continue;}if(ch==='"'){quote=true;continue;}if(ch==="{"||ch==="[")depth++;if(ch==="}"||ch==="]"){depth--;if(depth===0)return JSON.parse(s.slice(start,j+1));}}throw Error("JSON assignment "+name);};
 const inputA=readJsonAssignment(before,"INPUT_PINS"),inputB=readJsonAssignment(source,"INPUT_PINS");
 ck("sixty_five_inputs",Object.keys(inputB).length===65&&eq(Object.keys(inputA).sort(),Object.keys(inputB).sort()));
 ck("only_project_input_changed",eq(Object.keys(inputB).filter(k=>!eq(inputA[k],inputB[k])),["PROJECT_CLOSURE.json"]));
 for(const[name,p]of Object.entries(inputB))ck("whole_executable_input_"+name,eq(H(I.roles[name]),pin(p)));
 const constants={};for(const m of source.matchAll(/^(EXPECTED_[A-Z0-9_]+)\s*=\s*/gm)){const at=m.index+m[0].length;if(source[at]==="[")constants[m[1]]=readJsonAssignment(source,m[1]);else{const exp=source.slice(at,source.indexOf("\n",at)).trim();const names=exp.split("+").map(x=>x.trim());if(!names.every(n=>/^EXPECTED_[A-Z0-9_]+$/.test(n)&&Array.isArray(constants[n])))throw Error("Expected list "+m[1]);constants[m[1]]=names.flatMap(n=>constants[n]);}}
 const project=JSON.parse(I.current["PROJECT_CLOSURE.json"]),oldProject=JSON.parse(I.before["PROJECT_CLOSURE.json"]),union=JSON.parse(I.roles["PROVIDER_UNION123.json"]),scope=JSON.parse(I.current["scope.json"]);
 const keys=["module","imports","source","object","restoration","accepted_key","acceptance_kind"],projection=union.providers.map(n=>Object.fromEntries(keys.map(k=>[k,n[k]])));
 ck("complete_current_projection_count",projection.length===123&&project.old_modules.length===123);
 const bad=oldProject.old_modules.flatMap((n,i)=>eq(n,projection[i])?[]:[i]);ck("reproduce_measured_old_mismatch",eq(bad,[122]));
 for(let i=0;i<123;i++)ck("current_project_row_"+i,eq(project.old_modules[i],projection[i]));
 ck("existing_first122_project_rows_literal",eq(project.old_modules.slice(0,122),oldProject.old_modules.slice(0,122)));
 ck("exact_seven_project_fields",I.delta.project_frames.length===7&&I.delta.project_frames.every(x=>x.path[0]==="old_modules"&&x.path[1]===122));
 ck("task16_source_content_unchanged",eq(pin(project.old_modules[122].source),pin(oldProject.old_modules[122].source)));
 ck("task16_object_content_unchanged",project.old_modules[122].object.bytes===oldProject.old_modules[122].object.bytes&&project.old_modules[122].object.sha256===oldProject.old_modules[122].object.sha256);
 ck("task16_actual_received_carrier",project.old_modules[122].source.received_commit==="7ddecea8297cd58332a5198425ffdcc306495e4d"&&project.old_modules[122].object.commit==="7ddecea8297cd58332a5198425ffdcc306495e4d"&&project.old_modules[122].object.git_blob==="424a63784a664245a10300233996d64f68796b42");
 ck("complete_old_order",eq(union.order,constants.EXPECTED_OLD_MODULES)&&eq(project.old_modules.map(x=>x.module),constants.EXPECTED_OLD_MODULES));
 ck("new_modules_exact",eq(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 ck("complete_project_order",eq(project.project_order,constants.EXPECTED_OLD_MODULES.concat(constants.EXPECTED_MODULES)));
 ck("new_target_module_order",eq(scope.targets.map(t=>t.module),constants.EXPECTED_MODULES));
 ck("new_endpoint_order",eq(scope.targets.flatMap(t=>t.endpoints),constants.EXPECTED_ENDPOINTS));
 ck("no_old_new_overlap",constants.EXPECTED_MODULES.every(n=>!constants.EXPECTED_OLD_MODULES.includes(n)));
 const seen=new Set();for(const node of [...project.old_modules,...project.new_modules]){
  const deps=node.imports.filter(n=>n.startsWith("P196."));
  ck("exact_dependency_edges_"+node.module,eq(project.project_edges[node.module],deps));
  ck("dependency_order_"+node.module,deps.every(n=>seen.has(n)));
  seen.add(node.module);
 }
 ck("complete_125_vertices",seen.size===125&&eq([...seen],constants.EXPECTED_OLD_MODULES.concat(constants.EXPECTED_MODULES)));
 ck("no_unselected_or_reexecution",project.unselected_dependencies.length===0&&project.native_reexecution_of_old===0);
 ck("fixed_native_cohort",scope.new_module_count===2&&scope.new_endpoint_count===5&&scope.new_native_stages===6&&scope.old_module_count===123&&scope.old_builds===0&&scope.old_replays===0);
 ck("prepared_scope",scope.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 ck("only_five_scope_resets",eq(I.delta.pairs.find(x=>x.file==="scope.json").frames.map(x=>x.path[0]).sort(),["status","source_commit","activation_base","root_control_review","independent_control_review"].sort()));
 ck("closed_original_receipt",I.closed.intake.original_requests===1&&I.closed.intake.parser_invocations===1&&I.closed.intake.archive_requests===0&&I.closed.intake.channel==="CLOSED"&&I.closed.parser_result.native_stage_count===0);
 ck("strict_assertion_retained",source.includes('assert project["old_modules"]==[')&&source.includes('for node in provider_union["providers"]]')&&I.delta.assertion_weakened===false);
 return {schema:"p196-root95-current-project-retry-source-checks-v1",checks:C,checks_passed:C.length,checks_failed:0,native_acceptance:false,original196_status:"UNDECIDED"};
}
function checkProjectBinding(B,contract,unbound,actual,bindingActual,cachePaths,roles,H){
 const C=[],ck=(name,pass)=>{C.push({name,pass:pass===true});if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y));
 ck("current_bound_core",contract.reviewed_commit===actual.sha&&B.source_commit===actual.sha);
 ck("bound_roles_exact",eq(contract.roles,unbound.roles)&&eq(B.roles,contract.roles));
 ck("actual_core_metadata",eq(B.source_metadata,actual)&&B.source_tree===actual.tree.sha&&B.source_parent===actual.parents[0].sha);
 ck("actual_binding_parent",bindingActual.parents.length===1&&bindingActual.parents[0].sha===actual.sha&&bindingActual.sha==="9335aa0ef96ff3ca7827be4a3fb85365ebb03f6e");
 ck("bound_identity_complete",contract.source_identity_binding_pending!==true);
 ck("fixed_bound_cohort",eq(B.current_scope,{modules:2,endpoints:5,stages:6,retained:123,prospective:125}));
 ck("controller_bound",eq(H(roles["prepare_next_history_gate.py"]),B.controller));
 ck("project_bound",eq(H(roles["PROJECT_CLOSURE.json"]),B.project_closure));
 ck("cache_adapter_bound",eq(H(roles["git_origin_cache.py"]),B.cache_adapter));
 ck("actual_cache_tree_literal",cachePaths.now.leaf.sha===cachePaths.prior.leaf.sha&&cachePaths.now.leaf.sha==="fbad48e071e32969ebf59323f44c1a129c825a81"&&B.actual_origin_cache_tree.git_blob===cachePaths.now.leaf.sha);
 ck("source_counts_bound",B.actual_role_count===68&&B.actual_input_count===65&&B.old_inputs_literal===64);
 ck("literal_native_bound",B.all28_controller_blocks_literal===true&&B.all7_native_methods_literal===true&&B.native_stage.bytes===5290);
 ck("no_author_activation_claim",B.activation_allowed===false&&B.controls_pending===true&&B.workflow_or_ref_actions===0&&B.original_or_parser_invocations===0);
 return {schema:"p196-root95-current-project-binding-checks-v1",checks:C,checks_passed:C.length,checks_failed:0};
}
function checkProjectReport(report,contract){
 const C=[],ck=(name,pass)=>{C.push({name,pass:pass===true});if(!pass)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("schema",report.schema===contract.required_report_schema);ck("status",report.status===contract.required_status);
 ck("reviewed_actual_core",report.reviewed_commit===contract.reviewed_commit&&report.reviewed_commit==="100db472c581e41edc1a23532cfb64fbcde7970c");
 for(const k of ["new_module_count","new_endpoint_count","old_module_count","new_native_stages","legacy_module_count","legacy_graft_count","target_descriptor_sha256"])ck("fixed_"+k,report[k]===contract[k]);
 for(const[k,v]of Object.entries(contract.required_literals))ck("literal_"+k,eq(report[k],v));
 for(const k of contract.required_positive_fields)ck("positive_"+k,Number.isInteger(report[k])&&report[k]>0);
 for(const k of contract.required_nonempty_fields)ck("nonempty_"+k,typeof report[k]==="string"&&report[k].trim().length>0);
 ck("independent_of_author",!report.reviewer.includes("/root/native117_retry")&&!report.reviewer.startsWith("Native117"));
 for(const[k,v]of Object.entries(contract.roles))ck("role_"+k,eq(report[k],v));
 ck("native_pending",report.native_acceptance===false);
 return {schema:"p196-root95-current-project-report-contract-checks-v1",checks:C,checks_passed:C.length,checks_failed:0};
}
const read=n=>fs.readFileSync(new URL(n,import.meta.url),"utf8");
if(!process.argv[2])throw Error("Provide complete INPUTS.json references named ref001.txt etc.");
const manifest=JSON.parse(read("INPUTS.json")),B={};
for(const r of manifest.refs){const s=fs.readFileSync(path.join(process.argv[2],r.id+".txt"),"utf8"),p=H(s);if(p.bytes!==r.bytes||p.sha256!==r.sha256||p.git_blob!==r.git_blob)throw Error("Input pin "+r.id);B[r.id]=s;}
const T=k=>B[manifest.aliases[k]],J=k=>JSON.parse(T(k)),actual=JSON.parse(read("ACTUAL_GIT_BINDINGS.json"));
const I={prefix:manifest.prefix,delta:J("delta"),actual:actual.core,diff:actual.diff,before:Object.fromEntries(manifest.paired_files.map(n=>[n,T("before:"+n)])),current:Object.fromEntries(manifest.paired_files.map(n=>[n,T("current:"+n)])),contract:J("boundContract"),roles:Object.fromEntries(manifest.role_files.map(n=>[n,T("role:"+n)])),leaves:actual.role_leaves,closed:J("closedRecovery")};
const source=checkProjectRetry(I,H),bound=checkProjectBinding(J("sourceBinding"),I.contract,J("current:CONTROL_REVIEW_CONTRACT.json"),actual.core,actual.binding,actual.cache_paths,I.roles,H);
const report=JSON.parse(read("ROOT_CONTROL_REVIEW.json")),contract=checkProjectReport(report,I.contract);
if(report.checks_passed!==source.checks_passed+bound.checks_passed)throw Error("Current count mismatch");
process.stdout.write(JSON.stringify({checks_passed:report.checks_passed,checks_failed:0,components:{source:source.checks_passed,binding:bound.checks_passed},contract_checks:contract.checks_passed,whole_reference_count:manifest.refs.length,native_acceptance:false,original196_status:"UNDECIDED"},null,2)+"\n");
