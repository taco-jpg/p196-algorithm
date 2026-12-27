function verifyPrefixNative(){
const H=eval(load("n2_HSource")),G=eval(load("n2_GSource")),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const C=[],check=(id,pass,evidence={})=>C.push({id,status:pass?"PASS":"FAIL",evidence});
const P=load("pcn_Plan"),B=load("pcn_baseline_plan").value,F=load("pcn_frozen_plan").value,A=load("pcn_admission").value,I=load("pcn_Inverse"),API=load("pcn_API"),S=load("pcn_source").text,SA=load("pcn_source_api").value;
const pin=(p,t)=>eq({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes},G.textPin(t));
function replay(text,groups,reverse){for(const g of(reverse?[...groups].reverse():groups)){check("inverse-stage:"+reverse+":"+g.label,pin(reverse?g.after:g.before,text));for(const r of [...g.regions].reverse()){const start=reverse?r.after_start_utf16:r.before_start_utf16,end=reverse?r.after_end_utf16:r.before_end_utf16,old=reverse?r.after:r.before,next=reverse?r.before:r.after;check("inverse-region:"+reverse+":"+g.label+":"+start,text.slice(start,end)===old,{start,end});text=text.slice(0,start)+next+text.slice(end);}check("inverse-result:"+reverse+":"+g.label,pin(reverse?g.before:g.after,text));}return text;}
for(const[k,b,a]of[["wrapper",load("pcn_baseline_wrapper").text,load("pcn_WrapperText")],["workflow",load("pcn_baseline_workflow").text,load("pcn_WorkflowText")]]){check(k+":forward",replay(b,I[k].groups,false)===a);check(k+":reverse",replay(a,I[k].groups,true)===b);}
let pj=JSON.parse(JSON.stringify(B));for(const g of I.plan.groups){check("plan-before:"+g.path[0],eq(pj[g.path[0]],g.before));pj[g.path[0]]=g.after;}check("plan-forward",eq(pj,P));for(const g of [...I.plan.groups].reverse()){check("plan-after:"+g.path[0],eq(pj[g.path[0]],g.after));pj[g.path[0]]=g.before;}check("plan-reverse",eq(pj,B));for(const k of I.plan.unchanged_root_keys)check("plan-unchanged:"+k,eq(P[k],B[k]));


for(const x of API.functions){const before=load("n2_Blobs")[API.function_files.find(f=>f.role===x.role).before.git_blob].text,after=x.role==="wrapper"?load("pcn_WrapperText"):before;check("function-before:"+x.role+":"+x.name,before.slice(x.before.start_utf16,x.before.end_utf16)===x.before.text&&pin(x.before.pin,x.before.text));check("function-after:"+x.role+":"+x.name,after.slice(x.after.start_utf16,x.after.end_utf16)===x.after.text&&pin(x.after.pin,x.after.text));check("function-equality:"+x.role+":"+x.name,(x.before.text===x.after.text)===x.unchanged);}
check("function-count",API.functions.length===65&&API.functions.filter(x=>x.unchanged).length===64);for(const[role,b]of Object.entries(API.unchanged_helpers))check("helper-pin:"+role,pin(b,load("n2_Blobs")[b.git_blob].text));
check("fixed-one-guard",load("pcn_WrapperText").includes('assert type(p["proof"]["target_count"]) is int and p["proof"]["target_count"] == 1'));
check("fixed-order",eq(P.proof.target_order,F.target_order)&&P.proof.target_count===1&&P.proof.endpoint_count===1&&eq(P.proof.endpoint_counts,[1]));
check("source-plan-pin",pin(A.actual_source.plan,load("pcn_frozen_plan").text)&&P.proof.plan_sha256===A.actual_source.plan.sha256&&P.proof.plan_bytes===A.actual_source.plan.bytes);
check("local-source-bindings",P.proof.source_commit===A.actual_source.commit&&P.proof.source_tree===A.actual_source.tree&&A.actual_source.remote_get_forbidden===true);
check("opaque-source-binding",P.proof.source_bundle.sha256===A.actual_source.bundle.sha256&&P.proof.source_bundle.bytes===A.actual_source.bundle.bytes);
check("admission-readback",pin(load("pcn_admission").pin,load("pcn_admission").text)&&A.status==="ADMITTED_ACTUAL_FROZEN_SOURCE_ONLY_UNCOMPILED");check("source-hash",pin(A.scope.source,S)&&pin(SA.source,S));
for(const d of SA.current_declarations){check("declaration-full:"+d.name,S.slice(d.start_utf16,d.end_utf16)===d.definition&&pin(d.definition_pin,d.definition));check("declaration-header:"+d.name,S.slice(d.start_utf16,d.type_end_utf16)===d.header&&pin(d.header_pin,d.header));}
check("source49",SA.current_declarations.length===49);
check("source-imports",eq([...S.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),SA.imports)&&eq(SA.imports,F.modules[F.target_order[0]].imports));
check("source-options",eq([...S.matchAll(/^set_option .*$/gm)].map(x=>x[0]),SA.options)&&eq(SA.options,F.modules[F.target_order[0]].options));
const printRows=[...S.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)];const opens=[...S.matchAll(/^namespace ([A-Za-z0-9_.]+)$/gm)],ends=[...S.matchAll(/^end ([A-Za-z0-9_.]+)$/gm)];check("source-exact-print-namespace",opens.length===1&&ends.length===1&&opens[0][1]===SA.namespace&&ends[0][1]===SA.namespace&&printRows.every(x=>opens[0].index<x.index&&x.index<ends[0].index));const prints=printRows.map(x=>x[1].includes(".")?x[1]:SA.namespace+"."+x[1]);check("source-one-endpoint",eq(prints,F.modules[F.target_order[0]].endpoints)&&prints.length===1&&SA.public_endpoints.length===1);
check("source-raw-token-scan",!(/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(S)));


const RR=load("pcn_required").value.records,IM=load("pcn_input_map").value,OM=load("pcn_original622_map").value;
check("accepted-map-size",Object.keys(IM).length===623&&Object.keys(OM).length===622);
for(const[name,record]of Object.entries(OM))check("original622:"+name,eq(record,IM[name]));
for(const[name,record]of Object.entries(RR))check("required101:"+name,eq(record,IM[name]));
check("required-count",Object.keys(RR).length===101&&P.scope.accepted_dependency_count===101&&P.scope.logical_closure_including_targets===102);
const used=new Set();function walk(name){if(used.has(name))return;const r=RR[name];if(!r)throw Error("Missing required import "+name);used.add(name);for(const x of r.imports)if(x.startsWith("P196."))walk(x);}
for(const name of SA.imports)walk(name);check("exact-required-closure",eq([...used].sort(),Object.keys(RR).sort()),{count:used.size});
check("accepted-input-exact",eq(P.accepted_input,B.accepted_input)&&eq(P.accepted_input,F.native_input)&&eq(P.accepted_input,A.actual_input.native_input));
check("one-source-no-pending",F.target_order.length===1&&Object.keys(F.modules).length===1&&eq(P.scope.same_cohort_edges,[])&&eq(P.scope.required_pending_predecessors,{[F.target_order[0]]:[]}));
const BF=load("pcn_baseline_source_plan").value;
for(let i=0;i<465;i++)check("original-evidence:"+i,eq(F.evidence[i],BF.evidence[i]));
for(let i=0;i<21;i++)check("original-support:"+i,eq(F.support_files[i],BF.support_files[i]));
const FF=load("pcn_FrozenFiles");check("frozen-count",FF.entries.length===519&&F.evidence.length===490&&F.support_files.length===28);
for(const e of FF.entries){const src=e.staging_descriptor||e.baseline_descriptor;check("frozen-binding:"+e.path,!!src&&src.bytes===e.bytes&&src.sha256===e.sha256&&src.path===e.path);if(e.original_saved_file)check("saved-changed-file:"+e.path,e.original_saved_file.bytes===e.bytes&&e.original_saved_file.sha256===e.sha256);}
check("resources-unchanged",eq(P.limits,B.limits)&&eq(F.limits,B.limits.original_proof_stage_limits));
check("gate-controls-unchanged",F.runner_sha256===P.proof.controller_sha256&&F.intake_sha256===P.proof.intake_sha256&&F.utility_sha256===P.proof.utility_sha256);
for(const k of ["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])check("source-input-control:"+k,eq(F[k],load("pcn_input_plan").value[k]));


const U=load("n2_Blobs")[API.unchanged_helpers.utility.git_blob].text;check("imported-axiom-only",U.includes("audit.write_text('import ' + name + '\\n' + ''.join('#print axioms ' + e + '\\n' for e in binding['endpoints']))")&&!U.includes("#check"));
const wf=load("pcn_WorkflowText");check("workflow-plan-hash",wf.includes(load("pcn_PlanPin").sha256));check("workflow-wrapper-hash",wf.includes(load("pcn_WrapperPin").sha256)&&wf.includes(String(load("pcn_WrapperPin").bytes)));
check("workflow-scope",wf.includes(load("pcn_Identity").branch)&&wf.includes(load("pcn_Identity").ci));
for(const x of load("pcn_Checkout").paths)check("checkout-leaf:"+x.path,x.entry.type==="blob"&&x.entry.mode==="100644"&&(x.origin==="NEW_EXACT_CONTROL_LEAF"?x.entry.sha===x.pin.git_blob:true));
check("checkout87",load("pcn_Checkout").count===87&&load("pcn_Checkout").inherited===78&&load("pcn_Checkout").new_controls===9);
const oldparts=new Map(load("lnp_BaselineChecks").complete_original_control_and_part_metadata.map(x=>[x.path,x.entry]));for(const x of load("pcn_Checkout").paths.filter(x=>x.opaque&&x.origin==="UNCHANGED_EXACT_ROOT146_LEAF"))check("opaque-inherited-executed:"+x.path,oldparts.has(x.path)&&oldparts.get(x.path).sha===x.entry.sha);
check("original-subtree389",load("pcn_OriginalMetadata").complete_files.length===389&&load("pcn_OriginalMetadata").checks.every(x=>x.result==="PASS"));
check("no-source-or-accepted-reproof",API.actions.proof===0&&API.actions.runtime===0&&P.scope.all623_accepted_sources_recompiled===false&&P.scope.all623_accepted_sources_replayed===false);
check("native-result-null",P.scope.actual_native_result===null&&P.scope.native_context===null);
return {schema:"e8-prefixclock-native01-author-static-checks-v1",status:C.every(x=>x.status==="PASS")?"PASS":"FAIL",selected:API.selected,checks:C,count:C.length,failed:C.filter(x=>x.status!=="PASS"),proof_invocations:0,opaque_body_reads:0,originals:0,refs:0};
}