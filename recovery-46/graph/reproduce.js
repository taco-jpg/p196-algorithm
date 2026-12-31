return async function checkWidthFiveGraph(H,sourceRaw,externalRawByRole,mode){
"use strict";
const S=JSON.parse(sourceRaw),checks=[],modelRows=[];
const stable=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>stable(a)===stable(b);
const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
const R={};for(const[role,row]of Object.entries(S.records)){check("complete:"+role,typeof row.complete_utf8==="string"&&eq(H.pin(row.complete_utf8),row.identity));R[role]=row.complete_utf8;}
check("source-record-count",Object.keys(R).length===S.record_count&&eq(Object.keys(R).sort(),S.required_roles));
const extRole="prior-graph-SOURCE",oldRaw=typeof externalRawByRole==="function"?await externalRawByRole(extRole,S.external_records[extRole]):externalRawByRole[extRole];
check("complete-prior-SOURCE",typeof oldRaw==="string"&&eq(H.pin(oldRaw),S.external_records[extRole]));
const O=JSON.parse(oldRaw);check("one-external-role",eq(Object.keys(S.external_records),[extRole]));
const T=new Function(R["raw-tree-helper"])(),physical=JSON.parse(R["physical-SOURCE"]),actual=JSON.parse(R["physical-ACTUAL"]);
for(const[name,oldRole]of [["probe","probe-after"],["cases","cases-after"],["selection","selection-after"],["input","input-after"],["manifest","manifest-after"],["workflow","workflow-after"]])check("literal-current-before:"+name,R[name+"-before"]===O.records[oldRole].complete_utf8);
for(const role of ["common","products","shared-schedule","lexical","raw-tree-helper"])check("literal-library:"+role,R[role]===O.records[role].complete_utf8);
const corr=JSON.parse(R.correspondence);check("six-pairs-eighteen-spans",corr.pair_count===6&&corr.span_count===18&&corr.pairs.length===6&&corr.pairs.reduce((n,p)=>n+p.edits.length,0)===18);
for(const pair of corr.pairs){
 let value=R[pair.before_role];check("pair-before:"+pair.name,eq(H.pin(value),pair.before));
 for(let i=0;i<pair.edits.length;i++){const e=pair.edits[i];check("forward-preimage:"+pair.name+":"+i,Number.isInteger(e.offset)&&e.offset>=0&&value.slice(e.offset,e.offset+e.before.length)===e.before);value=value.slice(0,e.offset)+e.after+value.slice(e.offset+e.before.length);}
 check("pair-after:"+pair.name,value===R[pair.after_role]&&eq(H.pin(value),pair.after));
 for(let i=pair.edits.length-1;i>=0;i--){const e=pair.edits[i];check("inverse-preimage:"+pair.name+":"+i,value.slice(e.offset,e.offset+e.after.length)===e.after);value=value.slice(0,e.offset)+e.before+value.slice(e.offset+e.after.length);}
 check("pair-whole-inverse:"+pair.name,value===R[pair.before_role]);
}
const P=JSON.parse(R["input-after"]),P0=JSON.parse(R["input-before"]),sel=JSON.parse(R["selection-after"]),sel0=JSON.parse(R["selection-before"]),M=JSON.parse(R["manifest-after"]),M0=JSON.parse(R["manifest-before"]),F=JSON.parse(R["file-map"]);
const current={commit:actual.after.commit,tree:actual.after.tree,lean_tree:actual.after.active_Lean};
check("exact-target",eq(current,{commit:"92f7d90c16841c98aaf2361f38480f0f4df3d129",tree:"72c09ddbd9f9d1e51ce38bcd6747852f90f1379d",lean_tree:"029e3ef7c974ed364520afa92b00bc7d40877398"})&&eq(P.snapshot,current)&&eq(F.source_snapshot,current)&&eq(S.target,current));
check("exact-input-schema",P.schema==="p196.public-graph-probe.WidthFive-input.v1");
check("exact-selection-schema",eq(Object.keys(sel).sort(),["schema","prior_consolidation","intermediate_snapshot","current_snapshot","patch"].sort())&&sel.schema==="p196.public-native.WidthFive-source-use.selection.v1");
check("literal-prior-consolidation",eq(sel.prior_consolidation,sel0));check("exact-intermediate",eq(sel.intermediate_snapshot,P0.snapshot));check("exact-selection-current",eq(sel.current_snapshot,current));
const proof=new Function(R["physical-review-checker"])()(H,R["physical-review-INPUT"]),proofRaw=JSON.stringify(proof,null,2)+"\n";
check("exact-independent-physical-replay",proofRaw===R["physical-review-result"]&&proof.condition_count===147&&proof.status==="PASS_SOURCE_AND_ACTUAL_ONLY");
check("exact-reviewed-current-source",eq(proof.SOURCE,H.pin(R["physical-SOURCE"]))&&eq(proof.ACTUAL,H.pin(R["physical-ACTUAL"])));
const patch=sel.patch;
check("exact-selected-patch",eq(patch,{operation:"M",path:physical.operation.path,before:{mode:physical.operation.mode,...physical.operation.before},after:{mode:physical.operation.mode,...physical.operation.after},byte_offset:proof.exact_insert.byte_offset,anchor_utf8:physical.edit.anchor,insertion_utf8:physical.edit.insertion}));
check("exact-current-physical-bindings",eq(P.exact_physical_SOURCE,H.pin(R["physical-SOURCE"]))&&eq(P.exact_physical_ACTUAL,H.pin(R["physical-ACTUAL"]))&&eq(P.Root_transition,H.pin(R["physical-extension"]))&&eq(P.strict_source_independent_review,H.pin(R["physical-review-result"]))&&P.exact_source_parent===actual.before.commit);
check("whole-new-selection-pin",eq(P.repair_selection,H.pin(R["selection-after"])));
check("exact-prior-SOURCE-provenance",eq(P.prior_graph_SOURCE,H.pin(oldRaw)));
const allowed=new Set(["schema","snapshot","exact_source_parent","repair_selection","exact_physical_SOURCE","exact_physical_ACTUAL","Root_transition","strict_source_independent_review","prior_graph_SOURCE","baseline_history","qualifications"]);
for(const key of Object.keys(P0))if(!allowed.has(key))check("literal-input-field:"+key,eq(P[key],P0[key]));
for(const key of Object.keys(P))check("no-unknown-input-field:"+key,key in P0||["strict_source_independent_review","prior_graph_SOURCE"].includes(key));
for(const key of Object.keys(P0.baseline_history))if(key!=="qualification")check("literal-history-selector:"+key,eq(P.baseline_history[key],P0.baseline_history[key]));
check("unchanged-resources",eq(P.resource_limits,P0.resource_limits));check("unchanged-native-requirements",eq(P.preserved_future_requirements,P0.preserved_future_requirements)&&P.preserved_future_requirements.fresh_same_object_replays===7492&&P.preserved_future_requirements.five_audits_required===true);
check("no-guessed-current-result",["expected_current_graph","expected_current_four_plan","expected_current_shared_plan","expected_current_shared_counts"].every(k=>P[k]===null));

check("check-mode-only",mode===undefined||mode==="check");
const oldProbe=R["probe-before"],newProbe=R["probe-after"],oldCases=R["cases-before"],newCases=R["cases-after"];
const names=raw=>Array.from(raw.matchAll(/^    def (test\d+_\w+)\(/gm),x=>x[1]),oldNames=names(oldCases),newNames=names(newCases);
const expectedNew=["test33_complete_WidthFive_and_prior_consolidation_inverse","test34_WidthFive_strict_tuple_offset_and_domain_refusals","test35_WidthFive_exact_source_splice_not_arbitrary_repair","test36_WidthFive_literal_import_and_byte_weight_guards","test37_WidthFive_whole_tree_inverse_and_prior_guards","test38_WidthFive_fresh_plans_use_current_complete_weights"];
check("complete38-method-domain",oldNames.length===32&&newNames.length===38&&new Set(newNames).size===38&&eq(newNames,[...oldNames,...expectedNew]));
const oldClass=oldCases.slice(oldCases.indexOf("class GraphProbeTests(unittest.TestCase):"),oldCases.indexOf("\ndef main():"));
check("all32-whole-method-bodies-literal",newCases.includes(oldClass));
const starts=Array.from(oldProbe.matchAll(/^(?:    )?def ([A-Za-z_]\w*)\(/gm));let literalFunctions=0;
for(let i=0;i<starts.length;i++){const name=starts[i][1],body=oldProbe.slice(starts[i].index,i+1<starts.length?starts[i+1].index:oldProbe.length);if(!["__init__","fixtures","analyze"].includes(name)){check("literal-prior-function:"+name,newProbe.includes(body));literalFunctions++;}}
check("one-new-probe-function",Array.from(newProbe.matchAll(/^(?:    )?def ([A-Za-z_]\w*)\(/gm)).length===starts.length+1);
check("owned38-before-analysis",newProbe.includes("OWNED_CASE_COUNT=38")&&newProbe.includes('"All38 current owned cases before current-source analysis"')&&newProbe.includes("runtime=Runtime(args);runtime.fixtures();runtime.preflight();runtime.analyze()"));
check("exact-new-call",newProbe.includes('before_graph,before_weights,changed,inverse=strict_source_baseline(\n            self.selection,self.before,graph,weights,self.config["baseline_snapshot"],self.config["snapshot"],\n            (self.repo/WIDTH_FIVE_PATH).read_bytes())'));
check("new-adapter-calls-literal-prior-checker",newProbe.includes('before_graph,before_weights,changed,prior_inverse=consolidation_baseline(\n        selection["prior_consolidation"],previous,graph,previous_weights,baseline,intermediate)'));
for(const message of ["Exact typed WidthFive continuation","Exact typed WidthFive snapshot","Exact selected current WidthFive snapshot","Exact single WidthFive source modification","Exact ordinary WidthFive source tuple","Whole current WidthFive source bytes","Only the exact anonymous proved-witness insertion","Exact finite WidthFive byte splice","Exact public statement and selected local proof line","Complete original WidthFive body inverse","Literal WidthFive import edge","Exact current WidthFive byte weight","Complete current WidthFive Lean tree","Whole one-source inverse to prior consolidation tree","Exact two changed module identities"])check("required-new-guard:"+message,newProbe.includes('"'+message+'"'));
for(const name of expectedNew)check("new-owned-case:"+name,newCases.includes("    def "+name+"("));
check("whole-current-case-report",newCases.includes('if len(names)!=38:raise ValueError("Exact38 graph fixture methods")')&&newCases.includes('"ran":result.testsRun,"expected":38,"methods":names,')&&newCases.includes("result.testsRun==38 and not result.skipped"));
check("exact-manifest-domain",eq(Object.keys(M.files).sort(),Object.keys(M0.files).sort())&&M.owned_python_cases===38&&M.native_executed===false&&M.Root_activation===null);
const controlRoles={"public_common.py":"common","public_products.py":"products","lean_source.py":"lexical","repair_selection.json":"selection-after","probe_input.json":"input-after","public_graph_probe.py":"probe-after","test_public_graph_probe.py":"cases-after","public_schedule.py":"shared-schedule"};
for(const[name,role]of Object.entries(controlRoles))check("current-manifest-pin:"+name,eq(M.files[name],H.pin(R[role])));
const changedNames=new Set(["repair_selection.json","probe_input.json","public_graph_probe.py","test_public_graph_probe.py"]);
for(const name of Object.keys(M0.files))if(!changedNames.has(name))check("literal-control-pin:"+name,eq(M.files[name],M0.files[name]));
check("sixM-map-domain",F.files.length===10&&F.files.filter(x=>x.operation==="M").length===6&&F.files.filter(x=>x.operation==="UNCHANGED").length===4&&eq(F.delta,{A:0,M:6,D:0}));
check("exact-case-map",eq(F.owned_cases,{prior_literal:32,new:6,total:38,actual:null})&&F.native_execution===false&&F.Root_activation===null);
const expectedFiles={...Object.fromEntries(Object.entries(M.files).map(([k,v])=>[".github/public-native-graph-probe/"+k,v])),".github/public-native-graph-probe/control_manifest.json":H.pin(R["manifest-after"]),".github/workflows/public-native-graph-probe.yml":H.pin(R["workflow-after"])};
check("exact-complete-file-paths",eq(F.files.map(x=>x.path).sort(),Object.keys(expectedFiles).sort()));
for(const row of F.files){check("current-file-after:"+row.path,row.mode==="100644"&&eq(row.after,expectedFiles[row.path]));check("file-operation-class:"+row.path,row.operation===(row.before.git_blob===row.after.git_blob?"UNCHANGED":"M"));}
const ci={};for(const role of ["CI-parent","CI-root","CI-github","CI-graph","CI-workflows"]){ci[role]=JSON.parse(R[role]);if(role!=="CI-parent"){check("complete-CI-provider:"+role,ci[role].truncated===false);check("native-CI-provider:"+role,T(H,ci[role].tree).sha===ci[role].sha);}}
check("exact-CI-parent",ci["CI-parent"].sha===F.expected_CI_parent&&ci["CI-parent"].tree.sha===F.expected_CI_parent_tree&&ci["CI-root"].sha===F.expected_CI_parent_tree);
const child=(p,name)=>p.tree.find(x=>x.path===name);
check("CI-github-ancestry",child(ci["CI-root"],".github").sha===ci["CI-github"].sha);
check("CI-graph-ancestry",child(ci["CI-github"],"public-native-graph-probe").sha===ci["CI-graph"].sha);
check("CI-workflows-ancestry",child(ci["CI-github"],"workflows").sha===ci["CI-workflows"].sha);
check("exact-nine-existing-graph-leaves",ci["CI-graph"].tree.length===9);
for(const row of F.files){
 const workflow=row.path.startsWith(".github/workflows/"),name=row.path.split("/").pop(),e=child(ci[workflow?"CI-workflows":"CI-graph"],name);
 check("fresh-whole-before-tuple:"+row.path,!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===row.before.git_blob&&e.size===row.before.bytes);
 const beforePin=workflow?H.pin(R["workflow-before"]):name==="control_manifest.json"?H.pin(R["manifest-before"]):M0.files[name];
 check("complete-before-body:"+row.path,eq(beforePin,row.before));
}
check("workflow-read-only-bound",R["workflow-after"].includes("permissions:\n  contents: read\n")&&R["workflow-after"].includes("timeout-minutes: 30")&&R["workflow-after"].includes("persist-credentials: false")&&!R["workflow-after"].includes("contents: write"));
check("whole-current-workflow-manifest",R["workflow-after"].includes("expected="+JSON.stringify(H.pin(R["manifest-after"])))&&R["workflow-after"].includes("--manifest-sha256 "+H.pin(R["manifest-after"]).sha256));
check("current-workflow-source",R["workflow-after"].includes("ref: "+current.commit)&&!R["workflow-after"].includes("ref: "+P0.snapshot.commit));

function spliceModel(row,body){
 const need=(v,n)=>{if(!v)throw Error(n);};
 need(row&&typeof row==="object"&&!Array.isArray(row)&&eq(Object.keys(row).sort(),["operation","path","before","after","byte_offset","anchor_utf8","insertion_utf8"].sort()),"domain");
 need(row.operation==="M"&&row.path===physical.operation.path,"path");
 for(const side of ["before","after"]){const x=row[side];need(x&&eq(Object.keys(x).sort(),["mode","bytes","sha256","git_blob"].sort())&&x.mode==="100644"&&Number.isInteger(x.bytes)&&x.bytes>=0&&x.bytes<=67108864&&typeof x.sha256==="string"&&/^[0-9a-f]{64}$/.test(x.sha256)&&typeof x.git_blob==="string"&&/^[0-9a-f]{40}$/.test(x.git_blob),"typed");}
 const bare=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 need(typeof body==="string"&&eq(H.pin(body),bare(row.after)),"current");
 need(row.anchor_utf8===physical.edit.anchor&&row.insertion_utf8===physical.edit.insertion,"literal");
 const anchor=row.anchor_utf8,insert=row.insertion_utf8,i=body.indexOf(anchor),at=i+anchor.length;
 need(i>=0&&body.indexOf(anchor,i+1)<0&&Number.isInteger(row.byte_offset)&&row.byte_offset===H.utf8(body.slice(0,at)).length&&body.slice(at,at+insert.length)===insert&&H.utf8(insert).length===40&&row.after.bytes===row.before.bytes+40,"splice");
 const before=body.slice(0,at)+body.slice(at+insert.length);
 need(eq(H.pin(before),bare(row.before))&&before.slice(0,at)+insert+before.slice(at)===body,"inverse");
 return H.pin(before);
}
const model=(name,row,body,accept)=>{let accepted=false,reason=null;try{spliceModel(row,body);accepted=true;}catch(e){reason=String(e);}check("qualified-model:"+name,accepted===accept);modelRows.push({name,expected_accept:accept,actual_accept:accepted,reason,scope:"Pure JavaScript byte/type model only; no Python or native execution."});};
model("exact-current40-byte-inverse",patch,physical.after_utf8,true);
for(const name of ["bool-size","fractional-size","uppercase-blob","wrong-mode","extra-key","wrong-path","bool-offset","fractional-offset","offset-drift","different-insertion","different-anchor","corrupt-original","corrupt-current","different-body"]){
 const row=JSON.parse(JSON.stringify(patch));let body=physical.after_utf8;
 if(name==="bool-size")row.before.bytes=true;else if(name==="fractional-size")row.after.bytes+=0.5;
 else if(name==="uppercase-blob")row.before.git_blob=row.before.git_blob.toUpperCase();
 else if(name==="wrong-mode")row.after.mode="100755";else if(name==="extra-key")row.extra=0;
 else if(name==="wrong-path")row.path="lean/P196/Unselected.lean";
 else if(name==="bool-offset")row.byte_offset=true;else if(name==="fractional-offset")row.byte_offset+=0.5;
 else if(name==="offset-drift")row.byte_offset+=1;else if(name==="different-insertion")row.insertion_utf8="  trivial\n";
 else if(name==="different-anchor")row.anchor_utf8+=" ";else if(name==="corrupt-original")row.before.git_blob="0".repeat(40);
 else if(name==="corrupt-current")row.after.sha256="0".repeat(64);else body+="\n";
 model(name,row,body,false);
}
check("current-requirements-remain-open",S.Python_executed===false&&S.native_executed===false&&S.Root_activation===null&&S.actual_CI_candidate===null&&S.current_graph===null&&S.current_native_acceptance===null);
return {schema:"p196.public-graph-probe.WidthFive.SOURCE-check.v1",status:"PASS_SOURCE_ONLY",SOURCE:H.pin(sourceRaw),record_count:Object.keys(R).length,external_records:1,condition_count:checks.length,checks,qualified_JS_models:modelRows,physical_review:{result:H.pin(R["physical-review-result"]),conditions:147,scope:"Independent source and actual6-directory delta only; current compilation and replay remain null."},whole_pairs:corr.pair_count,inverse_spans:corr.span_count,literal_prior_functions:literalFunctions,literal_prior_cases:oldNames,required_current_cases:newNames,required_case_count:38,exact_source_snapshot:current,expected_CI_parent:F.expected_CI_parent,file_map:H.pin(R["file-map"]),new_graph:null,new_four_plan:null,new_shared_plan:null,current_Python_cases:null,current_native_acceptance:null,original_endpoint_requests:0,ref_mutations:0};
};