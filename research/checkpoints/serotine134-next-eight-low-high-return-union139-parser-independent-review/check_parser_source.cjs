"use strict";
function canonical(x){if(Array.isArray(x))return"["+x.map(canonical).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";return JSON.stringify(x);}
function checkParserSource(I,H){
const rows=[];function check(id,ok){rows.push({id,pass:ok===true});}const eq=(a,b)=>canonical(a)===canonical(b),J=JSON.parse;
const pin=(s,p)=>typeof s==="string"&&p&&eq(H(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
const hex=(s,n)=>typeof s==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(s);
const id=I.identity,C=I.core,B=I.bound,R=I.refs,P=J(C["PROGRAM_DELTA.json"]),A=J(B.api),K=J(B.contract),BS=J(B.source);
const ST=J(C["STATIC_INPUTS.json"]),IV=J(C["FULL_TYPE_INVENTORY.json"]),SA=J(C["SOURCE_AUTHORITY.json"]),S=J(R["runtime/scope.json"]),UN=J(R["runtime/PROVIDER_UNION139.json"]),RI=J(R["runtime/FULL_TYPE_INVENTORY.json"]);
const oldST=J(R["baseline/STATIC_INPUTS.json"]),oldReview=J(R["baseline/genuine"]);
const meta=Object.fromEntries(Object.entries(I.metadata).filter(([k,v])=>typeof v==="string").map(([k,v])=>[k,J(v)]));
const counts={modules:8,endpoints:19,native_stages:24,retained_providers:139,prospective_modules:147};
check("identity/core",id.core==="c973059c703489fc288e659173c49053b051e98e"&&meta.core.sha===id.core&&meta.core.tree.sha===id.tree);
check("identity/core-parent",eq(meta.core.parents.map(x=>x.sha),[id.runtime_author_final]));
for(const [name,sha,parent]of [["binding",id.binding,id.core],["author",id.author,id.binding],["final",id.final,id.author]])check("identity/"+name,meta[name].sha===sha&&eq(meta[name].parents.map(x=>x.sha),[parent]));
check("identity/final-tree",meta.final.tree.sha===id.final_tree);
for(const [name,sha]of [["source_tree",id.subtree],["final_tree",id.final_subtree]])check("identity/"+name,meta[name].sha===sha&&meta[name].truncated===false);
const roots={source:id.tree,binding:meta.binding.tree.sha,final:id.final_tree},ends={source:id.subtree,binding:meta.binding_tree.sha,final:id.final_subtree};
for(const[label,chain]of Object.entries(I.metadata.chains)){let tree=roots[label];check("paths/"+label+"/depth",chain.length===3);for(let j=0;j<chain.length;j++){const x=chain[j],t=J(I.metadata.path_trees[tree]),e=t.tree.find(v=>v.path===id.prefix.split("/")[j]);check("paths/"+label+"/"+j,t.sha===tree&&x.parent_tree===tree&&e?.sha===x.sha&&e.type==="tree"&&e.mode==="040000");tree=x.sha;}check("paths/"+label+"/subtree",tree===ends[label]);}
const leaves=meta.source_tree.tree.filter(e=>e.type==="blob");
check("files/count",leaves.length===15&&Object.keys(C).length===15&&Object.keys(BS.files).length===15);
for(const e of leaves){const v=C[e.path],h=H(v),f=meta.final_tree.tree.find(x=>x.path===e.path);check("files/source/"+e.path,e.mode==="100644"&&e.sha===h.git_blob&&e.size===h.bytes);check("files/bound/"+e.path,pin(v,BS.files[e.path]));check("files/final/"+e.path,e.path==="README.md" ? (f?.sha===H(I.final_documentation["README.md"]).git_blob&&f.size===H(I.final_documentation["README.md"]).bytes&&I.final_documentation["README.md"].startsWith(v)) : (f?.sha===e.sha&&f.size===e.size));}
for(const[key,path]of[["source","ACTUAL_PARSER_BINDING.json"],["api","binding/API_BINDINGS.json"],["contract","binding/PARSER_CONTRACT.json"]]){const h=H(B[key]),e=meta.binding_tree.tree.find(x=>x.path===path),f=meta.final_tree.tree.find(x=>x.path===path);check("files/actual-binding/"+path,e?.sha===h.git_blob&&e.size===h.bytes&&f?.sha===h.git_blob&&f.size===h.bytes);}
check("binding/identity",BS.parser_core===id.core&&BS.parser_tree===id.tree&&BS.parser_subtree===id.subtree&&BS.parser_prefix===id.prefix&&BS.source_parent===id.runtime_author_final);
check("binding/actual-metadata",eq(BS.actual_commit,meta.core)&&eq(BS.actual_recursive_tree,meta.source_tree)&&eq(BS.actual_path_chain.map(({url,...x})=>x),I.metadata.chains.source.map(({url,...x})=>x)));
check("binding/api",eq(BS.current_source_api,A));check("binding/contract",eq(BS.current_parser_contract,K));
check("binding/runtime",BS.runtime_core===id.runtime_core&&BS.runtime_binding===id.runtime_binding&&BS.runtime_author_final===id.runtime_author_final);
const apiBefore=J(C["API_BINDINGS.json"]),contractBefore=J(C["PARSER_CONTRACT.json"]);
apiBefore.status="CURRENT_NATIVE_AND_PARSER_SOURCE_BOUND_REVIEW_PENDING";apiBefore.source_core=id.core;
contractBefore.status="CURRENT_SOURCE_BOUND_INDEPENDENT_PARSER_REVIEW_PENDING";contractBefore.parser_core=id.core;contractBefore.source_identity_binding_pending=false;
check("binding/two-api-fields-only",eq(apiBefore,A));check("binding/three-contract-fields-only",eq(contractBefore,K));
const declared=J(C["INPUT_REFERENCES.json"]).references;check("references/count",declared.length===18&&Object.keys(R).length===18);
for(const x of declared)check("references/"+x.id,pin(R[x.id],x)&&hex(x.commit,40)&&typeof x.path==="string"&&x.whole_ordinary_text===true);
const old=R["baseline/native_transcript_parser.cjs"],src=C["native_transcript_parser.cjs"];
check("program/old-pin",pin(old,P.baseline));check("program/current-pin",pin(src,P.current));
check("program/frame-count",P.source_frames.length===10&&P.source_occurrences===20&&P.source_frames.reduce((n,x)=>n+x.count,0)===20);
let text=old;const inverse=[];
for(let f=0;f<P.source_frames.length;f++){const x=P.source_frames[f],actual=[];let at=0;while((at=text.indexOf(x.before,at))>=0){actual.push(at);at+=x.before.length;}check("program/frame-"+f+"/positions",eq(actual,x.positions)&&actual.length===x.count);const after=x.positions.map((p,j)=>p+j*(x.after.length-x.before.length));for(const pos of [...x.positions].reverse()){check("program/frame-"+f+"/before-"+pos,text.slice(pos,pos+x.before.length)===x.before);text=text.slice(0,pos)+x.after+text.slice(pos+x.before.length);}inverse.push({before:x.before,after:x.after,positions:after});}
check("program/whole-forward",text===src);
for(let j=inverse.length-1;j>=0;j--){const x=inverse[j];for(const p of [...x.positions].reverse()){check("program/frame-"+j+"/inverse-"+p,text.slice(p,p+x.after.length)===x.after);text=text.slice(0,p)+x.before+text.slice(p+x.after.length);}}
check("program/whole-inverse",text===old);check("program/generic-boundary",P.generic_bytes===25151&&H(src.slice(0,25151)).bytes===25151);
check("program/generic-literal",src.slice(0,25151)===old.slice(0,25151)&&pin(src.slice(0,25151),P.generic_pin));
check("program/generic-authority",P.generic_pin.git_blob==="30c6a501955854458c77529902222c84b7fa877c"&&P.generic_pin.sha256==="5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5");
check("baseline/genuine",oldReview.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&oldReview.source_commit===P.baseline.commit&&pin(old,oldReview.source)&&pin(R["baseline/STATIC_INPUTS.json"],oldReview.static_packet));
check("baseline/hash-literal",C["hash_runtime.cjs"]===R["baseline/hash_runtime.cjs"]);
check("baseline/attribution",eq(J(C["PROVENANCE_CORRECTION.json"]),J(R["baseline/PROVENANCE_CORRECTION.json"])));
check("static/old-pin",pin(R["baseline/STATIC_INPUTS.json"],P.static.before));check("static/current-pin",pin(C["STATIC_INPUTS.json"],P.static.after));
check("static/property-count",P.static.properties.length===11&&new Set(P.static.properties.map(x=>x.property)).size===11);
const forward=J(R["baseline/STATIC_INPUTS.json"]),back=J(C["STATIC_INPUTS.json"]);
for(const p of P.static.properties){check("static/property/"+p.property,eq(oldST[p.property],p.before)&&eq(ST[p.property],p.after));forward[p.property]=p.after;back[p.property]=p.before;}
check("static/whole-forward",eq(forward,ST));check("static/whole-inverse",eq(back,oldST));
const changed=new Set(P.static.properties.map(p=>p.property));for(const k of Object.keys(ST).filter(k=>!changed.has(k)))check("static/unchanged/"+k,eq(ST[k],oldST[k]));
check("static/exact-keys",eq(Object.keys(ST).sort(),Object.keys(oldST).sort())&&Object.keys(ST).length===18);
check("static/runtime",ST.source_core===id.runtime_core&&ST.source_prefix===id.runtime_prefix);
check("static/controller",pin(R["runtime/prepare_next_history_gate.py"],ST.controller_pin));check("static/scope",eq(ST.scope_template,S));
check("static/inventory",eq(ST.fullTypes,IV)&&eq(IV,RI));check("static/provider-pin",pin(R["runtime/PROVIDER_UNION139.json"],ST.provider_union_pin));
check("static/counts",eq(ST.fixed_counts,counts)&&eq(A.scope,counts)&&eq(K.scope,counts)&&eq(BS.scope,counts));
check("static/limits",eq(ST.parser_limits,{max_log_bytes:33554432,max_marker_bytes:1048576}));
check("static/freeze",eq(ST.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(ST.freeze_fields,K.freeze_fields));
check("static/stage",ST.native_stage_pin.bytes===5290&&ST.native_stage_pin.sha256==="70080dd2d6620a526914134aa1823674e0bb9be56857b2817c4f62e409ff6edc");
check("static/checker",ST.expectedCheckerSha256===oldST.expectedCheckerSha256);

const workflow=R["runtime/research-serotine95-next-history.yml.txt"],names=[...workflow.matchAll(/^\s*-\s*name:\s*(.+)\s*$/gm)].map(m=>m[1].trim().replace(/^(['"])(.*)\1$/,"$2"));
check("workflow/name",workflow.includes("name: "+ST.expected_workflow_name));check("workflow/path",ST.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml");check("workflow/job",workflow.includes("  "+ST.expected_job_name+":"));
for(const[role,name]of Object.entries(ST.expected_step_names))check("workflow/step/"+role,names.filter(x=>x===name).length===1);
const stepOrder=["preflight","prepare","native","collect"].map(k=>names.indexOf(ST.expected_step_names[k]));check("workflow/order",stepOrder.every((n,i)=>n>=0&&(i===0||n>stepOrder[i-1])));
check("interfaces/counts",IV.modules.length===8&&IV.new_module_count===8&&IV.new_endpoint_count===19&&S.targets.length===8);
check("interfaces/module-order",eq(IV.modules.map(m=>m.module),S.targets.map(m=>m.module)));check("interfaces/api-inventory",eq(A.full_type_inventory,IV));check("interfaces/authorities",eq(A.source_authorities,SA)&&eq(SA.targets,S.targets));
let endpoints=0;
for(const[i,m]of IV.modules.entries()){const t=S.targets[i];endpoints+=m.endpoints.length;
check("interfaces/"+i+"/endpoints",eq(m.endpoints,t.endpoints));
check("interfaces/"+i+"/origins",hex(t.source_origin_commit,40)&&hex(t.audit_origin_commit,40)&&typeof t.source_origin_path==="string"&&typeof t.audit_origin_path==="string"&&t.source_or_audit_edited===false);
check("interfaces/"+i+"/imported-count",Number.isInteger(t.explicit_imported_types)&&t.explicit_imported_types===m.endpoints.length);
check("interfaces/"+i+"/caller-maps",eq(m.argument_order,t.argument_order)&&eq(m.explicit_argument_counts,t.explicit_argument_counts));
for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("interfaces/"+i+"/"+field,eq(Object.keys(m[field]).sort(),[...m.endpoints].sort()));
for(const ep of m.endpoints){check("interfaces/"+ep+"/full",typeof m.full_public_types[ep]==="string"&&m.full_public_types[ep].length>0&&m.full_public_types[ep]===m.full_expanded_types[ep]);check("interfaces/"+ep+"/raw",typeof m.raw_public_types[ep]==="string"&&m.raw_public_types[ep]===m.raw_expanded_types[ep]&&m.raw_public_types[ep].trim()===m.full_public_types[ep]);check("interfaces/"+ep+"/callers",m.argument_order[ep].length===m.explicit_argument_counts[ep]&&m.explicit_argument_counts[ep]>0);check("interfaces/"+ep+"/print",t.source_axiom_resolved_endpoints.includes(ep));}}
check("interfaces/19-endpoints",endpoints===19);
check("providers/count",UN.provider_count===139&&UN.providers.length===139&&Object.keys(ST.expectedOldObjects).length===139);
check("providers/order",eq(UN.order,UN.providers.map(p=>p.module))&&eq(Object.keys(ST.expectedOldObjects).sort(),UN.providers.map(p=>p.module).sort()));
for(const p of UN.providers)check("providers/object/"+p.module,eq(ST.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256}));
check("providers/old138-count",Object.keys(oldST.expectedOldObjects).length===138);
for(const[name,obj]of Object.entries(oldST.expectedOldObjects))check("providers/old-literal/"+name,eq(ST.expectedOldObjects[name],obj));
const task33="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction",p33=UN.providers.find(p=>p.module===task33),descriptor=J(R["task33/descriptor"]),plan=J(R["runtime/EXTRA_RECEIVED_TASK33_PLAN.json"]);
check("task33/sole-append",eq(Object.keys(ST.expectedOldObjects).filter(n=>!(n in oldST.expectedOldObjects)),[task33]));
check("task33/object",eq(ST.expectedOldObjects[task33],{bytes:descriptor.providers[task33].object.bytes,sha256:descriptor.providers[task33].object.sha256}));
check("task33/source",p33.source.bytes===descriptor.providers[task33].source.bytes&&p33.source.sha256===descriptor.providers[task33].source.sha256&&p33.source.git_blob===SA.task33_received_source.git_blob&&p33.source.received_git_blob===p33.source.git_blob);
check("task33/import-only",!S.targets.some(t=>t.module===task33)&&SA.task33_selected_import_only===true);
check("task33/subset-counts",descriptor.historical_context_provider_count===124&&Object.keys(descriptor.expected_old_objects).length===124&&plan.historical_context_subset.matched_pair_count===124&&plan.historical_context_subset.exact_pair_map_required===true);
for(const[name,obj]of Object.entries(descriptor.expected_old_objects))check("task33/original-subset/"+name,eq(ST.expectedOldObjects[name],obj));
check("task33/intake",pin(R["intake/CURRENT_BINDING.json"],K.current_selected_context_authority));
check("task33/descriptor",pin(R["task33/descriptor"],K.current_custody_descriptor));
check("providers/separate-next2",SA.separate_next2_modules.length===2&&SA.separate_next2_modules.every(x=>x.selected_or_imported===false&&x.proof_rebuild_allowed===false&&!ST.expectedOldObjects[x.module]&&!S.targets.some(t=>t.module===x.module)));
check("api/current",A.source_core===id.core&&A.native_core===id.runtime_core&&A.native_binding===id.runtime_binding);
check("api/signature",A.exported_function==="verifyNextEightLowHighReturnNativeTranscript"&&eq(A.arguments,["input","staticText","U"]));
check("api/pins",pin(src,A.parser_pin)&&pin(C["STATIC_INPUTS.json"],A.complete_static_pin)&&pin(src.slice(0,25151),A.generic_pin));
check("api/source-only",A.actual_future_identity===null&&A.source_only===true&&A.parser_function_evaluations===0);
check("contract/current",K.runtime_core===id.runtime_core&&K.runtime_binding===id.runtime_binding&&K.runtime_author_final===id.runtime_author_final&&K.parser_core===id.core);
check("contract/independence",K.excluded_current_reviewer==="Native117 /root/native117_retry"&&K.required_distinct_current_parser_review===true);
check("contract/terminal-pin",eq(K.input_fields.terminalPin.exact_keys,["bytes","sha256"])&&K.input_fields.terminalPin.git_blob_permitted===false);
check("contract/saved-origin",eq(K.input_fields.terminalOrigin.required_keys,["commit","path","bytes","sha256","git_blob","tree"]));
check("contract/future-null",K.actual_future_identity===null&&BS.actual_future_identity===null);
check("contract/delta-counts",K.program_frames===10&&K.program_occurrences===20&&K.static_property_replacements===11&&K.source_identity_binding_pending===false);
check("contract/closed-prior",K.prior_original_closed.status==="CLOSED_SPENT"&&K.prior_original_closed.run_id===52415921890&&K.prior_original_closed.original===1&&K.prior_original_closed.wrapper===1&&K.prior_original_closed.generic===1);
const template=J(C["ORIGINAL_INPUT_TEMPLATE.json"]);
check("contract/template",template.schema===K.input_schema&&["log","terminalPin","terminalOrigin","terminalCommit","originalMetadata","scope"].every(k=>template[k]===null)&&Object.values(template.identity).every(v=>v===null));
check("contract/zero-operations",["actual_parser_invocations","synthetic_parser_invocations","old_suite_invocations","original_requests","archive_requests","opaque_body_reads","native_invocations","ref_mutations"].every(k=>K.boundary[k]===0));
check("binding/zero-operations",["parser_invocations","synthetic_parser_invocations","old_review_replays","original_requests","archive_requests","opaque_body_reads","native_invocations","ref_mutations"].every(k=>BS[k]===0));

const tail=src.slice(25151),guards={
"pinned-static":'!H.eq(pin(staticText), NEXT_EIGHT_LOW_HIGH_RETURN_STATIC_PIN)',
"whole-log":'typeof input.log !== "string"',
"strict-terminal":'{bytes:terminal.bytes,sha256:terminal.sha256}',
"saved-origin":'suppliedOrigin.git_blob === terminal.git_blob',
"commit-tree":'suppliedCommit.tree.sha === suppliedOrigin?.tree',
"actual-identities":'H.positive(id.run_id) && H.positive(id.job_id) && H.positive(id.run_attempt)',
"five-field-freeze":'H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template))',
"frozen-core":'scope.source_commit === fixed.source_core && H.hex(scope.activation_base,40)',
"distinct-controls":'scope.root_control_review.path !== scope.independent_control_review.path',
"workflow":'M?.run?.path === fixed.expected_workflow_path',
"single-named-steps":'named(fixed.expected_step_names[role]).length === 1',
"ordered-steps":'prepare.number < native.number &&',
"restoration-before-events":'nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))',
"marker-size":'U.utf8encode(line).length <= fixed.parser_limits.max_marker_bytes',
"single-bundle":'bundleLines.length <= 1',
"bundle-fields":'H.eq(H.keys(value), ["bytes","mode","sha256"])',
"pre-generic-failure":'if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed")',
"full-types":'fullTypes:fixed.fullTypes',
"complete-object-map":'expectedOldObjects:fixed.expectedOldObjects',
"success-8-24":'(base.verified_accepted_modules.length === 8 && base.native_stage_count === 24)',
"failed-step":'["failure","cancelled","timed_out"].includes(native.conclusion)',
"successful-collection":'cleanStep(collect) && bundle !== null',
"global-fail-closed":'const valid = failures.length === 0 && base?.transcript_valid === true',
"invalid-empty-verified":'const verifiedNames = valid ? base.verified_accepted_modules : []',
"invalid-empty-accepted":'const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : []',
"diagnostic-partition":'partition:valid ? base.partition : null',
"full-source-authority":'source_review:target.original_source_review, full_type_inventory:types',
"receipt-authority":'record.stage_receipts.some(r => r.name === s.name)',
"no-custody":'terminal_origin:suppliedOrigin, received_carrier:null',
"no-retention":'retained_provider_count:139, provider_retention_performed:false',
"external-authentication":'does not independently fetch or authenticate GitHub metadata or Git ancestry',
"external-latch":'cannot independently enforce that an external caller invokes it only once',
"no-global-claim":'original196_status:"UNRESOLVED; this parser does not prove or disprove P196."'
};
for(const[name,s]of Object.entries(guards))check("guards/"+name,tail.includes(s));
check("guards/one-generic-call",tail.split("base = verifyNativeTranscript(").length-1===1);
check("guards/fail-order",tail.indexOf(guards["pre-generic-failure"])<tail.indexOf("base = verifyNativeTranscript("));
check("guards/no-side-effect-import",!/\brequire\s*\(|\bimport\s*(?:\(|["'])|\bfetch\s*\(|\bspawn\s*\(|\bexec\s*\(/.test(tail));
check("guards/export",tail.includes("module.exports = {\n  verifyNextEightLowHighReturnNativeTranscript,\n  NEXT_EIGHT_LOW_HIGH_RETURN_STATIC_PIN,\n  NEXT_EIGHT_LOW_HIGH_RETURN_BASELINE_PIN\n};"));
check("guards/static-constant",tail.includes("const NEXT_EIGHT_LOW_HIGH_RETURN_STATIC_PIN = "+JSON.stringify(H(C["STATIC_INPUTS.json"]))+";"));
check("guards/schemas",["input_schema","result_schema","wrapper_schema","static_schema"].every(k=>tail.includes(K[k])));
const authorReport=J(I.author["AUTHOR_REPORT.json"]),receipt=J(I.author["PUBLICATION_READBACK.json"]),returned=J(I.author["RETURNED_REPRODUCTION.json"]);
for(const[path,value]of Object.entries(I.author)){const leaf=meta.final_tree.tree.find(e=>e.path==="author_checks/"+path),h=H(value);check("author/actual/"+path,leaf?.sha===h.git_blob&&leaf.size===h.bytes);}
check("author/current",authorReport.parser_core===id.core&&authorReport.binding_commit===id.binding&&authorReport.runtime_core===id.runtime_core);
check("author/attributed569",eq(authorReport.current_checks,{source:513,actual_binding:56,total:569,failures:0})&&returned.summary.checks_passed===569&&returned.summary.checks_failed===0);
check("author/returned-source-only",returned.candidate_parser_evaluation===false||returned.summary.candidate_program_execution===0);
check("author/receipt-identities",receipt.source_core===id.core&&receipt.source_tree===id.tree&&receipt.binding_commit===id.binding&&receipt.author_commit===id.author);
check("author/zero-operations",Object.values(authorReport.operations).every(v=>v===0));
check("author/mjs-unexecuted",returned.mjs_execution==="PROVIDED_NOT_EXECUTED");
const runtimeReview=J(I.runtime_review.report),runtimeReceipt=J(I.runtime_review.receipt);
check("runtime/review-identity",runtimeReview.source_commit===id.runtime_core&&runtimeReview.actual_binding_commit===id.runtime_binding&&runtimeReview.author_final===id.runtime_author_final);
check("runtime/review-status",runtimeReview.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&runtimeReview.checks_passed===6010&&runtimeReview.checks_failed===0);
check("runtime/receipt-held",typeof runtimeReceipt==="object"&&I.runtime_review.receipt.length>0);
const groups={};for(const r of rows){const k=r.id.split("/")[0];groups[k]??={passed:0,failed:0};groups[k][r.pass?"passed":"failed"]++;}
return{schema:"p196-r134-current-fixed8-parser-source-checks-v1",checks_passed:rows.filter(r=>r.pass).length,checks_failed:rows.filter(r=>!r.pass).length,groups,checks:rows,parser_evaluations:0,synthetic_parser_evaluations:0,old_suite_reexecutions:0};
}
module.exports={checkParserSource,canonical};
