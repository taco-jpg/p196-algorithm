return function checkCanonicalVersionSource(H,sourceRaw,externalRawByRole,mode="check"){
const S=JSON.parse(sourceRaw),R={},checks=[],enc=x=>JSON.stringify(x,null,2)+"\n";
const eqPin=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
function ck(code,value,detail){checks.push({code,pass:!!value,...(detail===undefined?{}:{detail})});if(!value)throw Error(code);}
ck("SOURCE_SCHEMA",S.schema==="p196.six-active.canonical-version-SOURCE.v1"&&S.status==="SOURCE_ONLY_PENDING_ROOT_SELECTION");
ck("MODE",["check","core","boundary","boundary-result","images"].includes(mode));
ck("EXACT_EXTERNAL_DOMAIN",JSON.stringify(Object.keys(externalRawByRole).sort())===JSON.stringify(S.records.filter(x=>x.external===true).map(x=>x.role).sort()));
ck("UNIQUE_RECORD_DOMAIN",S.records.length===S.record_count&&S.records.length<=100&&new Set(S.records.map(x=>x.role)).size===S.records.length);
let completeBytes=0;
for(const row of S.records){const raw=row.external===true?externalRawByRole[row.role]:row.complete_utf8;ck("COMPLETE_RECORD:"+row.role,typeof raw==="string"&&eqPin(H.pin(raw),row.pin));R[row.role]=raw;completeBytes+=row.pin.bytes;}
ck("BOUNDED_COMPLETE_INPUTS",completeBytes<=16777216);
const T=new Function(R["helpers/git-tree.js"])(),lex=new Function("return "+R["helpers/lean-lex.js"])(),P=JSON.parse(R["proposal/current.json"]),O=JSON.parse(R["history/original-proposal.json"]),Spec=JSON.parse(R["spec/current.json"]),OldSpec=JSON.parse(R["history/original-spec.json"]),V=Spec.source_version_selection,D=JSON.parse(R["status/decision.json"]),Historical=JSON.parse(R["status/complete-result.json"]),Root=JSON.parse(R["status/Root-replay.json"]),Base=JSON.parse(R["providers/current-Lean.json"]),Closure=JSON.parse(R["proof/dependency-closure.json"]);
const sources=Object.fromEntries(P.pairs.map(x=>[x.original_module,x.before_complete_utf8])),oldSources=Object.fromEntries(O.pairs.map(x=>[x.original_module,x.before_complete_utf8]));
ck("EXACT_SELECTED_PROPOSAL",eqPin(H.pin(R["proposal/current.json"]),S.expected.proposal));
ck("EXPLICIT_SELECTION_DELIVERY",JSON.stringify(V)===JSON.stringify(JSON.parse(R["spec/version-selection.json"]))&&JSON.stringify(P.source_version_selection)===JSON.stringify(V));
ck("HISTORICAL_DECISION_BINDING",eqPin(V.historical_status_decision,H.pin(R["status/decision.json"]))&&eqPin(V.historical_status_result,H.pin(R["status/complete-result.json"]))&&eqPin(V.root_historical_status_replay,H.pin(R["status/Root-replay.json"])));
ck("ROOT_1804_EXACT_REPLAY",Root.conditions===1804&&Root.whole_inputs===15&&eqPin(Root.root_exact_result,H.pin(R["status/complete-result.json"]))&&Root.proposed_original_versions_selected===false);
ck("HISTORICAL_TOTAL_SCOPE",Historical.summary.accepted_original_versions===14&&Historical.summary.rejected_original_versions===5&&Historical.summary.explicit_uninvoked_original_versions===1&&Historical.summary.pending_guard23_sources===7&&Historical.summary.separate_official_replay_supplied===false);
ck("NO_CURRENT_AUTHORITY",Object.values(P.actual).every(x=>x===null)&&V.root_selection===null&&V.historical_accepted_objects_reused===false);
for(const x of V.requested_original_sources){const y=D.requested_six_exact_versions.find(z=>z.module===x.module);ck("REQUESTED_STATUS_LITERAL:"+x.module,JSON.stringify(x)===JSON.stringify(y));}
for(const x of V.selected_root_sources){const y=D.different_later_accepted_versions.find(z=>z.module===x.module&&eqPin(z.source,x.source))||D.requested_six_exact_versions.find(z=>z.module===x.module&&eqPin(z.source,x.source));ck("SELECTED_EXACT_HISTORICAL_STATUS:"+x.module,!!y&&JSON.stringify(x)===JSON.stringify(y)&&x.separate_official_object_checker===false&&x.classification==="HISTORICAL_WHOLE_SOURCE_AND_EXACT_IMPORTED_TYPES_PASS");}
ck("LATER_SCALAR_STATUS_LITERAL",JSON.stringify(V.later_exact_supplier_status)===JSON.stringify(D.requested_supplier));
const comparison=new Function(R["checkers/published-repairs.js"])()(H,R["helpers/lean-lex.js"],R["helpers/line-diff.js"],[
{module:"P196.CarrySwitchMaximalCatalogue",before_blob:"a7f4b79505d2f1e890231da441592c3abbc48319",after_blob:"40bf1604264d2b2453235d20b1b3357c02d6b562",before_raw:oldSources["P196.CarrySwitchMaximalCatalogue"],after_raw:sources["P196.CarrySwitchMaximalCatalogue"]},
{module:"P196.OriginalArithmeticGuard.BoundedStockDeletion",before_blob:"47fc40f4583221285b16323a96bb438d5bda28a6",after_blob:"78063b4e9720f7b66c2478bc00d833915a8d9cd0",before_raw:oldSources["P196.OriginalArithmeticGuard.BoundedStockDeletion"],after_raw:sources["P196.OriginalArithmeticGuard.BoundedStockDeletion"],literal_supplier_raw:R["evidence/literal-private-proof-supplier.lean"]}
]);
ck("EXACT_58_PUBLIC_VERSION_COMPARISON",comparison===R["proof/published-repairs.json"]&&JSON.parse(comparison).check_count===58);
ck("COMPLETE_SUPPLIER_PROOF_INPUT",R["evidence/literal-private-proof-supplier.lean"]===sources["P196.OriginalArithmeticGuard.HomogeneousIntervalReplacement"]);
const builder=new Function(R["checkers/proposal-builder.js"])(),newRaw=builder(H,R["spec/current.json"],sources,R["providers/current-Lean.json"],R["helpers/lean-lex.js"],"proposal"),newResult=builder(H,R["spec/current.json"],sources,R["providers/current-Lean.json"],R["helpers/lean-lex.js"],"check");
ck("EXACT_CURRENT_PROPOSAL_REPRODUCTION",newRaw===R["proposal/current.json"]);
ck("EXACT_917_SOURCE_CHECKS",newResult===R["proof/source-result.json"]&&JSON.parse(newResult).check_count===917);
const oldBuilder=new Function(R["history/original-builder.js"])(),oldRaw=oldBuilder(H,R["history/original-spec.json"],oldSources,R["providers/current-Lean.json"],R["helpers/lean-lex.js"],"proposal");
ck("EXACT_REJECTED_ORIGINAL_PROPOSAL_RETAINED",oldRaw===R["history/original-proposal.json"]&&O.status==="SOURCE_ONLY_UNSELECTED");
ck("REGISTRY_WHOLE_BYTES_LITERAL",JSON.stringify(P.registry)===JSON.stringify(O.registry));
const changed=P.operations.filter(x=>JSON.stringify(x)!==JSON.stringify(O.operations.find(y=>y.path===x.path)));
ck("ONLY_TWO_NEW_MODULE_IMAGES_CHANGED",changed.length===2&&changed.every(x=>P.pairs.some(y=>y.canonical_path===x.path&&V.replacements.some(z=>z.module===y.original_module))));
for(const pair of P.pairs.filter(x=>!V.replacements.some(y=>y.module===x.original_module)))ck("LITERAL_31_PROPOSED_PAIRS:"+pair.original_module,JSON.stringify(pair)===JSON.stringify(O.pairs.find(y=>y.original_module===pair.original_module)));
const pair=JSON.parse(R["proof/builder-correspondence.json"]);ck("WHOLE_BUILDER_PAIR",pair.before_complete_utf8===R["history/original-builder.js"]&&pair.after_complete_utf8===R["checkers/proposal-builder.js"]&&pair.spans.length===2);
let forward="",cursor=0,inverse="",last=0;for(const x of pair.spans){ck("BUILDER_BEFORE_SPAN:"+x.old_start,pair.before_complete_utf8.slice(x.old_start,x.old_end)===x.before);forward+=pair.before_complete_utf8.slice(cursor,x.old_start)+x.after;cursor=x.old_end;ck("BUILDER_AFTER_SPAN:"+x.new_start,pair.after_complete_utf8.slice(x.new_start,x.new_end)===x.after);inverse+=pair.after_complete_utf8.slice(last,x.new_start)+x.before;last=x.new_end;}forward+=pair.before_complete_utf8.slice(cursor);inverse+=pair.after_complete_utf8.slice(last);ck("WHOLE_BUILDER_FORWARD_INVERSE",forward===pair.after_complete_utf8&&inverse===pair.before_complete_utf8);

const Cache=JSON.parse(R["evidence/guard18-cache.json"]),Sup=JSON.parse(R["proof/supplier-provenance.json"]);
ck("SUPPLIER_CACHE_BINDING",eqPin(Sup.cache,H.pin(R["evidence/guard18-cache.json"]))&&Sup.selected.length===27);
for(const x of Sup.selected){
 ck("SUPPLIER_SELECTED_PIN:"+x.module,eqPin(x.source,Spec.sources[x.module].pin)&&eqPin(x.source,OldSpec.sources[x.module].pin));
 if(x.module==="P196.OriginalArithmeticGuard.OriginalScalarInterior"){ck("SCALAR_LATER_STATUS_OVERRIDE_ONLY",JSON.stringify(x.later_exact_status)===JSON.stringify(D.requested_supplier)&&x.original_cache_descriptor.status==="NO_CURRENT_ADMISSION_BOUND");}
 else{const q=Cache.restored_rows.find(y=>y.module===x.module)||Cache.verified_new_guard_objects.find(y=>y.module===x.module)?.fresh;ck("WHOLE_CACHE_SOURCE_JOIN:"+x.module,!!q&&eqPin(q.source,x.source));}
 ck("NO_SUPPLIER_CURRENT_ACCEPTANCE:"+x.module,x.current_compilation===null);
}
const sourceMap=JSON.parse(R["proof/original-canonical-map.json"]);ck("EXACT_PATH_MAP_DOMAIN",sourceMap.rows.length===33);
for(const x of sourceMap.rows){const q=P.pairs.find(y=>y.original_module===x.original_module);ck("EXACT_PATH_SOURCE_JOIN:"+x.original_module,!!q&&q.canonical_path===x.canonical_path&&eqPin(q.before,x.selected_source)&&eqPin(q.after,x.canonical_source));}
const oc=JSON.parse(R["providers/original-commit.json"]),or=JSON.parse(R["providers/original-root.json"]),ol=JSON.parse(R["providers/original-lean-root.json"]),op=JSON.parse(R["providers/original-lean-P196.json"]),og=JSON.parse(R["providers/original-guard.json"]);
ck("FIXED_ORIGINAL_COMMIT_ROOT",oc.sha===Spec.original_interval.after&&oc.tree.sha===or.sha&&or.sha===Spec.original_interval.after_tree);
for(const [name,x]of [["root",or],["lean",ol],["P196",op],["guard",og]])ck("WHOLE_ORIGINAL_NATIVE_DIRECTORY:"+name,T(H,x.tree).sha===x.sha&&!x.truncated);
ck("ORIGINAL_DIRECTORY_ANCESTRY",or.tree.some(x=>x.path==="lean"&&x.sha===ol.sha)&&ol.tree.some(x=>x.path==="P196"&&x.sha===op.sha)&&op.tree.some(x=>x.path==="OriginalArithmeticGuard"&&x.sha===og.sha));
for(const m of Spec.roots){const tree=m.includes(".OriginalArithmeticGuard.")?og:op,leaf=tree.tree.find(x=>x.path===m.split(".").at(-1)+".lean"),q=V.requested_original_sources.find(x=>x.module===m);ck("REQUESTED_ENDPOINT_LEAF:"+m,!!leaf&&leaf.sha===q.source.git_blob&&leaf.size===q.source.bytes&&leaf.type==="blob"&&leaf.mode==="100644");}
for(const [name,module]of [["MaximalCatalogue","P196.CarrySwitchMaximalCatalogue"],["BoundedStockDeletion","P196.OriginalArithmeticGuard.BoundedStockDeletion"]]){const x=D.requested_six_exact_versions.find(y=>y.module===module),raw=R["history/failure-"+name+".txt"];ck("REJECTED_FULL_STREAM:"+name,eqPin(H.pin(raw),x.failure_stdout)&&raw.includes("error:")&&raw.includes("sorryAx")&&x.original_status==="REJECTED"&&x.object===null);}
const nativeLeaves=new Map(Base.tree.filter(x=>x.type==="blob").map(x=>["lean/"+x.path,x])),closureNodes=new Map;
ck("EXACT_52_SOURCE_CLOSURE",Closure.counts.new_modules===33&&Closure.counts.current_modules===19&&Closure.counts.total_source_dependency_closure===52&&Closure.new_modules.length===33&&Closure.current_modules.length===19);
const parseImports=raw=>[...lex(raw).matchAll(/^[ \t]*(?:public[ \t]+)?import[ \t]+([^\n]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
for(const x of Closure.current_modules){const raw=R["current-dependencies/"+x.module+".lean"],leaf=nativeLeaves.get(x.path);ck("WHOLE_CURRENT_DEPENDENCY:"+x.module,!!leaf&&leaf.sha===x.source.git_blob&&leaf.size===x.source.bytes&&eqPin(H.pin(raw),x.source)&&leaf.mode==="100644");ck("LITERAL_CURRENT_IMPORTS:"+x.module,JSON.stringify(parseImports(raw))===JSON.stringify(x.imports));closureNodes.set(x.module,x);}
for(const x of Closure.new_modules){const q=P.pairs.find(y=>y.canonical_module===x.module);ck("PROPOSED_DEPENDENCY:"+x.module,!!q&&x.path===q.canonical_path&&eqPin(x.source,q.after)&&JSON.stringify(parseImports(q.after_complete_utf8))===JSON.stringify(x.imports));closureNodes.set(x.module,x);}
ck("EXACT_TOPOLOGICAL_DOMAIN",Closure.topological_order.length===52&&new Set(Closure.topological_order).size===52&&Closure.topological_order.every(x=>closureNodes.has(x)));
const positions=new Map(Closure.topological_order.map((m,i)=>[m,i]));
for(const x of closureNodes.values())for(const to of x.imports)ck("FRESH_DEPENDENCY_EDGE:"+x.module+":"+to,to==="Std"||positions.has(to)&&positions.get(to)<positions.get(x.module));
ck("SINGLE_TOOLCHAIN_BOUNDARY",JSON.stringify(Closure.toolchain_boundaries)==='["Std"]'&&Spec.resource_contract.toolchain==="leanprover/lean4:v4.19.0");
const ban=/(?<![\p{L}\p{N}_.'])(?:sorry|admit|native_decide)(?![\p{L}\p{N}_'])|^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+)?axiom\s/mu;
const meta=/set_option\s+debug\.|(?<![\p{L}\p{N}_.'])(?:run_cmd|run_elab|run_meta|addDecl|addAndCompile|implemented_by|unsafe|modifyEnv|setEnv|initialize|builtin_initialize|elab_rules|elab|#eval)(?![\p{L}\p{N}_'])|@\[\s*extern/mu;
for(const q of P.pairs){const clean=lex(q.after_complete_utf8);ck("QUALIFIED_LEXICAL_POLICY:"+q.canonical_module,!ban.test(clean)&&!meta.test(clean));}
ck("LITERAL_CONTROL_PINS",Spec.unchanged_controls.verify===H.pin(R["controls/verify.py"]).git_blob&&Spec.unchanged_controls.lean_source===H.pin(R["controls/lean_source.py"]).git_blob&&Spec.unchanged_controls.registry_fragments===H.pin(R["controls/registry_fragments.py"]).git_blob);
ck("STRICT_RESOURCE_AND_AXIOMS",Spec.resource_contract.per_file_wall_seconds===1200&&Spec.resource_contract.address_space_bytes===8589934592&&JSON.stringify(Spec.resource_contract.allowed_axioms)==='["propext","Classical.choice","Quot.sound"]'&&Spec.resource_contract.new_axioms_allowed===false);
const delivery=JSON.parse(R["proof/afterimage-delivery.json"]);ck("EXACT_HOSTED_AFTERIMAGE_DOMAIN",delivery.files.length===36&&delivery.actual_tree_created===false&&delivery.canonical_selection===null);
for(const x of delivery.files){const o=P.operations.find(y=>y.path===x.path);ck("HOSTED_AFTERIMAGE_IDENTITY:"+x.path,!!o&&eqPin(x.pin,o.after)&&x.complete_hosted_readback===true);}
const models=[
["root-authority-must-remain-null",x=>x.source_version_selection.root_selection={granted:true},"VERSION_AUTHORITY_NULL"],
["official-credit-must-remain-null",x=>x.source_version_selection.separate_official_replay_for_selected_new_canonical_objects=true,"VERSION_AUTHORITY_NULL"],
["old-rejected-source-cannot-be-selected",x=>{const q=x.source_version_selection.selected_root_sources.find(y=>y.module==="P196.CarrySwitchMaximalCatalogue");q.source=x.source_version_selection.requested_original_sources.find(y=>y.module===q.module).source;},"VERSION_SELECTED_DOMAIN"],
["remove-replacement-rejected",x=>x.source_version_selection.replacements.pop(),"EXACT_TWO_PUBLISHED_REPLACEMENTS"],
["wrong-accepted-version-rejected",x=>x.source_version_selection.replacements[0].proposed_source.source.git_blob="0".repeat(40),"EXACT_TWO_PUBLISHED_REPLACEMENTS"],
["changed-supplier-pin-rejected",x=>x.source_version_selection.unchanged_supplier_sources[0].pin.git_blob="0".repeat(40),"UNCHANGED_27_SUPPLIER_PINS"],
["missing-supplier-rejected",x=>x.source_version_selection.unchanged_supplier_sources.pop(),"UNCHANGED_27_SUPPLIER_PINS"],
["scalar-official-promotion-rejected",x=>x.source_version_selection.later_exact_supplier_status.separate_official_object_checker=true,"EXACT_LATER_SCALAR_STATUS"],
["historical-disabled-record-required",x=>x.source_version_selection.prior_disabled_supplier_record_retained=false,"EXACT_LATER_SCALAR_STATUS"]
],modelResults=[];
for(const [name,edit,expected]of models){const x=JSON.parse(JSON.stringify(Spec));edit(x);let observed=null;try{builder(H,enc(x),sources,R["providers/current-Lean.json"],R["helpers/lean-lex.js"],"check");}catch(e){observed=e.message;}ck("QUALIFIED_REFUSAL_MODEL:"+name,observed===expected);modelResults.push({name,expected,observed,pass:observed===expected});}
ck("EXACT_REFUSAL_MODEL_RESULT",JSON.stringify(modelResults)===JSON.stringify(JSON.parse(R["proof/refusal-models.json"]).cases));

const rebase=JSON.parse(R["interface/base-rebinding.json"]);
ck("REBASE_WRAPPER_ONLY",JSON.stringify(rebase.allowed_rebind_fields)==='["base.commit","base.tree","base.files"]'&&rebase.immutable_lean_tree===Spec.base.lean_tree&&rebase.actual_base_rebinding===null);
ck("BASE_COUNTS_UNCHANGED",Spec.base.lean_modules===7492&&P.source_only_counts.projected_lean_modules===7525&&P.source_only_counts.projected_files===Spec.base.files+36);
if(mode==="images")return Object.fromEntries([...P.pairs.map(x=>[x.canonical_path,x.after_complete_utf8]),...P.registry.map(x=>[x.path,x.complete_utf8])]);
let boundary=null;
if(mode!=="core"){
 const raw=new Function(R["checkers/native-boundary.js"])()(H,T,R["proposal/current.json"],R["providers/current-Lean.json"],R["providers/current-root.json"]);
 const B=JSON.parse(raw),summary={...B};delete summary.checks;summary.complete_check_result=H.pin(raw);summary.original_proposal_status="Explicit published successor proposal; no actual tree or canonical selection.";
 ck("EXACT_33684_NATIVE_PROJECTION",B.check_count===33684&&eqPin(H.pin(raw),S.expected.boundary_result)&&B.all_pass&&B.actual_tree_created===false&&B.actual_commit_created===false);
 ck("EXACT_BOUNDARY_SUMMARY",enc(summary)===R["proof/native-boundary-summary.json"]);
 const parts=JSON.parse(R["proof/native-boundary-delivery.json"]);ck("LOSSLESS_BOUNDARY_WHOLE",eqPin(parts.whole,H.pin(raw))&&parts.whole_hosted===false&&parts.parts.length===10);
 let pos=0;for(const part of parts.parts){ck("LOSSLESS_BOUNDARY_PART:"+part.index,part.start_utf16===pos&&part.end_utf16>pos&&eqPin(H.pin(raw.slice(part.start_utf16,part.end_utf16)),part.pin));pos=part.end_utf16;}ck("LOSSLESS_COMPLETE_BOUNDARY",pos===raw.length);
 const oldSummary=JSON.parse(R["history/original-boundary-summary.json"]);ck("ALL_OLD_7492_TUPLES_LITERAL",JSON.stringify(oldSummary.old_7492_matrix)===JSON.stringify(B.old_7492_matrix)&&B.counts.old_lean_modules_preserved===7492&&B.counts.old_all_lean_subtree_leaves_preserved===8182);
 boundary={pin:H.pin(raw),conditions:B.check_count,expected_lean_tree:B.expected_lean_tree,expected_repository_tree:B.expected_repository_tree,whole_inverse_lean_tree:B.whole_inverse_lean_tree,whole_inverse_repository_tree:B.whole_inverse_repository_tree,counts:B.counts};
 if(mode==="boundary-result")return raw;
}
return enc({schema:"p196.six-active.canonical-version-source-replay.v1",status:"PASS_SOURCE_VERSION_AND_COMPUTED_BOUNDARY_ONLY",mode,source:H.pin(sourceRaw),complete_records:S.records.length,complete_record_bytes:completeBytes,checks,conditions:checks.length,all_pass:checks.every(x=>x.pass),components:{published_source_difference:{pin:H.pin(comparison),conditions:58},new_source_constructor:{pin:H.pin(newResult),conditions:917},original_unselected_proposal:{pin:H.pin(oldRaw),explicit_rejected_versions_retained:true},native_boundary:boundary},qualified_refusal_models:9,source_dependency_closure:{new:33,unchanged_current:19,total:52},registry:{fragments:3,explicit_named_public_declarations:266,private_declarations:107,current_global_loader_result:null},historical_status_carry:{Root_receipt:H.pin(R["status/Root-replay.json"]),complete_1804_projection:H.pin(R["status/complete-result.json"]),not_rerun_or_promoted:true},actual_tree_or_commit_created:false,Root_selection:null,CI_activation:null,native_compilation:null,official_replay:null,new_mathematical_proofs:false});
};
