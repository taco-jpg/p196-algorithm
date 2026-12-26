function verifyFourteenFourth(files,H){
const checks=[],ck=(id,v)=>checks.push({id,passed:!!v}),read=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const e=read("CURRENT_ENDPOINT_CONTRACT.json"),cl=read("EXACT_SOURCE_CLOSURE.json"),scope=read("CURRENT_SCOPE.json"),review=read("authority/Third_INDEPENDENT_SOURCE_REVIEW.json");
const src=files["OuterElevenTenEightSeventeenFourteenFourthColumn.lean"],aud=files["AUDIT_OuterElevenTenEightSeventeenFourteenFourthColumn.lean"];
const parent=files["prior_third/OuterElevenTenEightSeventeenFourteenThirdColumn.lean"],parentAudit=files["prior_third/AUDIT_OuterElevenTenEightSeventeenFourteenThirdColumn.lean"];
ck("source_exact",H.fingerprint(src).bytes===35711&&H.fingerprint(src).sha256===e.source_sha256);
ck("audit_exact",H.fingerprint(aud).bytes===7445&&H.fingerprint(aud).sha256===e.audit_sha256);
ck("complete_source_declaration",src.includes(e.full_declaration)&&e.full_declaration==="theorem "+e.endpoint.split(".").at(-1)+e.literal_type);
ck("complete_literal_audit",aud.includes(e.audit_literal_type)&&H.fingerprint(e.literal_type).sha256===e.literal_type_sha256&&H.fingerprint(e.audit_literal_type).sha256===e.audit_literal_type_sha256);
ck("original_public_telescope",e.public_telescope===review.public_telescope&&e.literal_type.startsWith(review.public_telescope)&&e.audit_literal_type.startsWith(review.public_telescope));
const names=[...e.public_telescope.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(m=>m[1]);
ck("full17_14_no_new_premise",names.length===17&&names.filter(x=>x.startsWith("h")).length===14&&e.original_binders===17&&e.original_premises===14&&e.additional_public_premises===0);
function split(type){let p=review.public_telescope.length;for(let i=0;i<5;i++){p=type.indexOf("→",p);if(p<0)throw Error("implication");p++;}return{prefix:type.slice(0,p),goal:type.slice(p).trim()};}
const ns=split(e.literal_type),na=split(e.audit_literal_type),os=split(review.complete_source_type),oa=split(review.complete_literal_audit_type);
ck("five_original_implications",ns.prefix===os.prefix&&na.prefix===oa.prefix&&e.conclusion_implications===5);
ck("entire_previous_source_goal_retained",ns.goal.includes(os.goal));
ck("entire_previous_literal_goal_retained",na.goal.includes(oa.goal));
ck("one_import_one_public_endpoint",(src.match(/^import /gm)||[]).length===1&&src.startsWith("import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn\n")&&(src.match(/^theorem /gm)||[]).length===1);
ck("strict_options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false")&&!/set_option\s+linter\./.test(src));
ck("no_unjustified_tokens",!/\b(?:sorry|admit|axiom|native_decide)\b/.test(src+aud));
ck("parent_source_exact",H.fingerprint(parent).sha256==="3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31"&&parent.includes(review.complete_source_type));
ck("parent_audit_exact",H.fingerprint(parentAudit).sha256==="a4fd192a6ee4452c2b40b99e619bb849d35d912bbca6b56189b8b7d30e4150bf"&&parentAudit.includes(review.complete_literal_audit_type));
ck("genuine_source_review_pending_native",review.status==="PASS_UNCOMPILED"&&review.native_acceptance===null&&review.candidate_commit==="bc3b7b6302a5896fc3f24e619c1d33dc4e1feb1b");
const cp=read("COPIED_PRIVATE_SPANS.json");ck("fifteen_exact_private_spans",Object.keys(cp).length===15);
for(const [name,body]of Object.entries(cp))ck("copied:"+name,body.startsWith("private theorem "+name)&&/\s/.test(body.charAt(("private theorem "+name).length))&&parent.includes(body)&&src.includes(body));
ck("same_history_and_internal_width",src.includes("hAad hPad hV14 hW15 hGrowA hGrowP hAP hPU")&&src.includes("hP9 hPHigh10 hu14 hPlateau.1 hPlateau.2.1 hThird.1")&&src.includes("15 ≤ V := hV15")&&src.includes("15 ≤ W := hW15"));
ck("exact_new_conclusion_definition",src.includes(files["NEW_CONCLUSION_DEFINITION.lean.txt"]));
ck("source_only_actions",scope.status==="SOURCE_PACKET_METADATA_COMPLETE_NATIVE_PENDING"&&scope.P196==="UNDECIDED"&&scope.native_executions===0&&scope.model_executions===0&&scope.old_proof_reruns===0&&scope.original_provider_requests===0);
const run=read("authority/Fourteen_ORIGINAL_RUN.json"),fr=read("authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json"),old=read("authority/accepted_imports49.json"),ix=read("authority/ACCEPTED50_IDENTITY_INDEX.json").imports;
ck("original_fourteen_receipt_bound",H.fingerprint(files["authority/Fourteen_ORIGINAL_RUN.json"]).sha256==="06979c08f44f74165071adcae8874fc924468e1ffe1eda435ae6f33062b8edcb"&&run.status==="passed"&&run.source_commit==="afb63fc02714097425ecdcfe94abe0e7d636ba18");
ck("genuine_fourteen_native_admission",fr.status==="ACCEPTED_REPAIRED_FOURTEEN_ORIGINAL_THREE_STAGE_NATIVE"&&fr.root_data_review.check_count===4231&&fr.root_data_review.failed.length===0&&fr.branch_closure_count_after===50&&fr.targets[0].object.sha256==="e0eb9c623f206b73dba5e08eb73a975fccd169daa9ac165a1e889a67f9640f83");
ck("exact50_identity_index",old.imports.length===49&&ix.length===50);
for(let i=0;i<49;i++){const a=old.imports[i],b=ix[i];ck("accepted_identity:"+a.module,a.module===b.module&&eq(a.imports,b.imports)&&a.source.sha256===b.source.sha256&&a.source.bytes===b.source.bytes&&a.object.sha256===b.object.sha256&&a.object.bytes===b.object.bytes&&eq(a.original_acceptance,b.original_acceptance));}
ck("accepted_fifty",ix[49].module===fr.targets[0].module&&ix[49].source.sha256===fr.targets[0].source_sha256&&ix[49].object.sha256===fr.targets[0].object.sha256&&ix[49].original_acceptance.sha256===H.fingerprint(files["authority/Fourteen_ROOT_NATIVE_ACCEPTANCE.json"]).sha256);
ck("52node_scope",cl.accepted_inputs===50&&cl.pending_inputs===1&&cl.new_modules===1&&cl.total_nodes===52&&Object.keys(cl.graph).length===52);
ck("accepted50_graph_exact",eq(cl.accepted_graph,run.source_graph));
for(const x of ix)ck("accepted_graph:"+x.module,eq(cl.graph[x.module],x.imports)&&eq(cl.accepted_graph[x.module],x.imports));
ck("pending_third_exact",eq(cl.pending_graph,{["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn"]:["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport"]})&&cl.pending_authority.native_acceptance===null);
ck("new_fourth_edge",eq(cl.target_graph[e.module],["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn"])&&eq(cl.graph[e.module],cl.target_graph[e.module]));
ck("edge_counts",Object.values(cl.graph).flat().filter(x=>x!=="Std").length===88&&Object.values(cl.graph).flat().filter(x=>x==="Std").length===5&&cl.project_edges===88&&cl.standard_edges===5);
ck("topological_order",cl.topological_order.length===52&&new Set(cl.topological_order).size===52&&Object.entries(cl.graph).every(([m,ds])=>ds.every(d=>d==="Std"||cl.topological_order.indexOf(d)<cl.topological_order.indexOf(m))));
ck("pending_not_promoted",cl.native_acceptance===false&&cl.new_object===null&&scope.native_acceptance===false);
const packet=read("ACTUAL_PRIOR_PACKET.json"),whole=read("PRIOR_SOURCE_READBACK.json"),rw=read("PRIOR_REVIEW_READBACK.json"),reuse=read("READ_REUSE.json").rows;
ck("prior88_packet_actual",packet.sha==="aa4995bf4c002f4d1e00eeda744a9f5a32887915"&&!packet.truncated&&packet.tree.filter(x=>x.type==="blob").length===88&&whole.body_count===88);
ck("historical_readbacks_bound",H.fingerprint(files["PRIOR_SOURCE_READBACK.json"]).sha256==="7464055999fb9c86915dd3339b24d8ec633b1a87cc199f47d55795444e8d9895"&&H.fingerprint(files["PRIOR_REVIEW_READBACK.json"]).sha256==="ca3ca92ecef354964e13fbce5ecc10345a3f60be27584904a4b6ecd624d0dd4c");
ck("exact102_reuse_rows",reuse.length===102&&new Set(reuse.map(x=>x.path)).size===102);
for(const x of packet.tree.filter(x=>x.type==="blob")){const a=whole.complete_readbacks.find(r=>r.path===x.path),b=reuse.find(r=>r.path==="prior_third/"+x.path);ck("exact_prior_whole_reuse:"+x.path,!!a&&!!b&&a.passed&&a.bytes===x.size&&a.git_blob_sha1===x.sha&&a.sha256===b.sha256&&b.git_blob_sha1===x.sha&&b.mode===x.mode&&b.fresh_body_claim===false);}
for(const x of rw.complete_whole_readbacks){const b=reuse.find(r=>r.path==="third_review/"+x.path);ck("exact_review_whole_reuse:"+x.path,!!b&&x.passed&&x.whole_readback&&x.bytes===b.bytes&&x.sha256===b.sha256&&x.git_blob_sha1===b.git_blob_sha1&&b.fresh_body_claim===false);}
const early=read("EARLY_ACTUAL_COMMIT.json"),earlyRead=read("EARLY_COMPLETE_READBACK.json");ck("early_same_parent",early.sha==="a56555510190f685dbe3ccfff4c753b4a764b856"&&early.parents.length===1&&early.parents[0].sha==="bc3b7b6302a5896fc3f24e619c1d33dc4e1feb1b");
ck("early_five_count",Object.keys(earlyRead).length===5);for(const[p,h]of Object.entries(earlyRead)){const got=H.fingerprint(files[p]);ck("early_five_unchanged:"+p,got.bytes===h.bytes&&got.sha256===h.sha256&&got.git_blob_sha1===h.git_blob_sha1);}
return{schema:1,status:checks.every(x=>x.passed)?"PASS_SOURCE_ONLY_DATA":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,actions:{Lean:0,model:0,old_proof:0,original_provider:0},qualification:"Exact text, graph and saved whole-body provenance checks only. This does not perform Lean compilation or independent mathematical approval."};
}
