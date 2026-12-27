function verifyFourteenThird(files,H){
 const checks=[];const ck=(id,v)=>checks.push({id,passed:!!v});const read=p=>JSON.parse(files[p]);
 const e=read("CURRENT_ENDPOINT_CONTRACT.json"),cl=read("EXACT_SOURCE_CLOSURE.json"),scope=read("CURRENT_SCOPE.json"),ib=read("INPUT_BINDINGS.json");
 const src=files["OuterElevenTenEightSeventeenFourteenThirdColumn.lean"],aud=files["AUDIT_OuterElevenTenEightSeventeenFourteenThirdColumn.lean"];
 const review=read("authority/Fourteen_INDEPENDENT_SOURCE_REVIEW.json"),ai=read("authority/accepted_imports49.json"),old=read("authority/accepted_imports48_original.json"),prior=read("authority/PRIOR_OPERATIVE_CLOSURE50.json");
 ck("source_binding",H.fingerprint(src).sha256===e.source_sha256&&H.fingerprint(src).bytes===35489);
 ck("audit_binding",H.fingerprint(aud).sha256===e.audit_sha256&&H.fingerprint(aud).bytes===6460);
 ck("complete_public_declaration",src.includes(e.full_declaration)&&e.full_declaration==="theorem "+e.endpoint.split(".").at(-1)+e.literal_type);
 ck("complete_literal_audit",aud.includes(e.audit_literal_type)&&e.literal_type_sha256===H.fingerprint(e.literal_type).sha256&&e.audit_literal_type_sha256===H.fingerprint(e.audit_literal_type).sha256);
 ck("exact_original_telescope",e.public_telescope===review.public_telescope&&e.literal_type.startsWith(review.public_telescope)&&e.audit_literal_type.startsWith(review.public_telescope));
 const names=[...review.public_telescope.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(x=>x[1]);
 ck("original17_binders14_premises",names.length===17&&names.filter(x=>x.startsWith("h")).length===14&&e.original_binders===17&&e.original_premises===14&&e.additional_public_premises===0);
 function firstFive(type){let pos=review.public_telescope.length;for(let i=0;i<5;i++){pos=type.indexOf("→",pos);if(pos<0)throw Error("Missing implication");pos++;}return{prefix:type.slice(0,pos),goal:type.slice(pos).trim()};}
 const os=firstFive(review.complete_source_type),oa=firstFive(review.complete_literal_audit_type),ns=firstFive(e.literal_type),na=firstFive(e.audit_literal_type);
 ck("five_original_implications",os.prefix===ns.prefix&&oa.prefix===na.prefix&&e.conclusion_implications===5);
 ck("complete_prior_source_conclusion",ns.goal.includes(os.goal));
 ck("complete_prior_expanded_audit_conclusion",na.goal.includes(oa.goal));
 ck("one_new_import",(src.match(/^import /gm)||[]).length===1&&src.startsWith("import P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport\n"));
 ck("one_public_endpoint",(src.match(/^theorem /gm)||[]).length===1);
 ck("strict_source_options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false")&&!/set_option\s+linter\./.test(src));
 ck("no_unjustified_proof_tokens",!(/\b(?:sorry|admit|axiom|native_decide)\b/.test(src)));
 ck("source_only_status",scope.status==="SOURCE_PACKET_METADATA_COMPLETE_NATIVE_PENDING"&&scope.native_executions===0&&scope.model_executions===0&&scope.old_proof_reruns===0&&scope.original_provider_requests===0&&scope.P196==="UNDECIDED");
 const cp=read("COPIED_PRIVATE_SPANS.json");ck("sixteen_exact_private_spans",Object.keys(cp).length===16);
 for(const[name,body]of Object.entries(cp))ck("exact_copy:"+name,body.startsWith("private theorem "+name)&&/\s/.test(body.charAt(("private theorem "+name).length))&&src.includes(body)&&files["dependency/FourteenSource.lean.txt"].includes(body));
 ck("current_parent_source",H.fingerprint(files["dependency/FourteenSource.lean.txt"]).sha256==="49aa918aa2a9d179fdb3278d8718ac25ce2671b2a164c18905b75ccb77dc0cf9"&&review.source.sha256==="49aa918aa2a9d179fdb3278d8718ac25ce2671b2a164c18905b75ccb77dc0cf9");
 ck("exact49_input_append",ai.imports.length===49&&old.imports.length===48&&JSON.stringify(ai.imports.slice(0,48))===JSON.stringify(old.imports));
 const tw=ai.imports[48];ck("genuine_twelve_admission",tw.module.endsWith(".OuterElevenTenEightSeventeenTwelveSupport")&&tw.object.sha256==="c47a336a3830adea8467aa8e8289b799528b65226e0f6f0389e329176115f2e8"&&tw.original_acceptance.sha256===H.fingerprint(files["authority/Twelve_ROOT_NATIVE_ACCEPTANCE.json"]).sha256);
 ck("exact51_node_counts",cl.accepted_inputs===49&&cl.pending_inputs===1&&cl.new_modules===1&&cl.total_nodes===51&&Object.keys(cl.graph).length===51&&cl.project_edges===87&&cl.standard_edges===5);
 for(const a of ai.imports)ck("accepted_graph:"+a.module,JSON.stringify(cl.graph[a.module])===JSON.stringify(a.imports)&&JSON.stringify(cl.accepted_graph[a.module])===JSON.stringify(a.imports));
 ck("prior50_graph_exact",Object.entries(prior.graph).every(([m,ds])=>JSON.stringify(cl.graph[m])===JSON.stringify(ds)));
 ck("new_graph_edge",JSON.stringify(cl.graph[e.module])===JSON.stringify(["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport"]));
 ck("topological_order",cl.topological_order.length===51&&new Set(cl.topological_order).size===51&&Object.entries(cl.graph).every(([m,ds])=>ds.every(d=>d==="Std"||cl.topological_order.indexOf(d)<cl.topological_order.indexOf(m))));
 ck("edge_counts",Object.values(cl.graph).flat().filter(x=>x!=="Std").length===87&&Object.values(cl.graph).flat().filter(x=>x==="Std").length===5);
 ck("pending_not_promoted",cl.native_acceptance===false&&cl.new_object===null&&cl.pending_authority.native_acceptance===null);
 ck("complete69_origin_records",ib.rows.length===69&&new Set(ib.rows.map(x=>x.path)).size===69);
 for(const row of ib.rows){const f=H.fingerprint(files[row.path]);ck("complete_origin:"+row.path,f.bytes===row.bytes&&f.sha256===row.sha256&&f.git_blob_sha1===row.git_blob_sha1);}
 const packet=read("ACTUAL_PRIOR_PACKET.json"),raw=read("ACTUAL_PRIOR_COMMIT.json");ck("actual_prior55_packet",packet.sha==="a9c80a301d4b9c91104153310e2f78f60d21d805"&&packet.truncated===false&&packet.tree.filter(x=>x.type==="blob").length===55);
 for(const row of packet.tree.filter(x=>x.type==="blob")){const f=H.fingerprint(files["prior_fourteen/"+row.path]);ck("actual_prior_blob:"+row.path,f.git_blob_sha1===row.sha&&f.bytes===row.size&&row.mode==="100644");}
 ck("actual_prior_raw_parent",raw.sha==="df932d52f9d86294a3c99b9fdb3d91bb987a2a1a"&&raw.tree.sha==="53b21b82a3f10e6930271e2601dd7fe3aef7b4d5"&&raw.parents.length===1&&raw.parents[0].sha==="dddd290d7ea75e384c347ef057ac8d0620ef6842");
 const er=read("EARLY_ACTUAL_COMMIT.json"),ed=read("EARLY_ACTUAL_DELTA.json");
 ck("early_exact_parent",er.sha==="f3cf2d5624d99ed6a53afb5460d35a78b85b03d4"&&er.parents.length===1&&er.parents[0].sha==="c840d53f89c33f012649545d4534907fc8390eb2");
 ck("early_five_unchanged",ed.files.length===5&&ed.files.every(x=>x.status==="added"&&H.fingerprint(files[x.filename.split("/").at(-1)]).git_blob_sha1===x.sha));
 return{schema:1,status:checks.every(x=>x.passed)?"PASS_SOURCE_ONLY_DATA":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,actions:{Lean:0,model:0,old_proof:0,original_provider:0},qualification:"DATA-only consistency and immutable provenance; not compilation, semantic proof checking or independent approval."};
}