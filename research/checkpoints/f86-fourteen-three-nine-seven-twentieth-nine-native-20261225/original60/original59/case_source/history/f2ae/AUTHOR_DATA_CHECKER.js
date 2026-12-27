function verifyCaseOutputQualification(files,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>H.canon(a)===H.canon(b),fp=H.fingerprint,J=p=>JSON.parse(files[p]);
 const types=J("PUBLIC_TYPES.json"),oldtypes=J("original/PUBLIC_TYPES.json"),scope=J("SOURCE_SCOPE.json"),old=files["original/Source.lean.txt"],src=files[types.source.file],audit=files[types.audit.file],ops=J("REPAIR_OPERATIONS.json"),base=J("authority/BASE_COMPLETE_BINDINGS.json"),basemap=new Map(base.rows.map(r=>[r.file,r]));
 ck("source_exact",fp(src).bytes===94061&&fp(src).sha256==="05d226b22823e1eac8e6a8314c0a5f16a1db02f9904d4d8836ca135b20d5c18a");
 ck("source_scope_binding",same(scope.source,types.source)&&["bytes","sha256","git_blob_sha1","mode"].every(k=>types.source[k]===fp(src)[k]));
 ck("audit_exact_unchanged",audit===files["original/FullTypeAudit.lean.txt"]&&fp(audit).sha256==="9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9");
 ck("base_source_exact",fp(old).sha256==="a2a1f2fc17f16454c038109d36c67c3cc0c18dcc9fc7cde29b772ecb7b5f06b7");
 ck("thirteen_exact_token_operations",ops.count===13&&ops.operations.length===13&&same(ops.changed_declarations,["growth_identity","matched_e_step","grand_predecessor_nineteen_bound"]));
 let forward=old;for(let i=0;i<ops.operations.length;i++){const o=ops.operations[i];ck("operation_only_qualification:"+i,o.after===o.before.replace(/\boutput\b/,"DecimalDigits.output"));ck("unique_forward:"+i,forward.split(o.before).length===2);forward=forward.replace(o.before,o.after);}
 ck("complete_forward",forward===src);let inverse=src;for(let i=ops.operations.length-1;i>=0;i--){const o=ops.operations[i];ck("unique_inverse:"+i,inverse.split(o.after).length===2);inverse=inverse.replace(o.after,o.before);}ck("complete_inverse",inverse===old);
 const stripped=src.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ck("no_bare_output_remains",!/(?<![\w.])output\b/.test(stripped));
 ck("no_proof_escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|implemented_by)\b/.test(stripped));
 ck("same_imports",same(src.match(/^import .+$/gm),old.match(/^import .+$/gm)));
 ck("same_namespace_opens",same(src.match(/^open .+$/gm),old.match(/^open .+$/gm)));
 ck("same_resource_and_elaboration_options",same(src.match(/^set_option .+$/gm),old.match(/^set_option .+$/gm))&&!/set_option\s+linter\./.test(src));
 const tt={...types,source:oldtypes.source,audit:oldtypes.audit};ck("all_public_type_metadata_unchanged",same(tt,oldtypes));
 const endpoint=types.endpoint.split(".").at(-1),marker="theorem "+endpoint,oi=old.indexOf(marker),ni=src.indexOf(marker);
 ck("entire_public_endpoint_suffix_unchanged",oi>=0&&ni>=0&&src.slice(ni)===old.slice(oi));
 ck("complete_original17_14_five",types.original_binders===17&&types.original_premises===14&&types.conclusion_implications===5&&scope.new_public_premises===0);
 ck("explicit_U19_nine_obligation_retained",src.includes("have hNineImpossible : x = 9 → False")&&src.includes("have hw18 : w = 18"));
 const parse=s=>{const m=[...s.matchAll(/^(?:private )?(?:theorem|def) (\w+)/gm)];return Object.fromEntries(m.map((r,i)=>[r[1],s.slice(r.index,i+1<m.length?m[i+1].index:s.length)]));};
 const before=parse(old),after=parse(src);ck("same_44_declarations",Object.keys(after).length===44&&same(Object.keys(before),Object.keys(after)));
 for(const[name,body]of Object.entries(after)){let inv=body;for(const o of ops.operations.filter(o=>o.declaration===name).slice().reverse())inv=inv.replace(o.after,o.before);ck("whole_declaration_inverse:"+name,inv===before[name]);}
 const headers=J("DECLARATION_HEADERS.json"),oldheaders=J("original/DECLARATION_HEADERS.json");ck("43_theorems_one_definition",headers.theorem_count===43&&headers.definition_count===1&&headers.headers.length===44);
 for(let i=0;i<headers.headers.length;i++){const h=headers.headers[i],oh=oldheaders.headers[i],expected=h.name==="growth_identity"?oh.header.replace("output q i","DecimalDigits.output q i"):oh.header,at=src.indexOf(h.header);ck("current_header:"+h.name,h.header===expected&&at>=0&&same(fp(h.header),h.identity)&&H.utf8(src.slice(0,at)).length===h.utf8_start);}
 const copies=J("CURRENT_COPY_BINDINGS.json"),oldcopies=J("original/EXACT_COPIES.json");
 ck("33_exact_two_qualified_copies",copies.count===35&&copies.exact_copies===33&&copies.qualified_copies===2&&copies.copies.length===35);
 const theorems=s=>{const m=[...s.matchAll(/^(?:private )?theorem (\w+)/gm)],o={};m.forEach((x,i)=>{const end=i+1<m.length?m[i+1].index:s.indexOf("\n#print axioms",x.index);o[x[1]]=s.slice(x.index,end);});return o;};
 const now=theorems(src);
 for(const c of copies.copies){const provider=files[c.provider_file],original=theorems(provider)[c.name],record=oldcopies.copies.find(r=>r.name===c.name),actual=now[c.name];let expected=original;if(c.name==="growth_identity")expected=expected.replace("output q i","DecimalDigits.output q i");if(c.name==="matched_e_step")expected=expected.replace("output e i","DecimalDigits.output e i");const at=src.indexOf(actual);
 ck("copy_provider:"+c.name,same(fp(provider),c.provider_identity)&&same(fp(original),record.identity)&&same(c.original_base_record,record));
 ck("current_copy_inverse:"+c.name,actual===expected&&same(fp(actual),c.current_copy_identity)&&c.private_copy_is_new_proof_text===true);
 ck("current_copy_offsets:"+c.name,at>=0&&H.utf8(src.slice(0,at)).length===c.current_start_utf8&&H.utf8(src.slice(0,at+actual.length)).length===c.current_end_utf8);
 }
 const baseRoot=base.root,baseCommit=base.commit,baseReceipt=J("authority/BASE_SOURCE_READBACK.json");
 ck("complete_external_base_identity",baseCommit==="b0e20479ca9afa1836300287753c77c1e96da9a9"&&base.rows.length===162&&base.packet_tree==="c86c2587b6b4cf72cc3c5a1f062e40e20651704b");
 ck("complete_base_readback_join",baseReceipt.candidate.commit===baseCommit&&baseReceipt.current_files===162&&baseReceipt.coverage.total===162);
 const oldSourceName=oldtypes.source.file;
 for(const[local,p]of [["original/Source.lean.txt",oldSourceName],["original/FullTypeAudit.lean.txt","FullTypeAudit.lean.txt"],...["PUBLIC_TYPES.json","EXACT_COPIES.json","DECLARATION_HEADERS.json","EXACT_SOURCE_CLOSURE.json","SOURCE_COMPOSITION.json","AUTHOR_DATA_CHECKS.json","API_BINDINGS.json"].map(p=>["original/"+p,p])]){const r=basemap.get(p);ck("exact_base_body:"+local,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(files[local])[k]===r[k]));}
 const graph=J("CURRENT_DEPENDENCY_GRAPH.json"),oldgraph=J("original/EXACT_SOURCE_CLOSURE.json");ck("entire_graph_unchanged",same(graph.graph,oldgraph.graph)&&same(graph.topological_order,oldgraph.topological_order));
 ck("graph_counts_60_97_5",graph.graph.length===60&&graph.graph.reduce((n,r)=>n+r[1].filter(x=>x.startsWith("P196.")).length,0)===97&&graph.graph.reduce((n,r)=>n+r[1].filter(x=>x.startsWith("Std")).length,0)===5);
 ck("historical54_plus5_boundary",graph.accepted_input_records===54&&graph.historical_pending_dependencies===5&&graph.pending.length===5);
 const checkRef=(name,r)=>{const rel=r.path.slice(baseRoot.length+1),want=basemap.get(rel);ck("external_repository_reference:"+name,r.kind==="repository_file"&&r.repository==="taco-jpg/p196-algorithm"&&r.commit===baseCommit&&r.path.startsWith(baseRoot+"/")&&!!want&&["bytes","sha256","git_blob_sha1","mode"].every(k=>r[k]===want[k]));};
 checkRef("accepted_records",graph.accepted_records_reference);checkRef("base_graph",graph.complete_base_graph_reference);
 for(const p of graph.pending){checkRef(p.module+":source",p.source);checkRef(p.module+":audit",p.audit);ck("pending_not_promoted:"+p.module,p.current_native_admission_bound_here===null);}
 ck("no_changed_target_import",same(graph.graph.at(-1),oldgraph.graph.at(-1))&&graph.current_target.module===types.module&&same(graph.current_target.source,types.source)&&same(graph.current_target.audit,types.audit));
 const basic=files["reference/Basic.lean.txt"],foundation=files["reference/Foundation.lean.txt"];
 const basicRecord=oldgraph.accepted_records.find(r=>r.module==="P196.Actual196NongrowthAdjacency.Basic");
 ck("accepted_Basic_source_exact",fp(basic).sha256===basicRecord.source.sha256&&fp(basic).bytes===basicRecord.source.bytes);
 ck("parent_output_name_shadow",basic.includes("namespace P196.Actual196NongrowthAdjacency")&&basic.includes("def output (x : Nat) (p q : State) : Nat :="));
 ck("qualified_digit_output_definition",foundation.includes("def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10"));
 const refBodies=[["reference/Foundation.lean.txt","prior/prior/reference/Foundation.lean.txt"],["reference/EighteenthSource.lean.txt","prior/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport.lean.txt"],["reference/AcceptedNineCorridor.lean.txt","reference/AcceptedNineCorridor.lean.txt"],["authority/AcceptedNineCorridor_NATIVE_ADMISSION.json","authority/AcceptedNineCorridor_NATIVE_ADMISSION.json"]];
 for(const[p,q]of refBodies){const r=basemap.get(q);ck("reference_exact_base:"+p,!!r&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(files[p])[k]===r[k]));}

 const api=J("CURRENT_API_BINDINGS.json");ck("current_qualified_API",api.qualified_name==="DecimalDigits.output"&&foundation.includes(api.exact_definition)&&same(fp(foundation),Object.fromEntries(["bytes","sha256","git_blob_sha1","mode"].map(k=>[k,api.local_provider[k]]))));
 ck("explicit_parent_API_collision",basic.includes(api.shadowing_parent.exact_header)&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(basic)[k]===api.shadowing_parent[k]));checkRef("unchanged_API_record",api.unchanged_other_apis);
 const projection=J("authority/FirstDepartureFailureProjection.json"),other=J("authority/FirstDepartureOutputReview.json"),finding=J("NAMESPACE_FINDING.json");
 ck("different_module_actual_failure_only",projection.run_id===52032595975&&projection.job_id===160882392092&&projection.actual_native.stages.length===1&&projection.actual_native.stages[0].module!==types.module&&projection.actual_native.stages[0].stage==="compile"&&projection.actual_native.stages[0].returncode===1);
 ck("original_request_counts_preserved",projection.original_request_slots.LOG===1&&projection.original_request_slots.ART===0&&!projection.full_zip_acquired&&!projection.full_zip_crc_validation_claimed);
 ck("failed_recovery_axiom_rejected",projection.accepted_new_endpoints===0&&projection.actual_native.targets.length===0&&projection.proof_status.includes("sorryAx"));
 ck("other_genuine_review_exact",other.status==="PASS_UNCOMPILED"&&other.candidate.commit==="3eace8e1e0403e68addb29a4ec0f254998597f6c"&&other.module!==types.module&&other.source.sha256==="cadd1294c6a1d51d5b18911baee9c065cea16822488aa443b45a24a9f7892795"&&fp(files["authority/FirstDepartureOutputReview.json"]).sha256==="17748b5353d179e3d17cac424483eb84b7b47bc2f446bff9e6360ac6211c9339");
 ck("static_case_finding_not_native_failure",finding.status==="STATIC_ONLY_PREVENTATIVE_CORRECTION"&&finding.case_execution===false&&finding.affected_occurrences===13&&same(finding.changed_declarations,ops.changed_declarations));
 ck("other_review_not_self_approval",finding.related_review.commit==="becef1a0f5c6abc34314e11eb7d59de9f931a165"&&finding.related_review.qualification.includes("not independent approval"));
 const ownership=J("CURRENT_SOURCE_OWNERSHIP.json"),claim=ownership.claim;ck("saved_same_owner_fence2",claim.taskId==="p196-r64-fourteen-three-nine-eighteenth-case-exclusion-source"&&claim.agentNumber===64&&claim.owner==="bowen"&&claim.fence===2&&claim.updatedAt===1798332789547&&claim.expiresAt===1798333689547&&claim.resultEventId===null&&ownership.is_live_lease_assertion===false);
 const claimBase=basemap.get("CURRENT_OWNERSHIP.json");ck("exact_saved_base_ownership",!!claimBase&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(files["CURRENT_SOURCE_OWNERSHIP.json"])[k]===claimBase[k]));
 const fin=J("FINAL_STATUS.json");ck("current_source_uncompiled",scope.status==="SOURCE_ONLY_UNCOMPILED"&&fin.status==="COMPLETE_SOURCE_ONLY_REPAIR_PENDING_GENUINE_REVIEW"&&scope.independent_source_review===null&&scope.native_acceptance===null&&fin.current_independent_source_review===null&&fin.current_native_acceptance===null&&fin.new_object===null);
 ck("zero_author_execution_acquisition_ref",["model_runs","native_runs","project_helper_runs","original_acquisitions","ref_mutations"].every(k=>scope[k]===0)&&fin.actual_case_native_failures===0);
 const smark="theorem "+endpoint,si=src.indexOf(smark)+smark.length,se=src.indexOf(" := by",si),ai=audit.indexOf("example")+7,ae=audit.indexOf(" := by",ai);
 ck("literal_current_source_type",src.slice(si,se)===types.complete_source_type);ck("literal_current_audit_type",audit.slice(ai,ae)===types.complete_literal_audit_type);
 const ps=files["reference/EighteenthSource.lean.txt"],pa=files["reference/EighteenthAudit.lean.txt"],pm="theorem actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_support",pi=ps.indexOf(pm)+pm.length,pai=pa.indexOf("example")+7;
 ck("exact_prior_source_type",ps.slice(pi,ps.indexOf(" := by",pi))===types.prior_complete_source_type);
 ck("exact_prior_audit_type",pa.slice(pai,pa.indexOf(" := by",pai))===types.prior_complete_literal_audit_type);
 ck("full_imported_Eighteenth_contract_retained",same(types.prior_complete_source_type,oldtypes.prior_complete_source_type)&&same(types.prior_complete_literal_audit_type,oldtypes.prior_complete_literal_audit_type)&&src.includes("OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_support"));
 const par=basemap.get("prior/FullTypeAudit.lean.txt");ck("exact_prior_audit_body",!!par&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(pa)[k]===par[k]));
 const bindings=J("BODY_BINDINGS.json"),manifest=J("SOURCE_MANIFEST.json"),recipe=J("AUTHOR_DATA_INPUT_RECIPE.json");
 const names=Object.keys(files).sort(),expectedRows=names.filter(p=>!["BODY_BINDINGS.json","SOURCE_MANIFEST.json","AUTHOR_DATA_CHECKS.json"].includes(p));
 ck("bounded_recipe_exact_complete_inputs",same(recipe.paths,names.filter(p=>p!=="AUTHOR_DATA_CHECKS.json"))&&recipe.execution==="OWN_PURE_DATA_ONLY"&&recipe.no_external_provider_fetch===true);
 ck("binding_exact_path_census",same(bindings.rows.map(r=>r.file),expectedRows));
 for(const r of bindings.rows)ck("current_complete_body:"+r.file,typeof files[r.file]==="string"&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(files[r.file])[k]===r[k]));
 const expectedManifest=names.filter(p=>!["SOURCE_MANIFEST.json","AUTHOR_DATA_CHECKS.json"].includes(p));ck("manifest_exact_bounded_path_census",same(manifest.rows.map(r=>r.file),expectedManifest));
 for(const r of manifest.rows)ck("manifest_complete_body:"+r.file,typeof files[r.file]==="string"&&["bytes","sha256","git_blob_sha1","mode"].every(k=>fp(files[r.file])[k]===r[k]));
 ck("external_base_not_claimed_local",base.qualification.toLowerCase().includes("external")&&graph.qualification.includes("external")&&manifest.excluded_self_referential_report==="AUTHOR_DATA_CHECKS.json"&&bindings.external_base_files===162);
 ck("hash_empty_vector",fp("").sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"&&fp("abc").sha256==="ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
 const initial=J("author_history/INITIAL_AUTHOR_DATA_CHECKS.json"),corrections=J("author_history/DATA_CORRECTIONS.json");ck("initial_three_DATA_findings_retained",initial.check_count===384&&same(initial.failed.map(x=>x.name),["external_repository_reference:unchanged_API_record","full_imported_Eighteenth_contract_retained","external_base_not_claimed_local"])&&same(corrections.failed_checks,initial.failed)&&corrections.source_or_audit_edits===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:1,status:failed.length?"FAIL_AUTHOR_DATA_ONLY":"PASS_AUTHOR_DATA_ONLY_UNCOMPILED",check_count:checks.length,checks,failed,scope:{source_qualifications:13,changed_private_declarations:3,unchanged_audit:true,unchanged_public_contract:true,external_base_files:162,current_text_inputs:names.filter(p=>p!=="AUTHOR_DATA_CHECKS.json").length},qualification:"This checks exact text, inverses, identities, interfaces and graph metadata only. It does not elaborate Lean, evaluate a mathematical model, independently approve the author-owned proof, or claim new native acceptance."};
}
