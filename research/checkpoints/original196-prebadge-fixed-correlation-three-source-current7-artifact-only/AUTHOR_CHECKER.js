function checkPrebadgeCurrentCore(input,H) {
 const {basis,controller,catalog:C,providers:P,manifest:M,delta,graph,budget,renderer,workflow,action,launcher,core_helper,physical_helper}=input,checks=[],failures=[];
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 function ck(label,ok){checks.push({label,pass:ok===true});if(ok!==true)failures.push(label);}
 const split=s=>{const ms=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],o={};for(let i=0;i<ms.length;i++){let end=ms[i+1]?.index??s.indexOf("\nif __name__",ms[i].index);if(end<0)end=s.length;o[ms[i][1]]=s.slice(ms[i].index,end);}return o;};
 const oldF=split(basis),newF=split(controller),changed=new Set(["validate_legacy_copy_catalog","hydrate_providers","preflight","await_root_bindings","root_file_creation_authority","upload_package","preserve_initial_context"]);
 ck("original64 and current66 functions",Object.keys(oldF).length===64&&Object.keys(newF).length===66);
 for(const name of Object.keys(oldF))ck("function "+name,changed.has(name)?newF[name]!==oldF[name]:newF[name]===oldF[name]);
 ck("exact new original Core helper insertion",newF.validate_literal_core_original_pass===core_helper);
 ck("exact new physical Core helper insertion",newF.validate_literal_core_physical_copy===physical_helper);
 let pos=0,forward="";for(const s of delta.spans){ck("literal delta old span "+s.name,basis.slice(s.start,s.start+s.before.length)===s.before&&s.start>=pos);forward+=basis.slice(pos,s.start)+s.after;pos=s.start+s.before.length;}forward+=basis.slice(pos);
 ck("all forward spans",forward===controller&&eq(H(basis),delta.basis)&&eq(H(controller),delta.target));
 let np=0,op=0,inverse="";for(const s of delta.spans){const at=s.start+np-op;ck("literal delta new span "+s.name,controller.slice(at,at+s.after.length)===s.after);inverse+=controller.slice(np,at)+s.before;np=at+s.after.length;op=s.start+s.before.length;}inverse+=controller.slice(np);ck("all inverse spans",inverse===basis);
 ck("current live owner8297535583",M.owner_anchor===8297535583&&/^OWNER_ANCHOR = 8297535583$/m.test(controller));
 ck("exact three frozen data inputs",eq(H(input.catalog_text),M.source_catalog)&&eq(H(input.provider_text),M.provider_catalog)&&eq(H(controller),M.controller_identity));
 ck("static launcher literal",launcher===input.basis_launcher&&eq(H(launcher),M.launcher_identity));
 ck("static action and workflow identities",eq(H(action),M.action_identity)&&eq(H(workflow),M.workflow_identity));
 ck("activation exact new path",M.activation_policy.sole_added_activation_file===M.prefix+"/ACTIVATE.json"&&workflow.includes(M.activation_policy.sole_added_activation_file));
 ck("source/provider/audit vector",C.sources.length===3&&P.count===7&&P.accepted_pairs.length===6&&P.compiled_proof_providers.length===1&&eq(C.audit_vector,[17,11,9]));
 ck("no current continuation admission",eq(M.unentered_original_admissions,[])&&M.root_binding_details.source_binding_count===3&&M.root_binding_details.source_binding_exact_field_count===31&&M.root_binding_details.admission_exact_keys.length===7);
 ck("real Python admission cardinality3",newF.root_file_creation_authority.includes("if len(ids) > 3 or len(ids) != len(set(ids)) or any(source not in TARGET_SOURCES for source in ids):"));
 ck("live wait requires exact seven copies",newF.await_root_bindings.includes("len(INITIAL_PROVIDER_MODULES) != 7"));
 ck("both preflight and hydration validate Core proof and physical identity",["preflight","hydrate_providers"].every(n=>newF[n].includes("validate_literal_core_original_pass(available)")&&newF[n].includes("validate_literal_core_physical_copy(original_core)")));
 ck("preflight adds the accepted Core before selected import checks",newF.preflight.indexOf('available.add(CORE_PROVIDER_SPEC["module"])')<newF.preflight.indexOf("seen_modules, seen_sources"));
 ck("legacy ordered canonical indices literal",eq(P.accepted_pairs.map(x=>x.canonical_provider_index),[1,2,3,5,6,7]));
 ck("DFA portability selection uses canonical index not current offset",newF.validate_legacy_copy_catalog.includes('for provider in (p for p in PROVIDER_SPECS if p["canonical_provider_index"] >= 7):')&&newF.validate_legacy_copy_catalog.includes('matches = [r for r in portability["rows"] if r["module"] == provider["module"]]')&&!newF.validate_legacy_copy_catalog.includes("zip(PROVIDER_SPECS[6:]"));
 const allProviders=[...P.accepted_pairs,...P.compiled_proof_providers],available=new Set(),edges=[];
 for(const p of allProviders){ck("unique provider "+p.module,!available.has(p.module));for(const dep of p.imports){ck("copied dependency "+p.module+" <- "+dep,dep==="Std"||available.has(dep));if(dep.startsWith("P196."))edges.push({module:p.module,dependency:dep});}available.add(p.module);}
 ck("exact provider edges and topology",eq(edges,P.project_edges)&&edges.length===7&&eq([...available],P.topological_order)&&P.required_union===7&&P.unused_providers===0);
 const specMatch=controller.match(/^TARGET_SPECS = json.loads\(r'''([\s\S]*?)'''\)/m),spec=JSON.parse(specMatch[1]);
 const protectedIds=new Set([...M.excluded_prior_source_ids,...M.never_enter_source_ids,...M.legacy_unknown_source_ids,...allProviders.map(p=>p.source.git_blob)]);
 const targetIds=[],selectedEdges=[],audits=[];
 for(let i=0;i<C.sources.length;i++){const t=C.sources[i],s=spec[i],prefix="target"+(i+1)+" ";
 ck(prefix+"full Lean identity",eq(H(t.full_source_utf8),t.source_identity));
 ck(prefix+"literal source specification",eq(s,{module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor}));
 ck(prefix+"fresh exact metadata",t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1);
 ck(prefix+"full path/import/source guards",t.relative_source===t.module.replaceAll(".","/")+".lean"&&eq([...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports)&&t.imports.every(x=>!x.startsWith("P196.")||available.has(x)));
 ck(prefix+"no provider shadow or consumed original",!available.has(t.module)&&!protectedIds.has(t.source_identity.git_blob)&&!targetIds.includes(t.source_identity.git_blob));
 const ds=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
 ck(prefix+"actual grouped directives exclude trailing LF",eq(ds,t.literal_audit_directives)&&ds.every(x=>!x.includes("\n")));
 ck(prefix+"complete audit directives and ordered bindings",eq(t.audit_bindings.map(x=>x.source_directive),ds)&&eq(t.audit_bindings.map(x=>x.user_qualified_name),t.exact_ordered_audit_names)&&eq(t.audit_bindings.map(x=>x.qualified_name),t.exact_ordered_imported_audit_names));
 ck(prefix+"exact audit counts and public-only visibility",t.expected_audit_count===s.audits.length&&t.expected_imported_audit_count===s.audits.length&&t.audit_bindings.length===s.audits.length&&t.audit_bindings.every(x=>x.declaration_visibility==="public")&&eq(t.imported_api_bindings,[])&&eq(t.imported_type_check_names,[]));
 const lines=["import "+t.module,""];for(const b of t.audit_bindings){ck(prefix+"exact public audit identifier "+b.qualified_name,/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/.test(b.user_qualified_name)&&b.qualified_name===b.user_qualified_name);lines.push("#print axioms "+b.user_qualified_name,"");}
 const audit=lines.join("\n");ck(prefix+"actual inherited audit builder complete text",audit===t.imported_audit_source_utf8&&eq(H(audit),t.imported_audit_source_identity));
 ck(prefix+"source scanner unchanged accepts exact bytes",!(/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8))&&!(/^\s*#(?:eval|reduce|check)\b/m.test(t.full_source_utf8)));
 for(let j=0;j<i;j++){const parent=C.sources[j];if(t.imports.includes(parent.module))selectedEdges.push({consumer_index:i+1,provider_index:j+1,module:parent.module,source:parent.source_identity,required_status:"REQUIRE_FULL_PASS"});}
 available.add(t.module);targetIds.push(t.source_identity.git_blob);audits.push(...s.audits);
 }
 ck("exact selected edges2<-1 and3<-2",eq(C.selected_target_dependencies,selectedEdges)&&eq(selectedEdges.map(x=>[x.consumer_index,x.provider_index]),[[2,1],[3,2]]));
 ck("all37 ordered reports",audits.length===37&&eq(C.ordered_inline_audits,audits)&&eq(C.ordered_imported_audits,audits));
 ck("exact seven copied required union",graph.closures.every(g=>g.copied_modules.length===7)&&graph.copied_count===7&&graph.selected_count===3);
 for(const name of ["CORE_PROVIDER_SPEC","CORE_EVIDENCE_PINS","CORE_PHYSICAL_PINS"])ck("one complete global assignment "+name,(controller.match(new RegExp("^"+name+" = ","gm"))||[]).length===1);
 ck("new helper imports already bound",["json","base64","re"].every(n=>new RegExp("^import "+n+"$","m").test(controller)));
 ck("new helper only existing runtime functions",["checked","pinned_json"].every(n=>Object.hasOwn(newF,n)));
 ck("old historical helper bodies literal",["validate_mod11_original_pass","validate_history_original_pass","validate_d434_original_pass"].every(n=>newF[n]===oldF[n]));
 const constants=["MOD11_ORIGINAL_PROVIDER_SPECS","MOD11_ORIGINAL_COPY_AUTHORITIES","MOD11_PROVIDER_SPEC","MOD11_COPY_POLICY_PIN","MOD11_COPY_POLICY","HISTORY_PROVIDER_SPEC","HISTORY_EVIDENCE_PINS","D434_PROVIDER_SPEC","D434_COPY_POLICY"];
 for(const n of constants){const re=new RegExp("^"+n+" = json.loads\\(r'''([\\s\\S]*?)'''\\)","m");ck("literal historical data "+n,basis.match(re)?.[0]===controller.match(re)?.[0]&&!!basis.match(re));}
 ck("unchanged runtime and limits",eq(M.runtime,input.basis_manifest.runtime)&&eq(M.checker,input.basis_manifest.checker)&&eq(M.limits,input.basis_manifest.limits)&&eq(M.allowed_axioms,input.basis_manifest.allowed_axioms));
 ck("original finite deadline body literal",newF.configure_deadline===oldF.configure_deadline&&budget.maximum_target_reserve_seconds===5260&&budget.final_preservation_reserve_seconds===1010&&budget.entry_cutoff_seconds_after_actual_job_start===13530);
 ck("finite graph cases complete",budget.outcome_masks.length===8&&budget.stage_patterns.length===64&&budget.cutoff_prefixes.length===4);
 ck("finite GET/artifact/native counts",budget.immutable_GETs.total===29&&budget.normal_all_PASS_GETs===58&&budget.conservative_all_entered_GETs===152&&budget.maximum_project_processes===9&&budget.artifacts.controller_maximum===9&&budget.artifacts.total_maximum===10);
 ck("unchanged process/request/artifact bounds",budget.limits.request_cap===750&&budget.limits.entry_request_reserve===150&&budget.limits.artifact_controller_cap===15&&budget.limits.artifact_total_cap===16&&budget.transport_payloads.conservative_largest_copied_payload_base64_JSON_response_bytes<8388608);
 return{schema:"PREBADGE_CURRENT7_EXACT_ASSEMBLY_CHECKS_V1",qualification:"Pure JS direct identity, graph, exact Python predicate and builder translations. Python/native execution not performed.",check_count:checks.length,failures,checks};
}
