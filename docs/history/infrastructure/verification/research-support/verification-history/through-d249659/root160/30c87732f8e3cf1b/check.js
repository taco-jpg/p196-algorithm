"use strict";
return function review(E) {
 const H=new Function(E.hash_helper)(),I=JSON.parse(E.inputs_raw),packet=JSON.parse(E.packet),C=JSON.parse(E.context_inputs_raw),prior=E.prior_activation;
 const checks=[];const ck=(id,ok,detail)=>checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(s,p)=>eq(H.pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const files={...E.auxiliary_files,"check_inputs.json":E.inputs_raw,"REFERENCE_DISPOSITIONS.selected.json":I.selected_ledger,"reference_rows.append.fragment":I.insertion,"run4-literal-provenance.json":I.custody_index_raw,"guard.reference_contexts.py":I.selected_guard,"workflow.native.yml":I.selected_workflow};
 for(const f of packet.files)ck("complete_candidate:"+f.path,pin(files[f.path],f));
 ck("original_context_inventory",H.pin(E.context_inputs_raw).git_blob==="6e4dbc00c43792b3cc0b200c4b43d08d1edc2765");
 ck("context_packet",H.pin(E.context_packet).git_blob==="9dd5e4e698a60f2f70b8862d7a381adf9dabafcf");
 const O=JSON.parse(I.original_ledger),N=JSON.parse(I.selected_ledger),rec=I.record;
 ck("original_ledger_pin",pin(I.original_ledger,rec.original_ledger));
 ck("selected_ledger_pin",pin(I.selected_ledger,rec.selected_ledger));
 ck("splice_pin",pin(I.insertion,rec.exact_splice.inserted_pin));
 const at=rec.exact_splice.character_offset;
 ck("unique_inserted_fragment",I.selected_ledger.split(I.insertion).length===2);
 ck("whole_forward_splice",I.original_ledger.slice(0,at)+I.insertion+I.original_ledger.slice(at)===I.selected_ledger);
 ck("whole_inverse_splice",I.selected_ledger.slice(0,at)+I.selected_ledger.slice(at+I.insertion.length)===I.original_ledger);
 ck("row_counts",O.references.length===230&&N.references.length===253);
 ck("metadata_keys",eq(Object.keys(O),Object.keys(N)));
 for(const k of Object.keys(O))if(k!=="references")ck("metadata_literal:"+k,eq(O[k],N[k]));
 O.references.forEach((r,i)=>ck("old_row_literal:"+i,eq(r,N.references[i])));
 const add=N.references.slice(O.references.length),key=r=>r.source+"::"+r.initial_reference;
 ck("exact_additions",eq(add,[...I.six_rows,...I.seventeen_rows]));
 ck("unique_added_keys",new Set(add.map(key)).size===23);
 ck("unique_all_ids",new Set(N.references.map(r=>r.id)).size===N.references.length);
 const oldKeys=new Set(O.references.map(key));
 add.forEach(r=>ck("no_old_exact_override:"+r.id,!oldKeys.has(key(r))));
 const aliases=rows=>{const m=new Map();for(const r of rows){m.set(key(r),r);for(const p of ["docs/REFERENCE_AUDIT.md","docs/CHECKPOINTS.md"])m.set(p+"::"+r.initial_reference,r);}return m;};
 const oldAliases=aliases(O.references),newAliases=aliases(N.references);
 ck("old_aliases_whole_preserved",[...oldAliases].every(([k,v])=>eq(v,newAliases.get(k))));
 ck("zero_new_old_central_overlap",add.every(r=>!oldAliases.has("docs/REFERENCE_AUDIT.md::"+r.initial_reference)&&!oldAliases.has("docs/CHECKPOINTS.md::"+r.initial_reference)));
 const dupTokens=[...new Set(add.map(r=>r.initial_reference))].filter(t=>add.filter(r=>r.initial_reference===t).length>1);
 for(const t of dupTokens)ck("new_repeated_alias_same_target:"+JSON.stringify(t),new Set(add.filter(r=>r.initial_reference===t).map(r=>r.resolved_path)).size===1);
 const diag=I.original_failure_log.split("\n").flatMap(s=>{const m=/^(.+):([0-9]+): (missing path|unresolved literal provenance): (.*)$/.exec(s);return m?[{source:m[1],line:Number(m[2]),kind:m[3],token:m[4]}]:[];});
 ck("failure_log_pin",H.pin(I.original_failure_log).git_blob==="d53807944458672c5a6c9600b8f00b8290bbd111");
 ck("failure_count23",diag.length===23&&diag.filter(d=>d.kind==="missing path").length===6&&diag.filter(d=>d.kind==="unresolved literal provenance").length===17);
 ck("failure_totals_literal",I.original_failure_log.includes("6 error(s); 17 unresolved literal path(s)"));
 for(const r of add){
  const ds=diag.filter(d=>d.source===r.source&&d.token===r.initial_reference);
  ck("exact_failure_key:"+r.id,ds.length===1&&ds[0].line===r.initial_audit_line);
  ck("nonblank_explanation:"+r.id,typeof r.explanation==="string"&&r.explanation.length>100);
  ck("bounded_mapping_class:"+r.id,["historical_path_with_canonical_copy","historical_published_payload_retained","historical_branch_identifier"].includes(r.disposition));
  ck("not_broad_exception:"+r.id,r.disposition!=="historical_output_not_committed"&&!r.source.includes("*")&&!r.initial_reference.includes("*"));
 }
 const lines=I.copied_document.split("\n");
 for(const r of I.six_rows){
  ck("copied_document_exact:"+r.id,pin(I.copied_document,r.source_identity));
  ck("copied_line_exact:"+r.id,lines[r.initial_audit_line-1].includes(r.initial_reference));
  ck("relative_target_preserved:"+r.id,r.initial_reference==="../"+r.resolved_path);
  ck("target_body_exact:"+r.id,typeof I.intended_targets[r.resolved_path]?.body==="string"&&pin(I.intended_targets[r.resolved_path].body,r.resolved_identity));
  ck("target_snapshot_exact:"+r.id,r.verified_snapshot===packet.base_snapshot);
  ck("no_proof_promotion:"+r.id,r.proof_status_change==="none");
 }
 const X=I.custody_index;
 ck("index_full_json",eq(JSON.parse(I.custody_index_raw),X));
 ck("index_pin",pin(I.custody_index_raw,rec.new_present_custody_index));
 ck("index_role",X.role==="ORIGINAL_TOKEN_CONTEXT_CUSTODY_ONLY"&&X.qualification.includes("or grant acceptance"));
 ck("all17_contexts",X.contexts.length===17);
 ck("source_inventory_literal",eq(C.source_documents,X.source_documents));
 ck("script_inventory_literal",eq(C.original_scripts,X.original_scripts));
 ck("tool_inventory_literal",eq(C.tools,X.reference_tools));
 const originalBind=new Map(C.bindings.map(c=>[c.id,c]));
 for(const r of I.seventeen_rows){
  const c=X.contexts.find(c=>c.id===r.id),o=originalBind.get(r.id);
  ck("old_context_exists:"+r.id,!!c&&!!o);
  ck("source_token_line_preserved:"+r.id,c.source===o.source&&c.token===o.initial_reference&&c.line===o.initial_audit_line&&c.source_git_blob===o.source_document.git_blob);
  ck("original_line_checkout_preserved:"+r.id,c.original_line===o.original_line&&c.checkout_line===o.checkout_line&&c.checkout_line_number===o.checkout_line_number);
  ck("original_identity_preserved:"+r.id,eq(c.original,o.original));
  const rd={...r},od={...o.proposed_disposition};delete rd.resolved_path;delete od.resolved_path;
  ck("ledger_context_only_path_adaptation:"+r.id,eq(rd,od));
  ck("exact_index_resolution:"+r.id,r.resolved_path===rec.new_present_custody_index.path);
  ck("token_occurs_in_original_line:"+r.id,c.original_line.includes(c.token));
  if(c.original.path){
   ck("script_is_pinned_in_inventory:"+r.id,X.original_scripts.some(s=>s.ref===c.original.commit&&s.path===c.original.path&&s.git_blob===c.original.git_blob&&s.bytes===c.original.bytes&&s.sha256===c.original.sha256));
   ck("checkout_precedes_invocation:"+r.id,c.checkout_line_number<c.line&&c.checkout_line.endsWith(c.original.commit));
   ck("immutable_script_url:"+r.id,c.original.url==="https://github.com/taco-jpg/p196-algorithm/blob/"+c.original.commit+"/"+c.original.path);
  }else{
   ck("branch_declaration_only:"+r.id,c.original.kind==="branch_declaration"&&c.original.branch===c.token&&c.checkout_line===null&&c.original.scope.includes("no current-ref"));
  }
 }
 ck("exact13_ansi_contexts",I.seventeen_rows.filter(r=>r.initial_reference.includes("\u001b")).length===13);
 const native52=X.original_scripts.filter(s=>s.path.includes("native52")&&s.path.endsWith(".py"));
 ck("two_distinct_native52_bodies",native52.length===2&&new Set(native52.map(s=>s.git_blob)).size===2&&new Set(native52.map(s=>s.ref)).size===2);
 const toolPin=p=>X.reference_tools.find(x=>x.path===p);
 ck("checker_complete_unchanged",pin(I.reference_checker,toolPin("tools/check_references.py")));
 ck("support_complete_unchanged",pin(I.reference_support,toolPin("tools/reference_audit_support.py")));
 ck("resolver_exact_source_and_token",I.reference_support.includes('result[f"{row[\'source\']}::{row[\'initial_reference\']}"] = row')&&I.reference_support.includes('(key := f"{former.get(source, source)}::{target}") in dispositions'));
 ck("resolver_present_path_required",I.reference_support.includes('elif disposition.get("resolved_path") and ROOT / disposition["resolved_path"] in known_paths:'));
 ck("resolver_retains_historical_status",I.reference_support.includes('row.update(status="historical-path-mapped"'));
 ck("checker_fails_both_classes",I.reference_checker.includes("return 1 if report['errors'] or report['unresolved_literal_paths'] else 0"));
 const known=new Set([...Object.keys(I.intended_targets),rec.new_present_custody_index.path]);
 function exactMapped(source,token,present){const r=newAliases.get(source+"::"+token);return !!r&&present.has(r.resolved_path);}
 for(const d of diag)ck("model_exact_mapping_present:"+d.source+":"+d.line,exactMapped(d.source,d.token,known));
 const es=I.seventeen_rows.filter(r=>r.initial_reference.includes("\u001b"));
 ck("negative_wrong_source",es.every(r=>!exactMapped("unrelated/"+r.source,r.initial_reference,known)));
 ck("negative_missing_index",es.every(r=>!exactMapped(r.source,r.initial_reference,new Set(Object.keys(I.intended_targets)))));
 ck("negative_changed_token",es.every(r=>!exactMapped(r.source,r.initial_reference+"x",known)));
 const onlyEsc=es.filter(r=>!newAliases.has(r.source+"::"+r.initial_reference.replace(/\u001b/g,"")));
 ck("negative_esc_not_normalized",onlyEsc.length>0&&onlyEsc.every(r=>!exactMapped(r.source,r.initial_reference.replace(/\u001b/g,""),known)));
 const addLine='    "docs/REFERENCE_DISPOSITIONS.json",\n';
 ck("guard_delta_40_bytes",H.pin(I.selected_guard).bytes-H.pin(I.original_guard).bytes===40);
 ck("guard_exact_inverse",I.selected_guard.split(addLine).length===2&&I.selected_guard.replace(addLine,"")===I.original_guard);
 ck("guard_original_pin",H.pin(I.original_guard).git_blob==="2b44087b2b74cee86505cca80771d16870f10a18");
 ck("guard_selected_pin",H.pin(I.selected_guard).git_blob==="bee371cb0b25a6f610386a5ed5f2aecc156b03b5");
 const parseSet=s=>[...s.slice(s.indexOf("MAINTENANCE_INPUT_PATHS ="),s.indexOf("\ndef git(")).matchAll(/"([^"]+)"/g)].map(m=>m[1]);
 const oldSet=parseSet(I.original_guard),newSet=parseSet(I.selected_guard);
 ck("exact_six_maintenance_paths",oldSet.length===5&&newSet.length===6&&eq(newSet,oldSet.concat("docs/REFERENCE_DISPOSITIONS.json")));
 ck("guard_exact_maintenance_set_enforced",I.selected_guard.includes("set(maintenance_files) == MAINTENANCE_INPUT_PATHS"));
 ck("guard_delta_cap_unchanged",I.selected_guard.includes("len(delta) <= 512"));
 ck("guard_modes_and_file_pins_unchanged",I.selected_guard.includes('read_exact_tree_file(root, path, pin)')&&I.selected_guard.includes('pin["mode"] == "100644"'));
 const oldHash=H.pin(I.original_guard).sha256,newHash=H.pin(I.selected_guard).sha256;
 ck("workflow_two_replacements_only",I.original_workflow.split(oldHash).length===3&&I.selected_workflow===I.original_workflow.split(oldHash).join(newHash));
 ck("workflow_whole_inverse",I.selected_workflow.split(newHash).join(oldHash)===I.original_workflow);
 ck("workflow_original_pin",H.pin(I.original_workflow).git_blob==="55f290716128e33aeeb26613d83e5c1fc0222cc1");
 ck("workflow_selected_pin",H.pin(I.selected_workflow).git_blob==="74170d9ed4f1e950df9b641bccc984555ebfc7a8");
 const boots=[...I.selected_workflow.matchAll(/"(native_common\.py|guard\.py|maintenance\.py|run_native\.py)":"([0-9a-f]{64})"/g)];
 ck("all_six_bootstrap_checks_present",boots.length===6);
 for(let n=0;n<boots.length;n++){
  const [,name,digest]=boots[n],path=prior.packet+"/"+name;
  const expected=name==="guard.py"?newHash:prior.reviewed_files[path]?.sha256;
  ck("bootstrap_exact_identity:"+n+":"+name,digest===expected);
 }
 ck("prior_common_pin",pin(E.prior_common,prior.reviewed_files[prior.packet+"/native_common.py"]));
 ck("depths_literal",I.selected_workflow.includes("fetch-depth: 8")&&I.selected_workflow.includes("fetch-depth: 1")&&I.selected_workflow.match(/fetch-depth:/g).length===2);
 ck("workflow_required_maintenance_literal",I.selected_workflow.includes("needs.maintenance.result == 'success'")&&I.selected_workflow.includes("needs.maintenance.outputs.native_ready == 'true'"));
 ck("historical_workflow_distinct",X.source_documents.find(s=>s.path.endsWith("/workflow.yml.txt")).git_blob==="a453147729cea7cc3e27356375a285218b20720c");
 ck("component_not_activation",packet.status==="COMPLETE_PROPOSED_COMPONENTS_NOT_ACTIVATED"&&packet.ref_actions===0&&packet.native_actions===0);
 ck("generated_original_custody_pending",packet.generated_output_recovery.startsWith("PENDING"));
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196.reference-context-components.independent-result.v1",status:failed.length?"FINDINGS":"PASS_COMPONENT_REVIEW_PENDING_TREE_AND_RUNTIME",passed:checks.length-failed.length,failed:failed.length,checks,limitations:["This is an exact fixed-component review, not an activation-tree or full maintenance execution result.","Historical complete-script/log custody is reused from the explicit prior context packet; no old script execution or native acceptance is inferred.","No Python, artifact acquisition, generated-file synthesis, provider replay, branch update, or CI invocation was performed.","The final successor must pin the selected ledger as the sixth maintenance file, materialize the exact context index, preserve all original generated bytes, and undergo whole-tree/parent/activation binding and mandatory maintenance."]};
};
