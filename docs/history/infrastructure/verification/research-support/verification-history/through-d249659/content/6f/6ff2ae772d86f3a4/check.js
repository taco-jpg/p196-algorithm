"use strict";
return function run(I,H){
 const checks=[];function ck(name,pass){checks.push({name,pass:!!pass});}function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 const old=JSON.parse(I.original_ledger),selected=JSON.parse(I.selected_ledger),R=I.record;
 ck("old_whole_identity",eq(H.pin(I.original_ledger),R.original_ledger));
 ck("selected_whole_identity",eq(H.pin(I.selected_ledger),R.selected_ledger));
 ck("exact_splice_forward",I.selected_ledger===I.original_ledger.slice(0,R.exact_splice.character_offset)+I.insertion+I.original_ledger.slice(R.exact_splice.character_offset));
 ck("exact_splice_inverse",I.selected_ledger.slice(0,R.exact_splice.character_offset)+I.selected_ledger.slice(R.exact_splice.character_offset+I.insertion.length)===I.original_ledger);
 ck("insertion_identity",eq(H.pin(I.insertion),R.exact_splice.inserted_pin));
 ck("counts",old.references.length===230&&selected.references.length===253);
 for(let n=0;n<230;n++)ck("literal_original_reference:"+n,eq(old.references[n],selected.references[n]));
 for(const key of Object.keys(old))if(key!=="references")ck("literal_original_metadata:"+key,eq(old[key],selected[key]));
 const additions=selected.references.slice(230),all=[...I.six_rows,...I.seventeen_rows];
 ck("exact23_append",eq(additions,all)&&additions.length===23);
 ck("six_and_seventeen",I.six_rows.length===6&&I.seventeen_rows.length===17);
 const key=x=>x.source+"::"+x.initial_reference;
 ck("no_override_existing_key",additions.every(x=>!old.references.some(y=>key(y)===key(x))));
 ck("unique_new_keys",new Set(additions.map(key)).size===23);
 ck("unique_new_ids",new Set(selected.references.map(x=>x.id)).size===selected.references.length);
 const diagnostics=[...I.original_failure_log.matchAll(/^(.+):(\d+): (missing path|unresolved literal provenance): (.*)$/gm)].map(m=>({source:m[1],line:+m[2],kind:m[3],target:m[4]}));
 ck("actual23_diagnostics",diagnostics.length===23&&diagnostics.filter(x=>x.kind==="missing path").length===6&&diagnostics.filter(x=>x.kind==="unresolved literal provenance").length===17);
 for(const x of additions){
  const d=diagnostics.find(d=>d.source===x.source&&d.target===x.initial_reference);
  ck("exact_actual_diagnostic:"+x.id,!!d&&d.line===x.initial_audit_line);
  ck("bounded_disposition:"+x.id,["historical_path_with_canonical_copy","historical_published_payload_retained","historical_branch_identifier"].includes(x.disposition));
  ck("present_intended_resolution:"+x.id,!!I.intended_targets[x.resolved_path]||x.resolved_path===R.new_present_custody_index.path);
 }
 const lines=I.copied_document.split("\n");
 for(const x of I.six_rows){
  ck("copied_source_identity:"+x.id,eq(H.pin(I.copied_document),x.source_identity));
  ck("exact_original_line_target:"+x.id,lines[x.initial_audit_line-1].includes(x.initial_reference));
  const raw=I.intended_targets[x.resolved_path].body,pin=H.pin(raw);
  ck("whole_current_target:"+x.id,eq(pin,x.resolved_identity));
  ck("original_relative_context:"+x.id,x.initial_reference==="../"+x.resolved_path&&x.verified_snapshot===R.base_snapshot);
 }
 ck("exact_custody_index",eq(H.pin(I.custody_index_raw),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,R.new_present_custody_index[k]]))));
 ck("custody_json_exact",eq(JSON.parse(I.custody_index_raw),I.custody_index));
 ck("seventeen_full_contexts",I.custody_index.contexts.length===17);
 for(const x of I.seventeen_rows){
  const c=I.custody_index.contexts.find(c=>c.id===x.id);
  ck("exact_original_literal_context:"+x.id,!!c&&c.source===x.source&&c.line===x.initial_audit_line&&c.token===x.initial_reference&&c.source_git_blob===x.source_document_git_blob_sha1);
  ck("same_present_custody_target:"+x.id,x.resolved_path===R.new_present_custody_index.path);
  if(c&&c.original&&typeof c.original.path==="string")ck("exact_original_script_version:"+x.id,c.original.commit===x.reviewed_commit&&c.original.git_blob===x.source_git_blob_sha1&&c.original.sha256===x.source_sha256&&c.original.bytes===x.source_bytes);
 }
 ck("retain13_ansi_tokens",I.seventeen_rows.filter(x=>x.initial_reference.includes("\u001b")).length===13);
 const withEsc=I.seventeen_rows.find(x=>x.initial_reference.includes("\u001b"));
 ck("negative_stripped_esc_does_not_match",!additions.some(x=>x.source===withEsc.source&&x.initial_reference===withEsc.initial_reference.replace(/\u001b/g,"")));
 ck("negative_wrong_source_does_not_match",!additions.some(x=>x.source==="other/"+withEsc.source&&x.initial_reference===withEsc.initial_reference));
 const native52=I.custody_index.contexts.filter(x=>x.original&&typeof x.original.path==="string"&&x.original.path.includes("native52")&&x.original.path.endsWith(".py")).map(x=>x.original.git_blob);
 ck("two_native52_original_bodies",new Set(native52).size===2);
 const addLine='    "docs/REFERENCE_DISPOSITIONS.json",\n';
 ck("guard40byte_only_inverse",I.selected_guard.split(addLine).length===2&&I.selected_guard.replace(addLine,"")===I.original_guard&&H.pin(addLine).bytes===40);
 const oldHash=H.pin(I.original_guard).sha256,newHash=H.pin(I.selected_guard).sha256;
 ck("exact2_bootstrap_changes",I.original_workflow.split(oldHash).length===3&&I.selected_workflow===I.original_workflow.split(oldHash).join(newHash));
 ck("workflow_inverse_exact",I.selected_workflow.split(newHash).join(oldHash)===I.original_workflow);
 ck("original_native_actions_literal",I.selected_workflow.replaceAll(newHash,oldHash)===I.original_workflow);
 ck("unchanged_resolver_exact_key",I.reference_support.includes('result[f"{row[\'source\']}::{row[\'initial_reference\']}"] = row'));
 ck("unchanged_resolver_requires_present_path",I.reference_support.includes('elif disposition.get("resolved_path") and ROOT / disposition["resolved_path"] in known_paths:'));
 ck("unchanged_cli_failure_gate",I.reference_checker.includes("return 1 if report['errors'] or report['unresolved_literal_paths'] else 0"));
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196.run4.reference-context.author-checks.v1",status:failed.length?"FINDINGS":"PASS_DATA_AND_NARROW_GUARD_CHECKS",passed:checks.length-failed.length,failed:failed.length,checks,qualification:["Actual V8 full-body/data/inverse comparisons only. No Python maintenance execution or generated-output reconstruction.","The new custody index is prepared for its exact planned path; current b179 checkout has not been mutated.","All original230 references and metadata are literal. Every actual23 diagnostic receives an exact source-specific mapping.","The original reference checker, support resolver, catalog partition/import rules and native gate engine are unchanged."]};
};