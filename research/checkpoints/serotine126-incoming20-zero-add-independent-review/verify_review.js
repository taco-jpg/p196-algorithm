function verifyIncomingZeroAdd(input) {
 const {source,baseline,audit,baselineAudit,prior,delta,pin}=input;
 const checks=[];
 function check(name,pass,evidence){checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});}
 function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
 function occurrences(s,sub){let n=0,at=0;while((at=s.indexOf(sub,at))>=0){n++;at+=sub.length;}return n;}
 const sp=pin(source),bp=pin(baseline),ap=pin(audit),patch=delta.exact_patch;
 check("current_source_exact_author_identity",sp.bytes===171309&&sp.sha256==="ceecf5f383aeb83f312121fe59dd7aed199f1b85eb3eff26c86034ccc2d7f99e"&&sp.git_blob_sha1==="e57e70bbcaec18e2b228b9ef11d8c20b69864847");
 check("baseline_source_exact_prior_review_identity",bp.bytes===prior.source.bytes&&bp.sha256===prior.source.sha256&&bp.git_blob_sha1===prior.source.git_blob_sha1);
 check("current_audit_exact_prior_review_identity",ap.bytes===prior.audit.bytes&&ap.sha256===prior.audit.sha256&&ap.git_blob_sha1===prior.audit.git_blob_sha1);
 check("whole_audit_unchanged",audit===baselineAudit);
 check("prior_schema_status_origin",prior.schema==="p196-independent-source-api-review-v1"&&prior.status==="SOURCE_API_PASS_NATIVE_PENDING"&&prior.reviewed_commit==="d940dc7c5c6dc862efca64196a1523db359c00ff");
 check("prior_review_no_native_or_blocker",prior.native_acceptance===false&&prior.checks_failed===0&&prior.blockers.length===0);
 check("single_exact_39_byte_insertion",sp.bytes-bp.bytes===39&&patch.after==="    simp only [Nat.zero_add] at hSout7\n"+patch.before);
 check("unique_before_after_patch",occurrences(baseline,patch.before)===1&&occurrences(source,patch.after)===1);
 check("whole_source_forward",baseline.replace(patch.before,patch.after)===source);
 check("whole_source_inverse",source.replace(patch.after,patch.before)===baseline);
 check("exact_author_delta_baseline",delta.baseline.commit===prior.reviewed_commit&&delta.baseline.path===prior.source.path&&delta.baseline.sha256===bp.sha256&&delta.baseline.git_blob===bp.git_blob_sha1);
 check("exact_author_current_source_audit",delta.source.sha256===sp.sha256&&delta.source.git_blob===sp.git_blob_sha1&&delta.audit.sha256===ap.sha256&&delta.audit.git_blob===ap.git_blob_sha1);
 const markers=/^(private )?theorem ([A-Za-z0-9_]+)\b/gm;
 function declarations(s){const ms=[...s.matchAll(markers)];return ms.map((m,i)=>({name:m[2],private:!!m[1],start:m.index,end:ms[i+1]?.index??s.length,block:s.slice(m.index,ms[i+1]?.index??s.length),rawType:s.slice(m.index+m[0].length,s.indexOf(":=",m.index+m[0].length))}));}
 const old=declarations(baseline),now=declarations(source),oldMap=Object.fromEntries(old.map(x=>[x.name,x])),nowMap=Object.fromEntries(now.map(x=>[x.name,x]));
 check("same_complete_125_declaration_inventory",old.length===125&&now.length===125&&equal(old.map(x=>[x.name,x.private]),now.map(x=>[x.name,x.private])));
 const changed=now.filter(x=>x.block!==oldMap[x.name].block);
 check("only_one_changed_private_proof",changed.length===1&&changed[0].private&&changed[0].name==="four_step_head749_nine_nine_uniform_tenth_profile_of_rows");
 check("changed_private_full_type_unchanged",changed.length===1&&changed[0].rawType===oldMap[changed[0].name].rawType);
 check("other_104_private_blocks_exact",now.filter(x=>x.private&&x.name!=="four_step_head749_nine_nine_uniform_tenth_profile_of_rows").length===104&&now.filter(x=>x.private&&x.name!=="four_step_head749_nine_nine_uniform_tenth_profile_of_rows").every(x=>x.block===oldMap[x.name].block));
 const oldHeader=baseline.slice(0,old[0].start),newHeader=source.slice(0,now[0].start);
 check("all_import_open_namespace_option_header_exact",oldHeader===newHeader);
 check("source_options_and_caps_unchanged",equal([...source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 check("source_imports_exact_prior",equal([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),prior.source_imports));
 check("audit_import_exact_same_module",equal([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[prior.module]));
 const sourcePrints=[...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),auditPrints=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 check("source_full_20_axiom_commands_preserved",equal(sourcePrints,prior.source_axiom_commands)&&sourcePrints.length===20);
 check("audit_full_20_axiom_commands_preserved",equal(auditPrints,prior.audit_axiom_commands)&&equal(auditPrints,prior.endpoints)&&auditPrints.length===20);
 check("author_endpoint_order_exact",equal(delta.public_endpoints,prior.endpoints));
 const examples=[...audit.matchAll(/^example\b/gm)],fullPublic={},fullExpanded={},rawPublic={},rawExpanded={},typeChecks=[];
 check("exact_20_complete_examples",examples.length===20&&now.filter(x=>!x.private).length===20);
 for(let i=0;i<prior.endpoints.length;i++){
  const fqn=prior.endpoints[i],name=fqn.slice(prior.module.length+1),d=nowMap[name],o=oldMap[name],e=examples[i];
  const rawAudit=audit.slice(e.index+e[0].length,audit.indexOf(":=",e.index+e[0].length));
  rawPublic[fqn]=d.rawType;rawExpanded[fqn]=rawAudit;fullPublic[fqn]=d.rawType.trim();fullExpanded[fqn]=rawAudit.trim();
  check("public_body_exact_"+name,d.block===o.block);
  check("complete_public_expanded_and_prior_type_"+name,d.rawType===o.rawType&&fullPublic[fqn]===fullExpanded[fqn]&&fullPublic[fqn]===prior.full_public_types[fqn]&&fullExpanded[fqn]===prior.full_expanded_types[fqn]);
  check("both_raw_type_framings_preserved_"+name,d.rawType===prior.raw_public_types[fqn]&&rawAudit===prior.raw_expanded_types[fqn]);
  typeChecks.push({endpoint:fqn,whole_public_body_equal:d.block===o.block,baseline_raw_equal:d.rawType===o.rawType,source_audit_raw_equal:d.rawType===rawAudit,source_audit_trim_equal:fullPublic[fqn]===fullExpanded[fqn],raw_public:pin(d.rawType),raw_expanded:pin(rawAudit),trimmed:pin(fullPublic[fqn])});
 }
 check("no_new_source_trust_or_option_commands",source.replace(patch.after,patch.before)===baseline);
 const site=source.indexOf(patch.after),local=source.slice(site-220,site+patch.after.length+160);
 check("normalization_is_after_same_row_emission_and_before_original_change",local.includes("rw [← hSVq] at hSout7")&&local.includes("rw [Nat.sub_sub S.1 1 7, hSlow7, hS70] at hSout7")&&local.includes(patch.after));
 check("local_proof_uses_exact_zero_add_only",patch.after.split("\n").filter(x=>x&&!patch.before.includes(x)).join("\n")==="    simp only [Nat.zero_add] at hSout7");
 check("failure_metadata_retains_original_unaccepted_run",delta.measured_failure.commit==="3a7a814acbbe89da245692dd6fa819a117242202"&&delta.measured_failure.run_id===51887589788&&delta.measured_failure.job_id===160421237186&&delta.measured_failure.accepted_modules===0);
 check("source_type_math_scope_unchanged",delta.public_type_changes===0&&delta.public_body_changes===0&&delta.imports_options_changes===0&&delta.full_audit_changes===0&&delta.resource_changes===0);
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,type_checks:typeChecks,declaration_comparison:now.map(x=>({name:x.name,private:x.private,equal:x.block===oldMap[x.name].block,before:pin(oldMap[x.name].block),after:pin(x.block)})),patch_site:site,changed_private:changed.map(x=>({name:x.name,type:pin(x.rawType),type_unchanged:x.rawType===oldMap[x.name].rawType})),source_pin:sp,audit_pin:ap,baseline_pin:bp};
}
