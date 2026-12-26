return function validate(input, files, H) {
 const checks=[],eq=(id,a,b)=>checks.push({id,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const yes=(id,x)=>eq(id,!!x,true),raw=p=>{if(typeof files[p]!=="string")throw Error("Missing raw input "+p);return files[p];},json=p=>JSON.parse(raw(p));
 for(const d of input.input_files){const p=H.identity(raw(d.path));for(const k of ["sha256","bytes","git_blob"])eq("identity."+d.path+"."+k,p[k],d[k]);}
 const old=raw("reference/failed_source.lean.txt"),now=raw("ProfileFactoredNumericCorrespondence.lean.txt"),d=json("source_derivation.json");
 eq("derivation.operations",d.operations.length,2);eq("derivation.substitutions",d.operations.reduce((n,o)=>n+o.count,0),2);
 eq("derivation.input",["sha256","bytes","git_blob"].map(k=>H.identity(old)[k]),["sha256","bytes","git_blob"].map(k=>d.input[k]));eq("derivation.output",H.identity(now),d.output);
 let f=old;for(const o of d.operations){eq("forward.count."+o.label,f.split(o.from).length-1,o.count);f=f.split(o.from).join(o.to);}yes("forward.exact",f===now);
 let r=now;for(const o of [...d.operations].reverse()){eq("inverse.count."+o.label,r.split(o.to).length-1,o.count);r=r.split(o.to).join(o.from);}yes("inverse.exact",r===old);
 const stmt=(s,n)=>{const a=s.indexOf("theorem "+n+" "),b=s.indexOf(" := by",a);if(a<0||b<0)throw Error("Missing statement "+n);return s.slice(a,b);};
 const statements=json("unchanged_endpoint_statements.json");eq("statements.count",statements.statements.length,4);
 for(const x of statements.statements){yes("statement.unchanged."+x.name,stmt(old,x.name)===stmt(now,x.name));eq("statement.support."+x.name,x.statement,stmt(now,x.name));eq("statement.pin."+x.name,H.identity(x.statement),x.pin);}
 const decl=json("unchanged_declarations.json");eq("declarations.existing",decl.existing_declarations,22);eq("declarations.unchanged",decl.unchanged_declarations,21);eq("declarations.changed",decl.changed_existing_declarations,["lookup_key_meaning"]);eq("declarations.added",decl.added_private_theorems,["singleton_pair_alias_meaning"]);
 for(const x of decl.declarations)if(x.name!=="lookup_key_meaning")eq("declaration."+x.name,x.current,x.original);
 const marker04='factored_decl_progress "04_before_nativeKey"';yes("later.source.exact",old.slice(old.indexOf(marker04))===now.slice(now.indexOf(marker04)));
 const imports=s=>s.split("\n").filter(x=>x.startsWith("import "));eq("imports.source",imports(now),imports(old));
 const oi=json("reference/original_dependency_inventory.json"),ni=json("dependency_inventory.json");eq("imports.rows",ni.modules.length,87);eq("imports.count",ni.accepted_dependency_modules,87);eq("imports.closure",ni.prospective_total_module_closure,88);
 eq("inventory.source",ni.source_sha256,H.identity(now).sha256);eq("inventory.bytes",ni.source_bytes,H.identity(now).bytes);eq("inventory.direct",ni.direct_p196_imports,oi.direct_p196_imports);eq("inventory.aliases",ni.canonical_path_aliases,oi.canonical_path_aliases);
 const names=new Set(ni.modules.map(x=>x.module));eq("imports.unique",names.size,87);
 ni.modules.forEach((x,i)=>{yes("import.row."+i,JSON.stringify(x)===JSON.stringify(oi.modules[i]));for(const edge of x.direct_p196_imports||[])yes("import.edge."+x.module+"->"+edge,names.has(edge));});
 const ep=json("endpoint_plan.json"),op=json("reference/original_endpoint_plan.json");eq("plan.endpoints",ep.endpoints,op.endpoints);eq("plan.source",ep.source_sha256,H.identity(now).sha256);eq("plan.bytes",ep.source_bytes,H.identity(now).bytes);
 for(const k of ["actual_source_review","actual_compile_receipt","actual_object","actual_official_receipt","actual_imported_audit","actual_independent_acceptance"])eq("plan.future."+k,ep[k],null);
 const markers=s=>[...s.matchAll(/^factored_decl_progress "([^"]+)"$/gm)].map(m=>m[1]),oldMarkers=markers(old),newMarkers=markers(now);
 eq("markers.order",newMarkers,oldMarkers);eq("markers.count",newMarkers.length,24);eq("markers.bytes",H.identity(newMarkers.map(x=>"P196_FACTORED_DECL "+x+"\n").join("")).bytes,1062);
 const pc=json("declaration_progress_contract.json");eq("progress.source",pc.source,H.identity(now));
 for(const k of ["flush_reference","eval_capture_reference","harness_reference","option_reference","command_reference","frontend_reference"])yes("progress.reference."+k,input.history_paths.includes(pc[k]));
 const command=s=>{const a=s.indexOf("set_option stderrAsMessages false"),b=s.indexOf("    stream.flush\n",a)+17;return s.slice(a,b);};yes("progress.command.exact",command(now)===command(old));
 const hs=now.indexOf("private theorem singleton_pair_alias_meaning"),m0=now.indexOf('factored_decl_progress "00_before_Key"'),helper=now.slice(hs,m0);
 yes("helper.before_marker00",hs>=0&&hs<m0);yes("helper.table_free",!/\b(?:IncomingProfile|SourceUnion|Meaning|DFA|Key)\b/.test(helper));yes("helper.private_theorem",helper.startsWith("private theorem "));
 yes("helper.case_split",helper.includes("cases entries with")&&helper.includes("cases rest with")&&helper.includes("cases entry with"));yes("helper.callback",helper.includes("exact single x y rfl"));
 const ts=now.indexOf("theorem lookup_key_meaning "),te=now.indexOf(marker04,ts),theorem=now.slice(ts,te),route=theorem.slice(theorem.indexOf("  | route target letter a b =>"),theorem.indexOf("  | rc i a b =>"));
 yes("route.no_concrete_elimination",!/\b(?:generalize|cases|change)\b/.test(route));yes("route.generic_helper",route.includes("exact singleton_pair_alias_meaning"));
 yes("route.exact_table",route.includes("IncomingProfile.Quotient.Table.targetApplications (target, letter)"));yes("route.exact_callback",route.includes("z target letter out sources h a b).symm"));
 yes("new_fragments.no_holes",!/\b(?:sorry|admit|axiom|native_decide|unsafe|partial)\b/.test(helper+route));
 const apis=json("api_binding.json");for(const a of apis.retained_APIs){yes("api.signature."+a.qualified_name,raw(a.source_path).includes(a.statement+" := by"));eq("api.identity."+a.qualified_name,H.identity(raw(a.source_path)),a.source);}
 eq("limits",json("resource_limits.json").limits,input.expected_limits);
 for(const s of ["set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000","set_option stderrAsMessages false"]){eq("option.new."+s,now.split(s).length-1,1);eq("option.old."+s,old.split(s).length-1,1);}
 const receipt=json("original_failure/compiler_stage_receipt.json"),failure=json("original_failure/root_failure_verification.json"),custody=json("original_failure/custody_manifest.json"),log=raw("original_failure/compiler_stage_log.log");
 eq("failure.source",receipt.source_sha256,H.identity(old).sha256);eq("failure.status",receipt.status,"TIMEOUT");eq("failure.return",receipt.returncode,null);
 eq("failure.log",H.identity(log).sha256,receipt.compiler_log_sha256);eq("failure.receipt",H.identity(raw("original_failure/compiler_stage_receipt.json")).sha256,failure.compile_receipt_sha256);
 eq("failure.time_limit",receipt.timeout_seconds,60);eq("failure.memory_limit",receipt.virtual_memory_limit_bytes,8589934592);
 eq("failure.before_count",Object.keys(receipt.protected_inputs_before).length,2379);eq("failure.after_count",Object.keys(receipt.protected_inputs_after).length,2379);
 yes("failure.protections_equal",JSON.stringify(receipt.protected_inputs_before)===JSON.stringify(receipt.protected_inputs_after));
 for(const k of ["source_commit","run_id","job_id","attempt"])eq("failure.binding."+k,failure[k],custody[k]);
 eq("failure.old_import_compiles",failure.old_import_compiles,0);eq("failure.old_proof_replays",failure.old_proof_replays,0);
 eq("failure.intake_closed",custody.original_intake.original_intake_closed,true);eq("failure.original_log_requests",custody.original_intake.original_log_requests,1);eq("failure.decoder_invocations",custody.original_intake.decoder_invocations,1);eq("failure.artifact_reads",custody.original_intake.original_artifact_reads,0);
 eq("failure.object",custody.new_object_exported,false);eq("failure.report",custody.compiled_only_report_exported,false);
 eq("failure.observed_markers",log.split("\n").filter(x=>x.startsWith("P196_FACTORED_DECL ")),oldMarkers.slice(0,4).map(x=>"P196_FACTORED_DECL "+x));
 yes("failure.marker04_absent",!log.includes("04_before_nativeKey"));yes("failure.bad_alloc",log.includes("std::bad_alloc"));
 return {schema:"p196-factored-lookup-repair-new-metadata-validation-v1",status:checks.every(x=>x.pass)?"PASS_NEW_SOURCE_METADATA_ONLY":"FAILED_NEW_SOURCE_METADATA",checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,records:checks,source_evaluations:0,compiler_calls:0,proof_calls:0,decoder_calls:0,original_acquisitions:0,old_validator_calls:0,resource_behavior:"UNOBSERVED",proof_acceptance:false};
};
