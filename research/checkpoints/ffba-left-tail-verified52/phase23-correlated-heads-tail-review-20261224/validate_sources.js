function validatePhase23Sources(authorFiles, supportFiles, sha) {
 const checks=[];const check=(name,pass)=>{checks.push({name,passed:!!pass});if(!pass)throw Error(name);};
 const find=(files,p)=>{const f=files.find(x=>x.path===p);if(!f)throw Error("missing "+p);return f;};
 const get=p=>find(authorFiles,p).content;
 const support=p=>find(supportFiles,p).content;
 const manifest=JSON.parse(get("manifest.json")), registry=JSON.parse(get("endpoint_registry.json")).PhaseTwentyThreeCorrelatedHeads;
 const statements=JSON.parse(get("endpoint_statements.json"));
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 for(const f of authorFiles)check("author_file_digest:"+f.path,sha(f.content)===f.sha256&&bytes(f.content)===f.bytes);
 for(const m of manifest.modules){
 const f=find(authorFiles,m.source_path);
 check("module_source_pin:"+m.module,sha(f.content)===m.source_sha256&&bytes(f.content)===m.source_utf8_bytes);
 const imports=f.content.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 check("module_imports:"+m.module,JSON.stringify(imports)===JSON.stringify(m.imports));
 const publicHeaders=Array.from(f.content.matchAll(/^theorem ([A-Za-z0-9_']+)[\s\S]*?:= by/gm),x=>({name:x[1],header:x[0].slice(0,-" := by".length)}));
 const names=publicHeaders.map(x=>"UniformCapLeftTailDynamics."+x.name);
 check("module_endpoint_projection:"+m.module,JSON.stringify(names)===JSON.stringify(m.endpoints));
 for(const h of publicHeaders){
 const full="UniformCapLeftTailDynamics."+h.name;
 check("exact_public_statement:"+full,statements[full]===h.header);
 check("exact_registry_module:"+full,registry.endpoint_modules[full]===m.module);
 check("axiom_print:"+full,f.content.includes("#print axioms "+h.name+"\n"));
 }
 check("no_sorry_axiom_native_tactic:"+m.module,!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\b|\bconv_lhs\b|\bby_contra\b/m.test(f.content));
 }
 check("counts_and_outside_scope",manifest.module_count===2&&manifest.endpoint_count===3&&manifest.outside_completion28===true);
 check("registry_modules",JSON.stringify(registry.modules)===JSON.stringify(manifest.modules.map(x=>x.module)));
 check("registry_endpoints",JSON.stringify(registry.endpoints)===JSON.stringify(manifest.modules.flatMap(x=>x.endpoints)));
 const selected=new Set(manifest.modules.map(x=>x.module));
 const external=[...manifest.accepted417_direct_dependencies,...manifest.pending_direct_dependencies];
 for(const m of manifest.modules)for(const i of m.imports)check("closed_import:"+i,selected.has(i)||external.some(d=>d.module===i));
 for(const d of external){
 const f=find(supportFiles,d.module.split(".").pop()+".lean");
 check("external_source_pin:"+d.module,sha(f.content)===d.source_sha256);
 }
 const raw=get("RootEightPhaseTwentyThreeHeads.lean"), physical=get("RootEightPhaseTwentyThreeHeadPhysical.lean");
 const state=raw.slice(raw.indexOf("abbrev PhaseTwentyThreeHeadState"),raw.indexOf("\n\n",raw.indexOf("abbrev PhaseTwentyThreeHeadState")));
 const tuples=Array.from(state.matchAll(/\((\d+(?:,\d+){6})\)/g),m=>m[1].split(",").map(Number));
 check("exact_four_seven_tuple_rows",JSON.stringify(tuples)===JSON.stringify(manifest.states));
 check("phase22_actual_definition",support("RootEightPhaseTwentyPrefix.lean").includes("List.zipWith (·+·) (digits D 0++[4+exitCarry D 0])\n    ((4+exitCarry D.reverse 1)::(digits D.reverse 1).reverse)"));
 check("phase24_actual_definition",support("RootEightPhaseTwentyFourPrefix.lean").includes("List.zipWith (·+·) (digits U 0++[2+exitCarry U 0])\n    ((1+exitCarry U.reverse 0)::(digits U.reverse 0).reverse)"));
 check("phase24_current_source",sha(support("RootEightPhaseTwentyFourPhysical.lean"))==="5edc77a1b89b85116195b3f6a1f59332d6ca4dce0d7087ff309778e1894fc987");
 check("accepted_inverse_definition",sha(support("RootEightBackwardArithmetic.lean"))==="c9377790693718ed5a27f0b5b6cd1ef7e1f46d7280ac7f4bb0f8f4640371ff56");
 check("accepted_inverse_alias",support("RootEightPhaseTwentyEightPhysical.lean").includes("macro \"phase30_digit_preimage\" : term =>"));
 check("no_new_inverse_definition",!raw.includes("theorem digit_preimage_pair")&&!raw.includes("macro \"phase30_digit_preimage\""));
 check("single_original_B_witness",(physical.match(/obtain ⟨B,/g)||[]).length===1);
 check("same_Q_later_trace_calls",physical.includes("returning_phase23_twenty_seven_prefix Q h (Q 23) rfl")&&physical.includes("returning_phase27_thirty_one_prefix Q h (Q 27) rfl")&&physical.includes("returning_phase31_thirty_eight_trace Q h"));
 check("same_Q_phase29_exclusion",physical.includes("phase29_nine_head_excluded Q h27 hs31"));
 return {schema:"p196-phase23-independent-source-data-validation/v1",status:"PASS",execution_context:"CLOUD_V8_TEXT_ONLY",checks,check_count:checks.length,modules:2,endpoints:3,numeric_enumeration_executed:false,compiler_calls:0,checker_calls:0,accepted_replays:0,full_intake_calls:0,object_byte_reads:0,artifact_downloads:0};
}
