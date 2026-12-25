function validateTerminalSources(files, sha) {
 const checks=[];const check=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
 const get=p=>{const f=files.find(x=>x.path===p);if(!f)throw Error("missing "+p);return f.content;};
 const manifest=JSON.parse(get("manifest.json")),registry=JSON.parse(get("endpoint_registry.json")).PhaseTwentyNineThirtyOneTerminals,statements=JSON.parse(get("endpoint_statements.json")),binding=JSON.parse(get("dependency_bindings.json"));
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 for(const f of files)check("digest:"+f.path,sha(f.content)===f.sha256&&bytes(f.content)===f.bytes);
 const internal=new Set(manifest.modules.map(x=>x.module));
 for(const m of manifest.modules){
 const s=get(m.source_path);
 check("module_pin:"+m.module,sha(s)===m.source_sha256&&bytes(s)===m.source_utf8_bytes);
 check("imports:"+m.module,JSON.stringify(s.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)))===JSON.stringify(m.imports));
 const hs=Array.from(s.matchAll(/^theorem ([A-Za-z0-9_']+)[\s\S]*?:= by/gm),x=>({name:x[1],header:x[0].slice(0,-" := by".length)}));
 check("endpoint_count:"+m.module,hs.length===m.endpoints.length);
 for(const h of hs){
 const full="UniformCapLeftTailDynamics."+h.name;
 check("header:"+full,statements[full]===h.header&&m.endpoints.includes(full)&&registry.endpoint_modules[full]===m.module&&s.includes("#print axioms "+h.name+"\n"));
 }
 check("source_no_prohibited_placeholder:"+m.module,!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*axiom\b|\bconv_lhs\b|\bby_contra\b/m.test(s));
 for(const i of m.imports)check("closed_import:"+i,internal.has(i)||manifest.dependencies.some(d=>d.module===i));
 }
 check("counts",manifest.module_count===2&&manifest.endpoint_count===4&&registry.endpoints.length===4);
 check("outside_frozen28",manifest.outside_completion28===true);
 for(const d of manifest.dependencies)check("dependency_source:"+d.module,sha(get("api_sources/"+d.module.split(".").pop()+".lean"))===d.source_sha256);
 for(const d of binding.api_source_snapshots)check("api_snapshot:"+d.path,sha(get("api_sources/"+d.path))===d.sha256&&bytes(get("api_sources/"+d.path))===d.utf8_bytes);
 check("accepted_private_api_source",sha(get("api_sources/RootEightClosingSixDoubleHighEighth.lean"))===binding.private_api_defining_source_sha256);
 check("existing_inverse_source",sha(get("api_sources/RootEightBackwardArithmetic.lean"))===binding.existing_inverse_source_sha256);
 check("no_new_inverse",!get("RootEightPhaseThirtyOneTerminalEdges.lean").includes("theorem digit_preimage_pair"));
 check("full_phase32_terminal_retained",get("RootEightPhaseThirtyOneTerminalEdges.lean").includes("(hmap : phase32Prefix U=Z++[16])"));
 check("full_phase30_consumed_head_retained",get("RootEightPhaseThirtyOneTerminalEdges.lean").includes("(hmap : phase30Prefix D=6::Z)"));
 check("actual_source_inlet_zero",get("RootEightPhaseThirtyOneTerminalEdges.lean").includes("(hcA : exitCarry A 0=0)")&&get("RootEightPhaseThirtyOneTerminalEdges.lean").includes("(hcA : exitCarry A 0=1)"));
 check("both_full_traces_retained",get("RootEightPhaseThirtyOneTerminal.lean").includes("PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧\n      PhaseThirtyOneThirtyEightTrace Q"));
 return {schema:"p196-terminal-source-metadata-validation/v1",status:"PASS_METADATA_ONLY",execution_context:"CLOUD_V8_TEXT_ONLY",checks,check_count:checks.length,modules:2,endpoints:4,independent_review:"PENDING",proof_acceptance:"PENDING",compiler_calls:0,checker_calls:0,numeric_queries:0,accepted_replays:0,full_intake_calls:0,artifact_downloads:0,object_byte_reads:0};
}
