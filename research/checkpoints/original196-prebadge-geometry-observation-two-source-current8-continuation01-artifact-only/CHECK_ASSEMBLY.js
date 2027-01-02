function checkCurrent8Assembly(i,rawIdentity) {
 const cache=new Map(),H=s=>{if(!cache.has(s))cache.set(s,rawIdentity(s));return cache.get(s);};
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const rows=[],failures=[];const ck=(label,ok)=>{rows.push({label,pass:ok===true});if(ok!==true)failures.push(label);};
 const c=i.controller,b=i.basis,m=i.manifest,p=i.providers,cat=i.catalog,policy=i.policy;
 function raw(name){const re=new RegExp("^"+name+" = json\\.loads\\(r'''([\\s\\S]*?)'''\\)","m"),v=re.exec(c);if(!v)throw Error("missing "+name);return JSON.parse(v[1]);}
 function fn(text,name){const a=new RegExp("^def "+name+"\\(","m").exec(text);if(!a)throw Error(name);const e=text.indexOf("\ndef ",a.index+1);return text.slice(a.index,e<0?text.length:e).trimEnd()+"\n";}
 const actual=Function(i.assembler+";return assembleCurrent8;")()(i.assembly_input);
 ck("complete controller exactly regenerated",actual.text===c);
 ck("all reversible spans exactly regenerated",eq(actual.spans,i.delta.spans));
 let inverse=c;for(const d of i.delta.spans.slice().reverse()){ck("inverse literal "+d.label,inverse.slice(d.at_before_step,d.at_before_step+d.after.length)===d.after);inverse=inverse.slice(0,d.at_before_step)+d.before+inverse.slice(d.at_before_step+d.after.length);}
 ck("inverse full executed current7 body",inverse===b);
 const changed=new Set(Object.keys(i.assembly_input.changed_functions)),oldNames=[...b.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);
 for(const n of oldNames)ck((changed.has(n)?"adapted":"literal")+" body "+n,fn(c,n)===(changed.has(n)?i.assembly_input.changed_functions[n]:fn(b,n)));
 for(const [n,t]of Object.entries(i.assembly_input.process_helpers))ck("immutable process helper "+n,fn(c,n)===t.trimEnd()+"\n");
 for(const [n,t]of [["validate_causal_support_original_pass",i.assembly_input.original_helper],["validate_causal_support_physical_copy",i.assembly_input.physical_helper],["validate_zero_entry_evidence",i.assembly_input.zero_helper]])ck("exact authored helper "+n,fn(c,n)===t.trimEnd()+"\n");
 ck("policy embedded twice byte/value exact",eq(raw("ZERO_ENTRY_POLICY"),policy)&&eq(raw("EXPECTED_ZERO_ENTRY_POLICY"),policy));
 ck("manifest policy literal",eq(m.zero_entry_continuation_policy,policy));
 ck("source catalogue actual immutable identity",eq(H(i.catalog_text),m.source_catalog));
 ck("provider catalogue actual immutable identity",eq(H(i.providers_text),m.provider_catalog));
 ck("controller exact manifest identity",eq(H(c),m.controller_identity));
 ck("launcher/action/workflow exact manifest identities",eq(H(i.launcher),m.launcher_identity)&&eq(H(i.action),m.action_identity)&&eq(H(i.workflow),m.workflow_identity));
 ck("new namespace only current authority",m.prefix===i.namespace.prefix&&m.owner_anchor===8297535583&&m.claim_marker===i.namespace.marker&&c.includes("PREFIX = "+JSON.stringify(m.prefix))&&c.includes("CLAIM_MARKER = "+JSON.stringify(m.claim_marker)));
 ck("complete original7 prefix unchanged",eq(p.accepted_pairs,i.old_providers.accepted_pairs)&&eq(p.compiled_proof_providers[0],i.old_providers.compiled_proof_providers[0]));
 ck("current8 legacy body first predicate",p.schema==="ORIGINAL196_PREBADGE_GEOMETRY_OBSERVATION_EIGHT_COPY_CATALOG_V1"&&p.count===8&&eq(p.accepted_pairs,raw("PROVIDER_SPECS"))&&eq(p.compiled_proof_providers,[raw("CORE_PROVIDER_SPEC"),raw("SUPPORT_PROVIDER_SPEC")])&&p.native_inline_providers.length===0&&p.donors.length===0);
 ck("current8 authorities/runtime remain literal",eq(p.authorities,raw("COPY_AUTHORITIES"))&&eq(p.runtime,raw("COPY_RUNTIME"))&&eq(p.authorities,i.old_providers.authorities));
 const copied=[...p.accepted_pairs,...p.compiled_proof_providers],modules=copied.map(q=>q.module);
 ck("exact current8 copied topology",eq(p.topological_order,modules)&&p.required_union===8&&p.unused_providers===0&&eq(p.project_edges,copied.flatMap(q=>q.imports.filter(n=>n.startsWith("P196.")).map(dependency=>({module:q.module,dependency})))));
 ck("canonical indices literal",eq(p.accepted_pairs.map(q=>q.canonical_provider_index),[1,2,3,5,6,7]));
 ck("accepted Core caller expanded only by Support row",fn(c,"validate_literal_core_original_pass")===fn(b,"validate_literal_core_original_pass").replace('PROVIDERS["compiled_proof_providers"] == [p], "unique current accepted Core row"','PROVIDERS["compiled_proof_providers"] == [p, SUPPORT_PROVIDER_SPEC], "literal current Core prefix and appended Support row"'));
 ck("Support evidence global pins exact",eq(raw("SUPPORT_EVIDENCE_PINS"),i.support_evidence_pins)&&eq(raw("SUPPORT_PHYSICAL_PINS"),i.support_physical_pins));
 ck("Support original caller receives seven predecessors",fn(c,"preflight").includes('available.add(CORE_PROVIDER_SPEC["module"])\n    original_support = validate_causal_support_original_pass(available)')&&fn(c,"hydrate_providers").includes('available.add(CORE_PROVIDER_SPEC["module"])\n    original_support = validate_causal_support_original_pass(available)'));
 ck("Support bounded compressed route exact",copied[7].transport.kind==="BOUNDED_ZLIB_GIT"&&copied[7].transport.maximum_decoded_bytes===copied[7].object.bytes+1&&copied[7].transport.payload.git_blob==="0cd7664a7e9a12259f9df386ffc9a1870d8d5d16");
 ck("decompression strict eof/no-tail/raw-size/hash",fn(c,"hydrate_providers").includes('obj = decoder.decompress(payload, provider["transport"]["maximum_decoded_bytes"])')&&fn(c,"hydrate_providers").includes('or decoder.unused_data or decoder.unconsumed_tail')&&fn(c,"hydrate_providers").includes('checked(obj, provider["object"], "Accepted CausalSupport exact original object")'));
 const specs=raw("TARGET_SPECS"),excluded=JSON.parse("["+c.match(/^EXCLUDED_PRIOR_SOURCES = \((.*)\)$/m)[1]+"]"),known=new Set(modules),sourceIds=[];
 ck("one fresh and one continued exact2",cat.sources.length===2&&specs.length===2&&eq(m.source_selection.continued_target_indices,[2])&&eq(m.source_selection.fresh_target_indices,[1]));
 const expectedEdges=[];
 for(const [index,t]of cat.sources.entries()){
   const s=specs[index];sourceIds.push(t.source_identity.git_blob);
   ck("target"+(index+1)+" complete specification",eq(s,{module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor,original_catalog_sequence:t.original_catalog_sequence,entry_kind:t.entry_kind}));
   ck("target"+(index+1)+" source full hash",eq(H(t.full_source_utf8),t.source_identity));
   ck("target"+(index+1)+" source import interface",eq([...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),t.imports)&&t.imports.filter(x=>x.startsWith("P196.")).every(x=>known.has(x))&&t.relative_source===t.module.replace(/\./g,"/")+".lean");
   ck("target"+(index+1)+" exact zero count and topological index",Number.isInteger(t.native_entries_at_preparation)&&t.native_entries_at_preparation===0&&t.full_topological_sequence===index+1&&t.original_catalog_sequence===(index===0?null:3));
   ck("target"+(index+1)+" unchanged executable source exclusions",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)&&!/^\s*#(?:eval|reduce|check)\b/m.test(t.full_source_utf8));
   ck("target"+(index+1)+" not protected or copied",!excluded.includes(t.source_identity.git_blob)&&!m.never_enter_source_ids.includes(t.source_identity.git_blob)&&!m.legacy_unknown_source_ids.includes(t.source_identity.git_blob)&&!copied.some(p=>p.source.git_blob===t.source_identity.git_blob));
   const dirs=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]),names=t.exact_ordered_audit_names;
   ck("target"+(index+1)+" exact grouped audit metadata no LF",eq(dirs,t.literal_audit_directives)&&eq(dirs,t.audit_bindings.map(q=>q.source_directive))&&dirs.every(x=>!x.includes("\n")));
   ck("target"+(index+1)+" all ordered public names/counts",names.length===[11,9][index]&&t.expected_audit_count===names.length&&t.expected_imported_audit_count===names.length&&eq(names,t.exact_ordered_imported_audit_names)&&eq(names,t.audit_bindings.map(q=>q.qualified_name))&&t.audit_bindings.every(q=>q.declaration_visibility==="public"&&q.user_qualified_name===q.qualified_name)&&t.imported_api_bindings.length===0&&t.imported_type_check_names.length===0);
   const driver=["import "+t.module,"",...names.flatMap(n=>["#print axioms "+n,""])].join("\n");
   ck("target"+(index+1)+" exact imported audit builder text/hash",driver===t.imported_audit_source_utf8&&eq(H(driver),t.imported_audit_source_identity));
   for(const [j,parent]of cat.sources.slice(0,index).entries())if(t.imports.includes(parent.module))expectedEdges.push({consumer_index:index+1,provider_index:j+1,module:parent.module,source:parent.source_identity,required_status:"REQUIRE_FULL_PASS"});
   known.add(t.module);
 }
 ck("exact source globals and one edge",eq(JSON.parse("["+c.match(/^TARGET_SOURCES = \((.*)\)$/m)[1]+"]"),sourceIds)&&eq(cat.selected_target_dependencies,expectedEdges)&&eq(expectedEdges,m.source_selection.selected_dependencies)&&expectedEdges.length===1);
 ck("actual current audit20 flatten",eq(cat.audit_vector,[11,9])&&eq(cat.ordered_inline_audits,cat.sources.flatMap(t=>t.exact_ordered_audit_names))&&eq(cat.ordered_imported_audits,cat.ordered_inline_audits));
 ck("consumed original Support and Geometry remain excluded",excluded.includes("fd1088211e103ef6515b33f4a6dbf776a8517bca")&&excluded.includes("b1541ba84c30f9b2231fa7801b059e185fb31495")&&eq(excluded,m.excluded_prior_source_ids));
 ck("held Observation remains exact prior full source",cat.sources[1].full_source_utf8===i.old_catalog.sources[2].full_source_utf8&&eq(cat.sources[1].source_identity,i.old_catalog.sources[2].source_identity));
 ck("old3/current2 and distinct parent plans",policy.source_contracts[0].original_target_index===3&&policy.source_contracts[0].current_target_index===2&&policy.source_contracts[0].original_status==="UNENTERED_BLOCKED"&&policy.source_contracts[0].current_dependency_plan[0].source.git_blob===sourceIds[0]&&policy.source_contracts[0].current_dependency_plan[0].target_index===1);
 ck("source helper after full source loop before probe",fn(c,"preflight").indexOf("validate_zero_entry_evidence()")>fn(c,"preflight").indexOf('CATALOG["audit_vector"]')&&fn(c,"preflight").includes("assert_continuation_paths_absent()\n    configure_deadline()"));
 ck("current active copy checks8",fn(c,"hydrate_providers").includes("len(PROVIDER_PINS) != 8 or len(INITIAL_PROVIDER_MODULES) != 8")&&fn(c,"await_root_bindings").includes("len(INITIAL_PROVIDER_MODULES) != 8")&&fn(c,"preserve_initial_context").includes('"accepted_providers": 8'));
 ck("same-run FULL PASS guards precede local exclusive intent",fn(c,"reserve_original").indexOf("resolve_direct_dependencies(target)")<fn(c,"reserve_original").indexOf('path.open("xb")')&&fn(c,"reserve_original").includes('original["current_dependency_plan"]'));
 ck("three exact per-process revalidations retained",["compile","official_checker","imported_audit"].every(x=>fn(c,"check_target").includes('revalidate_continuation_before_process(target, record,')&&fn(c,"check_target").includes('"'+x+'"'))&&fn(c,"revalidate_continuation_before_process").includes('entry["original_run_source_invocations"] != 0'));
 ck("finite guard60 reserve120 and cutoff13170",policy.per_native_guard_metadata_seconds===60&&fn(c,"configure_deadline").includes("target_reserve = 3 * 1200 + 2 * upload + 120 + 120 + 3 * 120")&&m.execution_budget.entry_cutoff_seconds_after_actual_job_start===13170);
 ck("actual policy literals untouched by namespace",JSON.stringify(policy).includes("original196-prebadge-fixed-correlation-three-source-current7-artifact-only")&&JSON.stringify(policy).includes("ORIGINAL196_PREBADGE_FIXED_CORRELATION_THREE_CURRENT7_HOSTED_RESERVED"));
 ck("static workflow has sole new ACTIVATE route",i.workflow.includes(m.prefix+"/ACTIVATE.json")&&i.workflow.includes("persist-credentials: false")&&i.workflow.includes("cancel-in-progress: false")&&!i.workflow.includes("Wait for three")&&i.workflow.includes("timeout-minutes: 360"));
 // Lexical uppercase binding inventory: no execution or general Python interpretation.
 function strip(s){return s.replace(/(?:[rubfRUBF]{0,2})(?:'''[\s\S]*?'''|"""[\s\S]*?"""|'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*")|#[^\n]*/g,x=>x.replace(/[^\n]/g," "));}
 const clean=strip(c),assignments=new Map();for(const q of clean.matchAll(/^([A-Z][A-Z0-9_]*)\s*=/gm))assignments.set(q[1],(assignments.get(q[1])||0)+1);
 const newBodies=[...Object.values(i.assembly_input.changed_functions),...Object.values(i.assembly_input.process_helpers),i.assembly_input.original_helper,i.assembly_input.physical_helper,i.assembly_input.zero_helper].join("\n");
 const globals=[...new Set([...strip(newBodies).matchAll(/(?<![\w.])[A-Z][A-Z0-9_]*\b/g)].map(q=>q[0]))].sort();
 for(const g of globals)ck("new body global exactly bound "+g,assignments.get(g)===1);
 const catalogGlobals=[...new Set([...clean.matchAll(/\b[A-Z0-9_]*ORIGINAL[A-Z0-9_]*CATALOG_PIN\b/g)].map(q=>q[0]))];
 for(const g of catalogGlobals)ck("historical catalog global exactly bound "+g,assignments.get(g)===1);

 const route=(path)=>/^\/git\/blobs\/[0-9a-f]{40}$/.test(path)||/^\/commits\/[0-9a-f]{40}$/.test(path)||sourceIds.some(s=>path==="/contents/"+m.global_source_entry_prefix+"/"+s+".json?ref=main")||path==="/contents/"+m.global_continuation_entry_prefix+"/e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71.json?ref=main"||path==="/issues/comments/8297535583"||path==="/actions/runs/SYNTHETIC_RUN"||path==="/actions/runs/SYNTHETIC_RUN/attempts/1/jobs?per_page=100"||/^\/actions\/artifacts\/[0-9]+$/.test(path);
 const fixed="/contents/"+m.global_continuation_entry_prefix+"/e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71.json";
 const routes=[[fixed+"?ref=main",true],[fixed+"?ref=other",false],[fixed,false],[fixed+"?ref=main&x=1",false],[fixed.replace("e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71","4cb534806f1a87b85b8fdaadb65d73cf547875f7")+"?ref=main",false],["/contents/"+m.global_source_entry_prefix+"/e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71.json?ref=main",true],["/contents/"+m.global_source_entry_prefix+"/4cb534806f1a87b85b8fdaadb65d73cf547875f7.json?ref=main",true],["/contents/"+m.global_source_entry_prefix+"/b1541ba84c30f9b2231fa7801b059e185fb31495.json?ref=main",false],["/issues/comments/8297535583",true],["/issues/comments/8211901373",false],["/actions/runs/SYNTHETIC_RUN/attempts/2/jobs?per_page=100",false],["/commits?path=anything",false],["https://other.example/anything",false]];
 for(const [path,want]of routes)ck("exact current read route "+path,route(path)===want);
 return{schema:"ENV_CURRENT8_ASSEMBLED_CONTROL_CHECKS_V1",python_executed:false,native_entries:0,ref_mutations:0,check_count:rows.length,failures,checks:rows,whole_function_accounting:{old:oldNames.length,adapted:changed.size,literal:oldNames.length-changed.size,added:7},free_uppercase_globals:globals,historical_catalog_globals:catalogGlobals};
}