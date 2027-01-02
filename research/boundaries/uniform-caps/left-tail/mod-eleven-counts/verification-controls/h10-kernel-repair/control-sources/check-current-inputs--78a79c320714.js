function checkH10KernelNativeOne(I,H) {
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(x,y)=>JSON.stringify(canon(x))===JSON.stringify(canon(y));
 const clone=x=>JSON.parse(JSON.stringify(x)),j=k=>JSON.parse(I[k]),checks=[];
 const ok=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 const C=j("catalog"),P=j("providers"),M=j("manifest"),D=j("delta"),B=j("budget"),G=j("graph"),C0=j("base_catalog"),G0=j("base_graph"),B0=j("base_budget");
 const F=j("failure"),S=j("summary"),R=j("rejection"),t=C.sources[0],sp=JSON.parse(I.controller.match(/^TARGET_SPECS = json.loads\(r'''([\s\S]*?)'''\)/m)[1])[0];
 const fun=s=>{const a=[...s.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];return new Map(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));},f0=fun(I.base_controller),f1=fun(I.controller);
 const normalize=s=>s.replaceAll("original196-h10-memory-repair-one-source-current13-artifact-only","original196-h10-kernel-repair-one-source-current13-artifact-only").replaceAll("ORIGINAL196_H10_MEMORY_REPAIR_ONE_SOURCE_CURRENT13_ARTIFACT_ONLY_HOSTED_RESERVED","ORIGINAL196_H10_KERNEL_REPAIR_ONE_SOURCE_CURRENT13_ARTIFACT_ONLY_HOSTED_RESERVED").replaceAll("FFBA_ROOT_H10_MEMORY_REPAIR13_FIRST_ENTRY_ADMISSIONS_V1","FFBA_ROOT_H10_KERNEL_REPAIR13_FIRST_ENTRY_ADMISSIONS_V1").replaceAll("ONE_FRESH_H10_MEMORY_REPAIR_CANONICAL12_PLUS_D434_COPY_NO_REPLAY","ONE_FRESH_H10_KERNEL_REPAIR_CANONICAL12_PLUS_D434_COPY_NO_REPLAY").replaceAll("H10 memory-repair","H10 kernel-repair").replaceAll("H10 memory repair","H10 kernel repair");
 ok("delta basis",eq(H(I.base_controller),D.basis));ok("delta successor",eq(H(I.controller),D.successor));ok("14 spans",D.spans.length===14&&D.span_count===14);
 let forward=I.base_controller,inverse=I.controller;
 for(const [i,p]of D.spans.entries()){ok("old span "+i,I.base_controller.slice(p.old_start,p.old_end)===p.old_text);ok("new span "+i,I.controller.slice(p.new_start,p.new_end)===p.new_text);}
 for(const p of D.spans.slice().sort((a,b)=>b.old_start-a.old_start))forward=forward.slice(0,p.old_start)+p.new_text+forward.slice(p.old_end);
 for(const p of D.spans.slice().sort((a,b)=>b.new_start-a.new_start))inverse=inverse.slice(0,p.new_start)+p.old_text+inverse.slice(p.new_end);
 ok("whole forward",forward===I.controller);ok("whole inverse",inverse===I.base_controller);
 ok("64 function names",f0.size===64&&eq([...f0.keys()],[...f1.keys()]));
 for(const [n,v]of f0)ok("function "+n,["preflight","upload_package","root_file_creation_authority"].includes(n)?normalize(v)===f1.get(n):v===f1.get(n));
 ok("historical d434 validator has no selected predecessor",!f1.get("validate_d434_original_pass").includes("TARGET_SPECS"));
 for(const n of new Set(I.controller.match(/\bORIGINAL[A-Z0-9_]*_CATALOG_PIN\b/g)||[]))ok("single assignment "+n,[...I.controller.matchAll(new RegExp("^"+n+"\\s*=","gm"))].length===1);
 const globals=s=>Object.fromEntries([...s.matchAll(/^([A-Z][A-Z0-9_]*) = json.loads\(r'''([\s\S]*?)'''\)/gm)].map(m=>[m[1],m[2]])),g0=globals(I.base_controller),g1=globals(I.controller);
 ok("JSON global names",eq(Object.keys(g0),Object.keys(g1)));for(const n of Object.keys(g0).filter(n=>n!=="TARGET_SPECS"))ok("literal authority "+n,g0[n]===g1[n]);
 ok("providers byte literal",I.providers===I.base_providers);
 const rows=P.accepted_pairs.concat(P.compiled_proof_providers),available=new Set(rows.map(p=>p.module));
 ok("13 provider shape",P.count===13&&P.accepted_pairs.length===10&&P.compiled_proof_providers.length===3&&P.native_inline_providers.length===0&&P.donors.length===0&&P.unused_providers===0);
 ok("no Words copy",rows.every(p=>!p.module.includes("StageThirtyThreeWords")));
 for(const [role,key]of [["controller","controller_identity"],["workflow","workflow_identity"],["action","action_identity"],["launcher","launcher_identity"],["catalog","source_catalog"],["providers","provider_catalog"]])ok("manifest "+role,eq(H(I[role]),M[key]));
 ok("manifest renderer",eq(H(I.renderer),M.root_binding_details.typed_renderer));ok("manifest graph",eq(H(I.graph),M.review_evidence.dependency_graph));ok("manifest budget",eq(H(I.budget),M.execution_budget.model));
 const literals=(x,out=[])=>{if(typeof x==="string")out.push(x);else if(Array.isArray(x))x.forEach(v=>literals(v,out));else if(x&&typeof x==="object")Object.values(x).forEach(v=>literals(v,out));return out;};
 const snapshots=[j("snapshot_providers"),j("snapshot_retiming")].map(x=>new Set(literals(x)));
 const predicates=cat=>{
  const r=cat.sources[0],b=r.audit_bindings,src=r.source_identity;
  const imports=[...r.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]);
  const directives=[...r.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]);
  const lines=["import "+r.module,""];for(const x of b)lines.push("#print axioms "+x.user_qualified_name,"");const template=lines.join("\n");
  const protectedIds=new Set([...M.never_enter_source_ids,...M.legacy_unknown_source_ids,...M.excluded_prior_source_ids,...rows.map(p=>p.source.git_blob)]);
  return [
   ["schema/count",cat.schema==="FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1"&&cat.sources.length===1],
   ["module/source",r.module===sp.module&&eq(src,sp.source)],
   ["audit/scope/proof",eq(r.exact_ordered_audit_names,sp.audits)&&r.verification_scope===sp.verification_scope&&r.proof_claim===sp.proof_claim],
   ["complete predecessor equality",eq(r.predecessor,sp.predecessor)],
   ["null old sequence/current1",r.original_catalog_sequence===null&&r.full_topological_sequence===1],
   ["fresh0 metadata",r.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&r.native_entries_at_preparation===0],
   ["module path grammar",/^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*$/.test(r.module)],
   ["no provider shadow",!available.has(r.module)],
   ["whole source identity",eq(H(r.full_source_utf8),src)],
   ["relative path",r.relative_source===r.module.replaceAll(".","/")+".lean"],
   ["imports and availability",eq(imports,r.imports)&&eq(r.imports,sp.imports)&&r.imports.filter(x=>x.startsWith("P196.")).every(x=>available.has(x))],
   ["grouped directives excluding LF",eq(directives,r.literal_audit_directives)&&directives.length===sp.audits.length],
   ["audit counts/order",r.expected_audit_count===sp.audits.length&&r.expected_imported_audit_count===sp.audits.length&&eq(r.exact_ordered_imported_audit_names,sp.audits)],
   ["no imported typechecks",eq(r.imported_api_bindings,[])&&eq(r.imported_type_check_names,sp.type_checks)&&eq(sp.type_checks,[])],
   ["binding visibility/count",b.length===sp.audits.length&&b.every(x=>x.declaration_visibility==="public")],
   ["source not protected",!protectedIds.has(src.git_blob)],
   ["source not original snapshots",snapshots.every(x=>!x.has(src.git_blob)&&!x.has(src.sha256))],
   ["audit identifiers",b.every(x=>/^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/.test(x.user_qualified_name))],
   ["resolved name equality",b.every(x=>x.qualified_name===x.user_qualified_name)],
   ["builder text",template===r.imported_audit_source_utf8],
   ["builder identity",eq(H(template),r.imported_audit_source_identity)],
   ["builder order",eq(b.map(x=>x.qualified_name),r.exact_ordered_imported_audit_names)],
   ["source directives whole binding",b.every((x,i)=>x.source_directive===directives[i])],
   ["forbidden source constructs",!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(r.full_source_utf8)],
   ["unplanned commands",!/^\s*#(?:eval|reduce|check)\b/m.test(r.full_source_utf8)],
   ["empty selected edge",eq(cat.selected_target_dependencies,[])],
   ["vector/flattened names",eq(cat.audit_vector,[22])&&eq(cat.ordered_inline_audits,sp.audits)&&eq(cat.ordered_imported_audits,sp.audits)],
   ["same-run policy",M.fresh_dependency_policy==="REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN"]
  ];
 };
 for(const [n,p]of predicates(C))ok("source-loop: "+n,p);
 for(const [i,b]of t.audit_bindings.entries())ok("audit binding "+i,b.qualified_name===sp.audits[i]&&b.user_qualified_name===sp.audits[i]&&b.source_directive===t.literal_audit_directives[i]&&!b.source_directive.endsWith("\n"));
 for(const k of Object.keys(C0.sources[0]).filter(k=>!["source_identity","full_source_utf8","predecessor","source_review"].includes(k)))ok("literal source row "+k,eq(t[k],C0.sources[0][k]));
 ok("first13 graph rows literal",eq(G.nodes.slice(0,13),G0.nodes.slice(0,13)));
 ok("selected graph source",eq(G.nodes[13].source,t.source_identity));
 ok("graph counts/order",G.required_copied_count===13&&eq(G.retained_unused,[])&&G.nodes.length===14&&eq(G.selected_edges,[])&&eq(G.audit_vector,[22])&&eq(G.topological_modules,G0.topological_modules)&&eq(G.edges,G0.edges));
 const seen=new Set();for(const p of rows){ok("provider order "+p.module,p.imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(p.module);}
 const needed=new Set();function visit(n){if(needed.has(n))return;const p=rows.find(p=>p.module===n);if(!p)throw Error("missing "+n);needed.add(n);p.imports.filter(x=>x.startsWith("P196.")).forEach(visit);}t.imports.filter(x=>x.startsWith("P196.")).forEach(visit);
 ok("exact required13 union",needed.size===13&&rows.every(p=>needed.has(p.module)));
 const p=t.predecessor;
 ok("timeout historical separation",p.source.git_blob==="4bc0ed5e9cd28ce8f1eda68126aa948730d789e1"&&p.prior_consumed_history.source.git_blob==="4b576fab1b14778cc36d19d0cd9961ea0fc9e2bb"&&eq(p.prior_consumed_history,C0.sources[0].predecessor));
 ok("timeout receipt identity",eq(H(I.failure),p.receipt));ok("summary identity",eq(H(I.summary),p.terminal_summary));ok("Root rejection identity",eq(H(I.rejection),p.Root_rejection));
 ok("actual source bytes",eq(F.source,p.source)&&eq(H(F.exact_source_utf8),p.source));
 ok("one actual invocation/compile only",F.invocations===1&&p.original_compiler_invocations===1&&eq(Object.keys(F.stages),["compile"]));
 ok("exact timeout",F.stages.compile.exit_code===-9&&F.stages.compile.wall_timeout===true&&F.stages.compile.elapsed_seconds===1200.169415686);
 ok("actual empty streams",F.stages.compile.stdout===""&&F.stages.compile.stderr===""&&eq(F.stages.compile.stdout_identity,H(""))&&eq(F.stages.compile.stderr_identity,H("")));
 ok("exact summary run",S.run_id===p.original_run_id&&S.head===p.original_head&&S.targets.length===1);
 const sr=S.targets[0],projected={};for(const k of Object.keys(sr))projected[k]=k==="blocked_by"?[]:F[k];
 ok("all13 actual target fields",Object.keys(sr).length===13&&eq(sr,projected));
 ok("actual original binding",F.original_entry.binding.run_id===p.original_run_id&&F.original_entry.binding.job_id===p.original_job_id&&F.original_entry.binding.head===p.original_head&&eq(F.original_entry.binding.source,p.source)&&eq(F.original_entry.binding.provider_catalog,H(I.providers)));
 ok("Root exact rejection joins",eq(R.source,p.source)&&eq(R.receipt,p.receipt)&&eq(R.summary,p.terminal_summary)&&String(R.run_id)===p.original_run_id&&R.job_id===p.original_job_id&&R.head===p.original_head&&R.compile.invocations===1&&R.compile.seconds===F.stages.compile.elapsed_seconds&&R.compile.exit_code===-9&&R.compile.wall_timeout===true&&R.compile.stdout===""&&R.compile.stderr===""&&R.object_emitted===false&&R.checker_entered===false&&R.imported_audit_entered===false&&R.measured_site===null);
 ok("no localization or new entry",p.measured_site===null&&!JSON.stringify(F.original_entry).includes(t.source_identity.git_blob));
 for(const k of Object.keys(B0).filter(k=>!["schema","controller","qualification"].includes(k)))ok("literal budget "+k,eq(B[k],B0[k]));
 ok("budget current controller",eq(B.controller,H(I.controller)));
 ok("all2/4/2 cases",B.outcome_masks.length===2&&B.stage_patterns.length===4&&B.cutoff_prefixes.length===2);
 ok("immutable GET66",Object.entries(B.immutable_GETs).filter(([k])=>k!=="total").reduce((s,[,v])=>s+v,0)===66);
 ok("GET recomputation81/129",66+4+3+3+5===B.normal_all_PASS_GETs&&66+4+41+3+15===B.conservative_all_entered_GETs);
 for(let k=0;k<4;k++)ok("stage process bound "+k,B.stage_patterns[k].project_processes===Math.min(k+1,3)&&B.stage_patterns[k].controller_artifacts===5);
 for(let k=0;k<2;k++)ok("outcome "+k,eq(B.outcome_masks[k].effective_passes,[!!k])&&B.outcome_masks[k].entries===1);
 ok("unchanged cap safety",B.conservative_all_entered_GETs+150<=750&&B.artifacts.controller_maximum===5&&B.artifacts.total_maximum===6&&B.maximum_project_processes===3&&B.limits.per_process_seconds===1200&&B.limits.address_space_bytes===8589934592&&B.limits.threads===1);
 ok("bounded carriers",B.transport_payloads.conservative_largest_copied_payload_base64_JSON_response_bytes<8388608&&B.transport_payloads.bounded_zlib_objects===1&&B.transport_payloads.raw_Git_objects===12);
 const changes=[
 ["directive LF",c=>c.sources[0].literal_audit_directives[21]+="\n"],
 ["binding directive LF",c=>c.sources[0].audit_bindings[21].source_directive+="\n"],
 ["collapsed imported blanks",c=>c.sources[0].imported_audit_source_utf8=c.sources[0].imported_audit_source_utf8.replace(/\n\n/g,"\n")],
 ["wrong imported hash",c=>c.sources[0].imported_audit_source_identity.bytes++],
 ["old source",c=>c.sources[0].source_identity=clone(p.source)],
 ["wrong predecessor wrapper",c=>c.sources[0].predecessor=clone(p.prior_consumed_history)],
 ["wrong historical OOM",c=>c.sources[0].predecessor.prior_consumed_history.receipt.git_blob="0".repeat(40)],
 ["audit order",c=>c.sources[0].exact_ordered_audit_names.reverse()],
 ["extra typecheck",c=>c.sources[0].imported_type_check_names.push(sp.audits[0])],
 ["wrong public resolution",c=>c.sources[0].audit_bindings[0].qualified_name+="x"],
 ["missing binding",c=>c.sources[0].audit_bindings.pop()],
 ["wrong import",c=>c.sources[0].imports=["P196.NotPresent"]],
 ["wrong path",c=>c.sources[0].relative_source="wrong.lean"],
 ["old sequence",c=>c.sources[0].original_catalog_sequence=1],
 ["held entry kind",c=>c.sources[0].entry_kind="ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"],
 ["prior entry",c=>c.sources[0].native_entries_at_preparation=1],
 ["wrong vector",c=>c.audit_vector=[21]],
 ["selected self edge",c=>c.selected_target_dependencies=[{consumer_index:1,provider_index:1}]]
 ];
 const negatives=changes.map(([name,change])=>{const c=clone(C);change(c);const failures=predicates(c).filter(([,v])=>!v).map(([n])=>n);if(!failures.length)throw Error("accepted mutant "+name);return{name,rejected:true,failures};});
 return{schema:"ENV_H10_KERNEL_ONE_ACTUAL_STATIC_CHECKS_V1",python_executed:false,native_executed:false,positive_count:checks.length,positive_failures:0,checks,semantic_negative_count:negatives.length,semantic_rejections:negatives.length,negatives,qualification:"Actual current source-loop and audit-builder predicates translated to JavaScript; complete fixed records are compared. No Python/native invocation, no prediction of Lean resource behavior."};
}
