function checkLiteralInitializationTwo(I,H){
 const norm=x=>Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),clone=x=>JSON.parse(JSON.stringify(x)),j=k=>JSON.parse(I[k]),checks=[];
 const ok=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 const P=j("providers"),C=j("catalog"),M=j("manifest"),D=j("delta"),B=j("budget"),G=j("graph"),P0=j("base_providers"),A=j("source_API");
 const globals=s=>Object.fromEntries([...s.matchAll(/^([A-Z][A-Z0-9_]*) = json.loads\(r'''([\s\S]*?)'''\)/gm)].map(m=>[m[1],JSON.parse(m[2])])),g=globals(I.controller),g0=globals(I.base_controller);
 const fun=s=>{const a=[...s.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)];return new Map(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));},f=fun(I.controller),f0=fun(I.base_controller);
 ok("delta basis",eq(H(I.base_controller),D.basis));ok("delta successor",eq(H(I.controller),D.successor));ok("18 spans",D.span_count===18&&D.spans.length===18);
 let fw=I.base_controller,bw=I.controller;
 for(const [i,p]of D.spans.entries()){ok("old span "+i,I.base_controller.slice(p.old_start,p.old_end)===p.old_text);ok("new span "+i,I.controller.slice(p.new_start,p.new_end)===p.new_text);}
 for(const p of D.spans.slice().sort((a,b)=>b.old_start-a.old_start))fw=fw.slice(0,p.old_start)+p.new_text+fw.slice(p.old_end);
 for(const p of D.spans.slice().sort((a,b)=>b.new_start-a.new_start))bw=bw.slice(0,p.new_start)+p.old_text+bw.slice(p.new_end);
 ok("whole forward",fw===I.controller);ok("whole inverse",bw===I.base_controller);
 ok("same64 function names",f.size===64&&eq([...f.keys()],[...f0.keys()]));
 const changed=["validate_legacy_copy_catalog","hydrate_providers","preflight","upload_package","root_file_creation_authority","await_root_bindings","preserve_initial_context","main"];
 for(const [n,v]of f0)if(!changed.includes(n))ok("literal function "+n,v===f.get(n));
 const reachable=new Set();function visit(n){if(reachable.has(n))return;reachable.add(n);const b=f.get(n)||"";for(const k of f.keys())if(k!==n&&new RegExp("\\b"+k+"\\b").test(b))visit(k);}visit("main");
 for(const n of ["validate_mod11_original_pass","validate_history_original_pass","validate_d434_original_pass"])ok("historical unused validator "+n,!reachable.has(n)&&f.get(n)===f0.get(n));
 ok("hydrate has only selected-spec loop",!f.get("hydrate_providers").includes("validator")&&["MOD11_PROVIDER_SPEC","HISTORY_PROVIDER_SPEC","D434_PROVIDER_SPEC"].every(n=>!f.get("hydrate_providers").includes(n))&&(f.get("hydrate_providers").match(/restoration\.append\(install_provider/g)||[]).length===1);
 ok("context reports actual4/0",f.get("preserve_initial_context").includes('"accepted_providers": 4, "original_FULL_PASS_providers": 0')&&f.get("hydrate_providers").includes('"accepted": 4, "owned_actual_PASS": 0'));
 ok("live copied cardinality4",f.get("hydrate_providers").includes("len(PROVIDER_PINS) != 4 or len(INITIAL_PROVIDER_MODULES) != 4")&&f.get("await_root_bindings").includes("len(INITIAL_PROVIDER_MODULES) != 4"));
 ok("live source count2",f.get("preflight").includes("len(TARGETS) != 2 or len(TARGET_SPECS) != 2"));
 ok("explicit canonical index lookup",f.get("validate_legacy_copy_catalog").includes('index = provider["canonical_provider_index"]')&&f.get("validate_legacy_copy_catalog").includes('current = canonical["providers"][index - 1]'));
 for(const k of Object.keys(g0).filter(k=>!["TARGET_SPECS","PROVIDER_SPECS"].includes(k)))ok("literal JSON authority "+k,eq(g[k],g0[k]));
 for(const n of new Set(I.controller.match(/\bORIGINAL[A-Z0-9_]*_CATALOG_PIN\b/g)||[]))ok("single pin assignment "+n,[...I.controller.matchAll(new RegExp("^"+n+"\\s*=","gm"))].length===1);
 for(const [role,key]of [["controller","controller_identity"],["catalog","source_catalog"],["providers","provider_catalog"],["workflow","workflow_identity"],["action","action_identity"],["launcher","launcher_identity"]])ok("manifest "+role,eq(H(I[role]),M[key]));
 ok("renderer pin",eq(H(I.renderer),M.root_binding_details.typed_renderer));ok("graph pin",eq(H(I.graph),M.review_evidence.dependency_graph));ok("budget pin",eq(H(I.budget),M.execution_budget.model));
 const ev=Object.fromEntries(Object.entries(P.authorities).map(([k,p])=>{ok("evidence hash "+k,eq(H(I["evidence_"+k]),p));return[k,j("evidence_"+k)];}));
 const canonical=ev.current_provider_catalog,cache=ev.original_guard6_cache,receipt=ev.retiming628,registry=ev.providers528,descriptor=ev.foundation_carrier_descriptor,authority=ev.foundation_original_authority,portability=ev.later_object_portability;
 const legacyPredicates=(providers=P)=>{
  const selected=providers.accepted_pairs,out=[],add=(n,v)=>out.push([n,v]);
  add("schema/count",providers.schema==="ORIGINAL196_LITERAL_INITIALIZATION_FOUR_COPY_CATALOG_V1"&&providers.count===4&&providers.required_union===4&&providers.unused_providers===0);
  add("exact selected specs",eq(selected,g.PROVIDER_SPECS));
  add("empty extras",eq(providers.compiled_proof_providers,[])&&eq(providers.native_inline_providers,[])&&eq(providers.donors,[]));
  add("exact authority/runtime",eq(providers.authorities,g.COPY_AUTHORITIES)&&eq(providers.runtime,g.COPY_RUNTIME));
  add("canonical indices",eq(selected.map(p=>p.canonical_provider_index),[1,2,3,5]));
  add("selected topology",eq(providers.topological_order,selected.map(p=>p.module)));
  add("original runtime receipt",receipt.status==="strict compile, same-object replay, imported type and axiom audit passed"&&receipt.original_verified_checkpoint==="8ce9f686d30d0af455a120af59f16ee839d58f9a"&&receipt.lean===g.COPY_RUNTIME.lean&&receipt.checker_binary_sha256===g.COPY_RUNTIME.checker_sha256&&receipt.checker_supplied_toolchain===g.COPY_RUNTIME.toolchain);
  add("runtime manifest exact",M.runtime.lean_binary_sha256===g.COPY_RUNTIME.compiler_sha256&&M.checker.commit===g.COPY_RUNTIME.checker_revision&&eq(M.standard_object_catalog,g.COPY_RUNTIME.standard_object_catalog));
  add("canonical complete12",canonical.schema==="P196_ORIGINAL_CORRELATED_PREDECESSOR_CURRENT_PROVIDER_CATALOG_V1"&&canonical.provider_count===12&&canonical.providers.length===12&&eq(providers.canonical_provider_records,canonical.providers));
  add("original complete8",providers.original_first_eight_qualified_receipts.length===8);
  add("Guard6 retained17",cache.schema==="P196_ORIGINAL_GUARD6_FRESH_CACHE_V1"&&cache.copied_dependency_count===17&&cache.restored_rows.length===17&&["dependency_compiler_invocations","restored_provider_compiler_invocations","quarantined_original_proof_recompilations","historical_registry_or_ledger_writes"].every(k=>cache[k]===0));
  const q=new Map();for(const x of canonical.original_qualified_receipts){add("qualification hash "+x.identity.git_blob,eq(H(x.full_text),x.identity));add("unique qualifier "+x.identity.git_blob,!q.has(x.identity.git_blob));q.set(x.identity.git_blob,1);}add("four original overlays",q.size===4);
  const available=new Set(),edges=[];
  for(const [position,p]of selected.entries()){
   const index=p.canonical_provider_index,current=canonical.providers[index-1];
   add("canonical tuple "+position,!available.has(p.module)&&current&&current.module===p.module&&eq(current.source,p.source)&&eq(current.object,p.object)&&eq(current.imports,p.imports)&&current.status===p.canonical_status);
   add("closed import order "+position,p.imports.every(m=>m==="Std"||(m.startsWith("P196.")&&available.has(m))));for(const m of p.imports.filter(m=>m.startsWith("P196.")))edges.push({module:p.module,dependency:m});available.add(p.module);
   const matches=cache.restored_rows.filter(r=>r.module===p.module),r=matches[0];
   add("complete restored row "+position,matches.length===1&&eq(current.exact_current_evidence,r)&&eq(current.original_guard6_cache,g.COPY_AUTHORITIES.original_guard6_cache));
   add("restoration qualification "+position,r&&r.status==="RESTORED_EXACT_PRIOR_FRESH_OBJECT"&&eq(r.source,p.source)&&eq(r.object,p.object)&&r.source_compiler_invocations===0&&r.provider_compiler_invocations===0&&eq(r.member_pins.qualified_receipt,p.qualified_receipt));
   const e=providers.original_first_eight_qualified_receipts[index-1],ad=e&&JSON.parse(e.full_text),o=ad&&ad.original;
   add("original receipt index "+position,e&&e.module===p.module&&eq(e.identity,p.qualified_receipt)&&eq(H(e.full_text),e.identity));
   add("original adopted cache "+position,ad&&ad.module===p.module&&eq(ad.source,p.source)&&ad.status==="PASS"&&ad.usable_fresh_object===true&&ad.historical_object_reused===false&&ad.historical_registry_or_ledger_writes===0);
   add("original complete tuple "+position,o&&o.module===p.module&&eq(o.source,p.source)&&eq(o.candidate_object,p.object)&&o.status==="PASS"&&o.exit_code===0&&o.adoptable_object===true);
   add("original counters "+position,o&&eq([o.original_invocations,o.new_guard_source_compiler_invocations,o.dependency_cache_compiler_invocations],[0,0,1]));
   add("selected transport "+position,p.transport.kind==="RAW_GIT"?eq(p.transport,{kind:"RAW_GIT",payload:p.object}):p.transport.kind==="BOUNDED_ZLIB_GIT"&&p.module==="P196.Foundations.LychrelDigitSums");
  }
  add("four nodes three edges",available.size===4&&edges.length===3&&eq(providers.project_edges,edges));
  add("historical portability metadata",portability.schema==="ROOT361_CURRENT_OBSERVER_BINARY_PORTABILITY_V1"&&portability.status==="SIX_EXACT_ORIGINAL_OBJECTS_FULL_BINARY_READBACK_VERIFIED"&&portability.attachment_commit==="bce97e6c9a7d888d32c918ff2c9f9e7cbe4c6379"&&portability.total_raw_bytes===3303552&&portability.rows.length===6&&portability.native_processes===0&&portability.source_rebuilds===0&&portability.proof_replays===0);
  const foundation=selected[0],definitions=selected[1],tr=foundation.transport;
  add("foundation compressed descriptor",eq(tr.descriptor,g.COPY_AUTHORITIES.foundation_carrier_descriptor)&&tr.maximum_decoded_bytes===foundation.object.bytes+1&&descriptor.schema==="p196-exact-zlib-object-carrier-v1"&&descriptor.algorithm==="zlib"&&eq(descriptor.object,foundation.object)&&eq(descriptor.compressed,tr.payload)&&descriptor.byte_verification==="ALL_UNCOMPRESSED_OBJECT_IDENTITIES_VERIFIED");
  add("retained original77",authority.status==="ACTUAL_COMPLETE_ORIGINAL37_PARTITION_ADOPTED"&&authority.providers.length===77);
  for(const p of [foundation,definitions]){
   const rr=registry[p.module],rd=receipt.dependencies[p.module],m=authority.providers.filter(r=>r.module===p.module),r=m[0],c=r&&r.retained_carrier;
   add("original registry/runtime "+p.module,eq(rr.source,p.source)&&eq(rr.object,p.object)&&eq(rr.imports,p.imports)&&rd.source_sha256===p.source.sha256&&rd.object_sha256===p.object.sha256);
   add("unique retained carrier "+p.module,m.length===1&&r.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"&&eq(r.source,p.source)&&eq(r.object,p.object)&&eq(r.imports,p.imports)&&eq(c.source,p.source)&&eq(c.object,p.object)&&c.module===p.module&&eq(c.imports,p.imports)&&c.route===p.transport.kind&&eq(c.payload,p.transport.payload)&&r.source_compiler_invocations===0&&r.provider_compiler_invocations===0);
  }
  add("original Foundation descriptor pin",eq(authority.providers.find(r=>r.module===foundation.module).retained_carrier.carrier_descriptor,tr.descriptor));
  return out;
 };
 for(const [n,v]of legacyPredicates())ok("actual copy gate: "+n,v);
 const sourcePredicates=(catalog=C)=>{
  const out=[],available=new Set(P.accepted_pairs.map(p=>p.module)),seen=new Set(),add=(n,v)=>out.push([n,v]);
  const literals=(x,r=[])=>{if(typeof x==="string")r.push(x);else if(Array.isArray(x))x.forEach(v=>literals(v,r));else if(x&&typeof x==="object")Object.values(x).forEach(v=>literals(v,r));return r;};
  const snapshots=[new Set(literals(registry)),new Set(literals(receipt))],protectedIds=new Set([...M.never_enter_source_ids,...M.legacy_unknown_source_ids,...M.excluded_prior_source_ids,...P.accepted_pairs.map(p=>p.source.git_blob)]);
  add("count and schema",catalog.sources.length===2&&catalog.schema==="FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1");
  for(const [i,t]of catalog.sources.entries()){
   const s=g.TARGET_SPECS[i],ds=[...t.full_source_utf8.matchAll(/^\s*(#print\s+axioms\s+\S+)\s*$/gm)].map(x=>x[1]),im=[...t.full_source_utf8.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),lines=["import "+t.module,""];for(const b of t.audit_bindings)lines.push("#print axioms "+b.user_qualified_name,"");const template=lines.join("\n");
   add("complete source/spec "+i,t.module===s.module&&eq(t.source_identity,s.source)&&eq(t.exact_ordered_audit_names,s.audits)&&t.verification_scope===s.verification_scope&&t.proof_claim===s.proof_claim&&eq(t.predecessor,s.predecessor)&&t.original_catalog_sequence===null&&t.full_topological_sequence===i+1);
   add("fresh metadata "+i,t.entry_kind==="FRESH_ORIGINAL_FIRST_COMPILATION"&&t.native_entries_at_preparation===0);
   add("source identity/path "+i,eq(H(t.full_source_utf8),t.source_identity)&&t.relative_source===t.module.replaceAll(".","/")+".lean"&&!available.has(t.module)&&!seen.has(t.source_identity.git_blob));
   add("exact import/availability "+i,eq(t.imports,s.imports)&&eq(im,t.imports)&&t.imports.filter(x=>x.startsWith("P196.")).every(x=>available.has(x)));
   add("grouped directive/count "+i,eq(ds,t.literal_audit_directives)&&ds.length===s.audits.length&&t.expected_audit_count===s.audits.length&&t.expected_imported_audit_count===s.audits.length&&eq(t.exact_ordered_imported_audit_names,s.audits));
   add("exact public bindings "+i,t.audit_bindings.length===s.audits.length&&t.audit_bindings.every((b,k)=>b.declaration_visibility==="public"&&b.user_qualified_name===s.audits[k]&&b.qualified_name===s.audits[k]&&b.source_directive===ds[k]));
   add("no imported check "+i,eq(t.imported_api_bindings,[])&&eq(t.imported_type_check_names,[])&&eq(s.type_checks,[]));
   add("exact builder text/hash "+i,template===t.imported_audit_source_utf8&&eq(H(template),t.imported_audit_source_identity));
   add("protected/snapshot exclusion "+i,!protectedIds.has(t.source_identity.git_blob)&&snapshots.every(x=>!x.has(t.source_identity.git_blob)&&!x.has(t.source_identity.sha256)));
   add("forbidden constructs "+i,!/\b(sorry|admit|native_decide|unsafe|run_cmd|run_elab|implemented_by|axiom)\b/.test(t.full_source_utf8)&&!/^\s*#(?:eval|reduce|check)\b/m.test(t.full_source_utf8));
   available.add(t.module);seen.add(t.source_identity.git_blob);
  }
  const edge={consumer_index:2,provider_index:1,module:catalog.sources[0].module,source:catalog.sources[0].source_identity,required_status:"REQUIRE_FULL_PASS"};
  add("one exact edge",eq(catalog.selected_target_dependencies,[edge]));
  add("seven audits",eq(catalog.audit_vector,[4,3])&&eq(catalog.ordered_inline_audits,g.TARGET_SPECS.flatMap(s=>s.audits))&&eq(catalog.ordered_imported_audits,g.TARGET_SPECS.flatMap(s=>s.audits)));
  add("same-run three gates",M.fresh_dependency_policy==="REQUIRE_SAME_RUN_FULL_PASS_BEFORE_LOCAL_RESERVATION_AND_POPEN");
  return out;
 };
 for(const [n,v]of sourcePredicates())ok("actual source-loop: "+n,v);
 for(const [i,p]of P.accepted_pairs.entries()){ok("literal old selected row "+i,eq(p,P0.accepted_pairs[p.canonical_provider_index-1]));ok("source API provider row "+i,eq(p,A.native_providers[i].provider));}
 ok("closed source peer",j("peer").status==="SOURCE_PEER_CLOSED_NATIVE_PENDING"&&eq(j("peer").selected.map(x=>x.source),C.sources.map(t=>t.source_identity)));
 ok("exact graph six-node chain",G.nodes.length===6&&G.edges.length===5&&G.required_copied_count===4&&eq(G.selected_edges,C.selected_target_dependencies));
 ok("manifest scope literal",eq(M.source_selection.selected_target_dependencies,C.selected_target_dependencies)&&M.provider_policy.count===4&&M.provider_policy.raw_Git_objects===3&&M.provider_policy.bounded_zlib_objects===1);
 ok("all finite masks/stages/cutoffs",B.outcome_masks.length===4&&B.stage_patterns.length===16&&B.cutoff_prefixes.length===3);
 ok("GET20 sum",Object.entries(B.immutable_GETs).filter(([k])=>k!=="total").reduce((a,[,v])=>a+v,0)===20);
 ok("GET42/113 arithmetic",20+4+5+6+7===B.normal_all_PASS_GETs&&20+4+62+6+21===B.conservative_all_entered_GETs);
 for(const x of B.outcome_masks){const a=!!(x.mask&1),b=!!(x.mask&2),n=a?2:1;ok("outcome mask "+x.mask,eq(x.entered,[true,a])&&eq(x.effective_passes,[a,a&&b])&&x.controller_artifacts===3+2*n&&x.entries===n);}
 for(const x of B.stage_patterns){const [a,b]=x.stages,n=a===3?2:1;ok("stage pattern "+x.pattern,eq(x.entered,[true,a===3])&&x.project_processes===Math.min(a+1,3)+(a===3?Math.min(b+1,3):0)&&x.controller_artifacts===3+2*n);}
 ok("fixed cap bounds",B.artifacts.total_maximum===8&&B.artifacts.controller_maximum===7&&B.conservative_all_entered_GETs+150<=750&&B.maximum_project_processes===6&&B.limits.per_process_seconds===1200&&B.limits.address_space_bytes===8589934592&&B.limits.threads===1);
 const cases=[
 ["canonical position4 substitution",p=>p.accepted_pairs[3].canonical_provider_index=4],
 ["wrong object",p=>p.accepted_pairs[2].object.git_blob="0".repeat(40)],
 ["wrong import",p=>p.accepted_pairs[3].imports=["P196.Missing"]],
 ["wrong original receipt",p=>p.accepted_pairs[3].qualified_receipt.git_blob="1".repeat(40)],
 ["wrong transport",p=>p.accepted_pairs[2].transport.payload.bytes++],
 ["wrong restore tuple",p=>p.canonical_provider_records[4].exact_current_evidence.source_compiler_invocations=1],
 ["extra compiled provider",p=>p.compiled_proof_providers=[P0.compiled_proof_providers[0]]],
 ["count13",p=>p.count=13],
 ["wrong selected order",p=>p.accepted_pairs.reverse()],
 ["wrong Foundation bound",p=>p.accepted_pairs[0].transport.maximum_decoded_bytes--]
 ];
 const negatives=[];for(const [name,change]of cases){const p=clone(P);change(p);let fail;try{fail=legacyPredicates(p).filter(([,v])=>!v).map(([n])=>n);}catch(e){fail=[String(e)];}if(!fail.length)throw Error("accepted copy mutant "+name);negatives.push({name,rejected:true,failed:fail});}
 const sourceCases=[["LF directive",c=>c.sources[0].literal_audit_directives[3]+="\n"],["LF binding",c=>c.sources[1].audit_bindings[2].source_directive+="\n"],["collapsed builder",c=>c.sources[0].imported_audit_source_utf8=c.sources[0].imported_audit_source_utf8.replace(/\n\n/g,"\n")],["wrong audit order",c=>c.sources[1].exact_ordered_audit_names.reverse()],["missing selected edge",c=>c.selected_target_dependencies=[]],["wrong parent hash",c=>c.selected_target_dependencies[0].source.git_blob="0".repeat(40)],["extra typecheck",c=>c.sources[1].imported_type_check_names=["x"]],["source-entry metadata",c=>c.sources[0].native_entries_at_preparation=1],["source parent import",c=>c.sources[1].imports=["P196.Missing"]],["wrong source identity",c=>c.sources[0].source_identity.bytes++]];
 for(const [name,change]of sourceCases){const c=clone(C);change(c);const fail=sourcePredicates(c).filter(([,v])=>!v).map(([n])=>n);if(!fail.length)throw Error("accepted source mutant "+name);negatives.push({name,rejected:true,failed:fail});}
 return{schema:"ENV_LITERAL_INITIALIZATION_TWO_CURRENT4_ACTUAL_STATIC_CHECKS_V1",python_executed:false,native_executed:false,positive_count:checks.length,positive_failures:0,checks,semantic_mutants:negatives.length,rejected:negatives.length,negatives,qualification:"Actual reachable four-copy and source-loop predicates translated to JavaScript. Complete original provider/source/receipt/carrier records are joined. No Python/native execution or binary acquisition."};
}
