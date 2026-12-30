function verifyFoundation222NativeSource(I,U){
  "use strict";
  const checks=[],req=(ok,id,details)=>{checks.push({id,pass:!!ok,...(details===undefined?{}:{details})});return !!ok;};
  const hash=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const norm=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const eq=(a,b)=>stable(a)===stable(b);
  function stable(x){if(Array.isArray(x))return "["+x.map(stable).join(",")+"]";if(x&&typeof x==="object")return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";return JSON.stringify(x);}
  function auth(w,id){const r=hash(w.body);req(eq(r,norm(w.record)),id);return r;}
  req(I.schema==="p196-foundation222-complete-source-verification-input-v1","input.schema");
  auth(I.utility,"utility.bytes");req(I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","utility.frozen");
  auth(I.inverse,"complete-inverse.bytes");
  const V=JSON.parse(I.inverse.body),pool=V.source_pool;
  const get=r=>{const w=pool[norm(r).computed_git_blob];if(!w)throw Error("Missing complete source "+norm(r).computed_git_blob);return w;};
  const body=r=>get(r).body,json=r=>JSON.parse(body(r));
  req(V.schema==="p196-foundation222-complete-reversible-source-inverse-v1","inverse.schema");
  for(const [key,w]of Object.entries(pool)){const r=auth(w,"pool."+key);req(r.computed_git_blob===key,"pool-key."+key);}
  req(V.baseline_runtime.length===29&&V.selected_runtime.length===19&&V.runtime_pairs.length===19,"inverse.complete-runtime-counts");
  req(V.baseline_index.computed_git_blob==="1d2602e3f10b833e47bbce672df0eb8c9c341eb4","donor.closed177-index");
  const runtime=Object.fromEntries(V.selected_runtime.map(r=>[r.path,r.record]));
  req(new Set(V.selected_runtime.map(r=>r.path)).size===19,"runtime.unique-paths");
  for(const row of V.baseline_runtime)req(eq(hash(body(row.record)),norm(row.record)),"baseline.full."+row.path);
  for(const row of V.selected_runtime)req(eq(hash(body(row.record)),norm(row.record)),"selected.full."+row.path);
  for(const pair of V.runtime_pairs){req(eq(pair.after,runtime[pair.path]),"runtime-pair.selected."+pair.path);req((body(pair.before)===body(pair.after))===pair.unchanged,"runtime-pair.literal."+pair.path);}
  for(const d of V.derivations){
    let current=body(d.before);
    for(let si=0;si<d.stages.length;si++){
      const st=d.stages[si],label="inverse."+d.role+"."+si;
      req(current===body(st.before),label+".before");
      for(let ei=0;ei<st.spans.length;ei++){
        const e=st.spans[ei],tag=label+"."+ei,prior=current,positions=[];let pos=0;
        while((pos=current.indexOf(e.old_text,pos))>=0){positions.push(pos);pos+=e.old_text.length;}
        req(eq(hash(current),norm(e.before_record)),tag+".before-record");
        req(eq(positions,e.positions)&&positions.length>0,tag+".positions");
        for(let j=positions.length-1;j>=0;j--)current=current.slice(0,positions[j])+e.new_text+current.slice(positions[j]+e.old_text.length);
        req(eq(hash(current),norm(e.after_record)),tag+".after-record");
        let restored=current;
        for(let j=positions.length-1;j>=0;j--){const p=positions[j]+j*(e.new_text.length-e.old_text.length);req(restored.slice(p,p+e.new_text.length)===e.new_text,tag+".inverse-span."+j);restored=restored.slice(0,p)+e.old_text+restored.slice(p+e.new_text.length);}
        req(restored===prior,tag+".exact-reverse");
      }
      req(current===body(st.after),label+".after");
    }
    req(current===body(d.after),"inverse."+d.role+".whole-after");
  }
  req(V.mathematical_source_changes===0&&V.audit_source_changes===0&&V.old_gate_replays===0&&V.actual_native_invocations===0,"inverse.operation-boundary");
  const S=json(runtime["scope.json"]),C=body(runtime["foundation222.py"]),B=json(runtime["run-binding.inactive.json"]);
  const A=json(I.api),O=json(I.output_contract),T=json(I.type_closure),P=json(runtime["authority/foundation222-handoff.original.json"]),M=json(runtime["authority/foundation222-targets.json"]);
  const count={fresh_modules:2,new_full_endpoints:9,explicit_arguments:222,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:4,initial_context_objects:1,initial_context_files:6,final_context_objects:3,final_context_files:8,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:222,supplemental_explicit_arguments:0,full_audit_examples:9};
  req(eq(S.counts,count)&&eq(A.counts,count)&&eq(O.counts,count)&&eq(T.counts,count),"fixed.two-nine-222-six.counts");
  req(S.schema==="p196-foundation222-strict-foundation-spec-v1"&&S.status==="INACTIVE_SOURCE_ONLY_EXACT_222_PENDING_NATIVE","scope.inactive-schema");
  req(eq(JSON.parse(C.match(/^SPEC = (.+)$/m)[1]),{bytes:runtime["scope.json"].bytes,sha256:runtime["scope.json"].sha256,git_blob:runtime["scope.json"].computed_git_blob}),"controller.scope-pin");
  req(eq(JSON.parse(C.match(/^COUNTS = (.+)$/m)[1]),count),"controller.counts");
  req(P.schema==="p196-next-foundation222-source-reviewed-v1"&&P.status==="INDEPENDENT_SOURCE_REVIEW_CLOSED_RESERVED_AFTER177_NOT_ACTIVATED"&&P.all_candidate_source_review_complete===true,"closed.authoritative-source-packet");
  req(runtime["authority/foundation222-handoff.original.json"].computed_git_blob==="7dd6d64787eaf1dd2145ed4c94cbb958a04af35d","closed.packet-pin");
  req(S.source_control.prior_proposal_record.git_blob==="47ec39aed815a8d6f8610181647a704a7d9c2605","original.proposal-retained");
  const original=json(S.source_control.prior_proposal_record);
  req(eq(original.modules,P.modules)&&eq(original.scope,P.scope)&&eq(original.context,P.context),"source-review-successor.changed-no-source-interface");
  req(Object.values(P.native_bindings).every(v=>v===null),"source-packet.no-native-binding");
  req(eq(P.scope,{fresh_modules:2,public_endpoints:9,explicit_arguments:222,strict_stages:6,order:S.targets.map(r=>r.module),accepted_dependencies_recompile:0}),"exact.handoff-scope");
  const AR=json(runtime["authority/source-author-reproduction.original.json"]),PR=json(runtime["authority/source-independent-reproduction.original.json"]),RR=json(runtime["authority/source-independent-report.original.json"]);
  req(AR.status==="SOURCE_ONLY_UNCOMPILED"&&AR.independent==="PENDING387"&&AR.native===0,"historical.author-pending-annotation-preserved");
  req(PR.schema==="p196-independent-high17-one-branch-reproduction-v1"&&PR.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&PR.checks===1180&&PR.findings===22&&PR.native===0,"closed.peer-reproduction-reused");
  req(RR.schema==="p196-independent-high17-one-branch-v1"&&RR.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&RR.check_count===1180&&RR.finding_count===22&&RR.performed.native===0,"closed.peer-report-reused");
  req(eq(M.targets,S.targets)&&eq(M.source_review_references,P.reviews)&&eq(S.source_control.source_review_references,P.reviews),"selected.targets-and-review-references");
  req(eq(M.source_packet,norm(runtime["authority/foundation222-handoff.original.json"]))&&M.source_review_complete===true,"metadata.closed-source-selection");
  req([M.current_execution,M.current_carrier,M.current_runtime_materialization,M.current_foundation_copy,M.current_native_acceptance].every(x=>x===null),"metadata.future-current-null");
  const NAMES=["P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts","P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched"],ARITIES=[[32,15,19,29,30,20,20],[29,28]];
  req(eq(S.targets.map(r=>r.module),NAMES)&&eq(S.targets.map(r=>r.audit_example_arities),ARITIES),"target.order-and-full-arities");
  req(S.targets.reduce((n,r)=>n+r.primary_explicit_arguments,0)===222,"target.argument-sum");
  const parseCode=body(V.selected_metadata_derivation.code),derive=Function(parseCode+";return deriveFoundation222Targets;")();
  const derived=derive(P,U);
  for(let i=0;i<derived.length;i++)derived[i].context_audit="ImportedAudits/Foundation222_"+String(i+1).padStart(2,"0")+".lean";
  req(eq(derived,S.targets),"independent-byte-derived-complete-target-table");
  function parsedHeader(text,lead){
    let p=lead.length,args=[];if(!text.startsWith(lead))throw Error("Wrong header lead");
    while(/\s/.test(text[p]||""))p++;
    while(text[p]==="("){const start=++p;let d=1;while(p<text.length&&d){if(text[p]==="(")d++;else if(text[p]===")")d--;p++;}if(d)throw Error("Unbalanced binder");const b=text.slice(start,p-1);let q=0,k=-1;for(let j=0;j<b.length;j++){if(b[j]==="(")q++;else if(b[j]===")")q--;else if(b[j]===":"&&q===0){k=j;break;}}if(k<0)throw Error("Missing type");const type=b.slice(k+1).trim();for(const name of b.slice(0,k).trim().split(/\s+/))args.push({name,type});while(/\s/.test(text[p]||""))p++;}
    if(text[p]!==":")throw Error("Missing result");return {args,result:text.slice(p+1).trim()};
  }
  for(let i=0;i<S.targets.length;i++){
    const r=S.targets[i],original=P.modules[i],src=body(runtime[r.source.path]),aud=body(runtime[r.audit.path]),meta=json(runtime[r.source_metadata.path]),label="target."+i;
    req(src===original.source.raw&&aud===original.audit.raw&&body(runtime[r.source_metadata.path])===original.metadata.raw,label+".exact-mathematical-originals");
    req(eq(norm(r.source),hash(src))&&eq(norm(r.audit),hash(aud))&&eq(norm(r.source_metadata),hash(original.metadata.raw)),label+".exact-byte-pins");
    req(eq(meta.endpoints,original.interfaces)&&meta.module===r.module&&meta.native===0,label+".original-interface-metadata");
    req(eq([...src.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"])&&eq([...aud.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[r.module]),label+".strict-imports");
    req(eq([...src.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]),[r.module])&&eq([...src.matchAll(/^end (\S+)$/gm)].map(m=>m[1]),[r.module]),label+".exact-query-namespace");
    req(eq([...src.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),r.source_query_tokens)&&eq([...aud.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),r.endpoints),label+".original-query-sets");
    req(eq(r.source_query_tokens.map(n=>r.module+"."+n),r.source_axiom_endpoints)&&eq(r.source_axiom_endpoints,r.endpoints)&&r.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED",label+".qualified-observed-endpoints");
    req(!/\b(?:sorry|admit)\b/.test(src+aud)&&!/^\s*(?:axiom|unsafe)\b/m.test(src+aud),label+".no-proof-escape");
    req([...aud.matchAll(/^example(?:\s|$)/gm)].length===r.audit_examples&&r.audit_examples===ARITIES[i].length,label+".all-full-audits");
    req(r.prior_native_attempts===0&&r.source_native_acceptance===null&&r.supplemental_statements.length===0,label+".source-only-no-supplements");
    for(let j=0;j<r.full_statements.length;j++){
      const f=r.full_statements[j],p=original.interfaces[j],tag=label+".endpoint."+j,ph=parsedHeader(f.public_header,"theorem "+p.name),ah=parsedHeader(f.full_header,"example"),clean=x=>x.replace(/\s+/g," ").trim();
      req(f.endpoint===r.module+"."+p.name&&f.explicit_arguments===ARITIES[i][j]&&f.explicit_arguments===p.arity,tag+".full-arity");
      req(f.public_header===p.header.trimEnd()&&f.return_type===p.return_type&&ph.result===p.return_type,tag+".literal-public-type");
      req(eq(f.argument_names,p.arguments)&&eq(ph.args,f.arguments),tag+".all-typed-binders");
      for(let k=0;k<f.arguments.length;k++)req(f.arguments[k].name===p.arguments[k]&&ah.args[k].name===f.arguments[k].name&&clean(ah.args[k].type)===clean(f.arguments[k].type),tag+".binder."+k);
      req(clean(ah.result)===clean(f.return_type),tag+".full-audit-return-type");
      req(src.split(f.public_header+" := by").length-1===1&&aud.split(f.full_block).length-1===1&&aud.split(f.full_header+f.header_delimiter).length-1===1,tag+".literal-full-blocks");
      req(f.full_call===f.endpoint+" "+p.arguments.join(" ")&&f.full_call_token===f.endpoint&&f.full_call_resolved_endpoint===f.endpoint&&aud.split("  exact "+f.full_call+"\n").length-1===1,tag+".every-argument-applied");
    }
    const peerRole=i===0?"foundation_forward":"matched",reportRole=i===0?"forward":"matched",authorRole=i===0?"forward165":"older57";
    req(eq(norm(PR.current[peerRole].source),norm(r.source))&&eq(norm(PR.current[peerRole].audit),norm(r.audit))&&eq(norm(RR.current[reportRole].source),norm(r.source))&&eq(norm(RR.current[reportRole].audit),norm(r.audit))&&eq(norm(AR.current_sources[authorRole]),norm(r.source)),label+".closed-review-exact-source-roles");
  }
  req(eq(S.infrastructure,[])&&eq(S.foundation_context,{[S.foundation.context_source]:S.foundation.source,[S.foundation.context_object]:S.foundation.object}),"foundation.only-exact-pair");
  req(S.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&S.foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&S.foundation_authority.record.git_blob==="13e2d761d4eebec5942198e0fe67983e635ff06e","foundation.accepted-source-object-authority");
  const initial=[S.foundation.context_source,S.foundation.context_object,...S.targets.flatMap(r=>[r.context_source,r.context_audit])];
  req(eq(S.dependency_closure.initial_context_paths,initial)&&new Set(initial).size===6&&S.dependency_closure.final_object_paths.length===3,"strict.context1-2-to1-6-to3-8");
  req(eq(S.dependency_closure.nodes,[S.foundation.module,...NAMES])&&S.dependency_closure.edges.every(e=>e.to===S.foundation.module)&&S.dependency_closure.edges.length===2,"dependency.no177-or77");
  req(eq(S.fixed_input_files,S.targets.flatMap(r=>[r.source,r.audit])),"fixed.all-four-new-texts");
  for(const row of S.authority_files)req(eq(norm(row.record),norm(runtime[row.path])),"authority.exact-runtime-file."+row.path);
  req(S.authority_files.length===10&&S.helpers.length===2,"runtime.authority-helper-counts");
  req(runtime["helpers/standalone_gate.py"].computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"&&runtime["helpers/export_stage_bytes.py"].computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91","literal.engine-and-exporter");
  req(S.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&S.runtime.regular_file_count===4672&&S.exact_runtime_zip_record.git_blob==="8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"&&S.exact_runtime_zip_record.bytes===563141676,"literal.R95-runtime");
  req(eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}),"cumulative.group1200-prior0");
  req(S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.per_audit_wall_seconds===60,"finite.nominal-and-native-resource-limits");
  req(C.includes('wall = min(wall, caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall))')&&C.includes('cpu = min(cpu, caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu))')&&C.includes('"prior_wall_seconds": 0, "prior_cpu_seconds": 0'),"literal.aggregate-budget-code");
  req(eq(S.allowed_axioms,["Classical.choice","Quot.sound","propext"]),"ordinary.axiom-allowlist");
  req(B.schema===A.binding.schema&&B.schema==="p196-foundation222-run-binding-v1"&&B.state==="INACTIVE_SOURCE_ONLY_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION"&&B.supplier_mode==="COPY_ONE_FOUNDATION_BUILD_222","inactive.binding-contract");
  req(eq(Object.keys(B).sort(),[...A.binding.keys].sort())&&Object.keys(B).length===23,"binding.exact23-fields");
  req(A.binding.current_null_fields.length===14&&A.binding.current_null_fields.every(k=>B[k]===null),"binding.all14-current-null");
  req(eq(norm(B.controller_record),norm(runtime["foundation222.py"]))&&eq(norm(B.scope_record),norm(runtime["scope.json"])),"inactive.selected-pins");
  req(C.includes('binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_222"')&&A.binding.active_state==="ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_222"&&C.includes('binding["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_222"'),"active.predicate-and-api-match");
  req(C.includes('os.environ.get("GITHUB_SHA") == binding["source_commit"]')&&C.includes('os.environ.get("GITHUB_JOB") == binding["job_name"]')&&C.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'),"current.execution-environment-joins");
  req(A.direct_input_files.length===3&&eq(A.direct_input_files,["foundation-context/P196/Foundations/LychrelDigitSums.lean","foundation-context/P196/Foundations/LychrelDigitSums.olean","foundation-copy.original.json"]),"direct.exact-three-inputs");
  req(S.foundation_copy_contract.schema==="p196-foundation222-foundation-copy-v1"&&eq(A.copy_contract,S.foundation_copy_contract)&&A.copy_contract.required_fields.length===30,"copy.exact30-interface");
  const requiredCopy=["current_carrier_fully_authenticated","current_context_fully_authenticated","current_runtime_fully_authenticated","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","historical_archive_extractions","current_native_prior_attempts"];
  for(const k of requiredCopy)req(C.includes('copy["'+k+'"] == 0')||C.includes('copy["'+k+'"] is True'),"copy.operative."+k);
  req(C.includes('pin(copy["current_carrier_record"]) == pin(b["current_carrier_record"])')&&C.includes('g.require_identity(self.carrier_record, b["current_carrier_record"], "whole current carrier")')&&C.includes('self.protected_unchanged(full=True)'),"current.physical-carrier-and-immutable-input-checks");
  const nativeNames=[];for(const phase of ["before-native","after-native"]){for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeNames.push("stages/compiler-"+phase+"/"+f);nativeNames.push("compiler-"+phase+".json");}
  const stages=Array.from({length:2},(_,i)=>["compile","replay","audit"].map((x,j)=>String(3*i+j+1).padStart(2,"0")+"-"+x)).flat();
  for(const stage of stages){for(const f of ["started.json","process-result.json","stdout.bin","stderr.bin"])nativeNames.push("stages/"+stage+"/"+f);nativeNames.push("stage-inputs/"+stage+".json","stage-results/"+stage+".json");}
  nativeNames.push("foundation222-foundation-validation.json","foundation222-acceptance.json","attempt-result.json");
  req(eq(A.output.native_raw_members,nativeNames)&&nativeNames.length===49&&new Set(nativeNames).size===49,"native.exact49-derived-members");
  req(eq(A.output.derivation,{native_stage_files:36,compiler_files:10,extra_receipts:3})&&eq(S.output_contract.native_stage_prefixes,stages),"native.derivation36-plus10-plus3");
  req(eq(O.native_output,A.output)&&S.exporter_limits.raw_export_max_files===49&&S.exporter_limits.raw_export_chunk_bytes===32768,"output-contract-exact-export-cap");
  req(C.includes('for kind in ("compile", "replay", "audit"):')&&C.includes('observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")')&&C.includes('finally:\n                    self.export("stage", name)'),"six.serial-fresh-triples-with-finally-export");
  req(C.includes('self.observed_compiler("before-native")')&&C.includes('self.observed_compiler("after-native")')&&C.includes('len(self.stage_records) == 6')&&C.includes('all(r["status"] == "PASS" for r in self.stage_records)'),"both.compiler-observations-and-all-six-pass");
  req(C.includes('set(observations["compile"]) == set(row["source_axiom_endpoints"])')&&C.includes('set(observations["audit"]) == set(row["endpoints"])')&&C.includes('observations["compile"][endpoint] == observations["audit"][endpoint]'),"source-and-full-audit-axiom-equality");
  req(C.includes('self.accepted[row["module"]] = {')&&C.indexOf('self.accepted[row["module"]] = {')>C.indexOf('for kind in ("compile", "replay", "audit"):'),"acceptance.only-after-complete-module-triple");
  for(const [k,v]of Object.entries({fresh_module_count:2,fresh_full_endpoint_count:9,fresh_explicit_arguments:222,fresh_primary_explicit_arguments:222,fresh_supplemental_explicit_arguments:0,fresh_full_audit_examples:9,fresh_source_compilations:2,fresh_same_object_replays:2,fresh_full_imported_audits:2,final_context_objects:3,final_context_files:8}))req(C.includes('"'+k+'": '+v),"emitted.acceptance."+k);
  for(const [key,literal]of Object.entries({validation_schema:"p196-foundation222-foundation-validation-v1",acceptance_schema:"p196-foundation222-scoped-acceptance-v1",attempt_schema:"p196-foundation222-attempt-v1",acceptance_status:"FOUNDATION222_NINE_ENDPOINTS_ACCEPTED",failure_status:"FAILED_NO_FULL_FOUNDATION222_ACCEPTANCE",attempt_marker:"FOUNDATION222_ATTEMPT",failure_marker:"FOUNDATION222_FAILURE"}))req(A.output[key]===literal&&C.includes(literal),"emitted."+key);
  for(const k of ["validation_member","acceptance_member","attempt_member"])req(C.includes('self.export("required", "'+A.output[k]+'")'),"required.raw."+k);
  req(C.includes('len(self.raw_exporter.completed) == 49')&&C.includes('not self.raw_exporter.missing_members'),"success.original-export-completeness");
  req(C.includes('"partial_object_presence_is_not_acceptance": True')&&C.includes('"completed_prefix_requires_separate_root_and_peer_admission": failure is not None')&&O.failure_semantics.present_objects_are_not_acceptance===true&&O.failure_semantics.completed_prefix_requires_separate_root_and_peer_admission===true,"failure.no-partial-batch-success");
  req(A.output.separate_host_originals.length===2&&!nativeNames.includes("receipts/current-component-binding.json")&&!nativeNames.includes("receipts/foundation-copy.original.json")&&A.output.separate_host_prefix===null&&A.output.separate_host_transfer_ids===null,"separate.two-host-originals-unbound");
  req(eq(A.selected,{controller:runtime["foundation222.py"],scope:runtime["scope.json"],inactive:runtime["run-binding.inactive.json"]})&&eq(O.selected,A.selected),"api.selected-exact-pins");
  req(A.class_name==="Foundation222"&&A.constructor==="Foundation222(spec, spec_raw, binding, binding_raw)"&&C.includes("class Foundation222(g.StandaloneGate):")&&C.includes("gate = Foundation222(spec, spec_raw, binding, binding_raw)")&&A.work_directory===S.paths.work_directory,"api.actual-class-and-constructor");
  req(T.targets.length===2&&T.targets.every((r,i)=>eq(r.full_statements,S.targets[i].full_statements)),"type-closure.all-full-interfaces");
  req([S.future_current_execution,S.future_carrier_authority,S.future_foundation_copy,A.current_carrier,A.current_runtime_materialization,A.current_foundation_copy,A.current_execution,A.current_output,A.current_native_acceptance,O.current_execution,O.current_carrier,O.current_output,O.current_native_result,T.current_native_result].every(v=>v===null),"all.future-runtime-output-acceptance-null");
  req(Object.values(A.operations).every(v=>v===0)&&Object.values(I.operations).every(v=>v===0),"no-native-actual-decoder-fixture-provider-old-gates");
  req(A.syntax_qualification.python_processes_started===0&&A.syntax_qualification.lean_invocations===0,"syntax-inspection-qualification");
  req(!C.includes("RelaxedNinePrefixOneWitness")&&!C.includes("NongrowingNineColumn")&&!C.includes("FIVE177_TRIPLES")&&!C.includes("TWELVE_ENDPOINTS_ACCEPTED"),"no-donor-target-scope-leak");
  const failed=checks.filter(c=>!c.pass);
  return {schema:"p196-foundation222-native-source-checks-v1",status:failed.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_FOUNDATION222_NATIVE_UNRUN",selected:A.selected,scope:{modules:2,endpoints:9,arguments:222,stages:6,native_raw:49,separate_host_raw:2,context:"1/2 -> 1/6 -> 3/8"},source_packet:norm(runtime["authority/foundation222-handoff.original.json"]),inverse:I.inverse.record,checks,failed_checks:failed,operations:{new_source_checker_invocations:1,old_gate_invocations:0,native:0,actual_reader:0,decoder:0,fixture:0,archive:0,original_log:0,refs:0},qualification:"New source/data/inverse gate only. No Python module, Lean compiler, native process, actual-output reader, decoder, fixture, old mathematical review or provider original is invoked. Source compilation and native acceptance remain pending genuine future execution.",check_count:checks.length};
}