"use strict";
function reviewCriticalAncestry3Source(I,U) {
  const checks=[];
  function ok(value,label){checks.push({label,pass:!!value});if(!value)throw Error(label);}
  function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
  function eq(a,b,label){ok(JSON.stringify(canon(a))===JSON.stringify(canon(b)),label);}
  function pin(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.computed_git_blob};}
  function authenticate(raw,p,label){const got=pin(U.rawIdentity(U.utf8Encode(raw)));eq(got,pin(p),label);return got;}
  function count(raw,needle){return raw.split(needle).length-1;}
  ok(I.schema==="p196-critical-ancestry3-root-source-input-v1","complete source input schema");
  const F=I.source_files;
  const fixed={
    controller:"b9b2bc84d84000076dd5ae0182e6e7ce0e767464",
    scope:"e0a1225ace0de40d1951a16058f9a1fc9fba61eb",
    inactive:"d21657b1df0faacb9db44839eab82a5d9d1cbaa3",
    "authority/foundation-copy-authority.json":"13e2d761d4eebec5942198e0fe67983e635ff06e",
    "authority/admitted25-root.original.json":"d06efefc91a98e9d7b1c8c749182c71212160a20",
    "authority/admitted25-peer.original.json":"83e03790f12e871829dafa96089164fc71929158",
    "authority/ancestry3-handoff.original.json":"d5417634eabe94c0a7ed151a0684a4ecfee989b8",
    "helpers/standalone_gate.py":"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
    "helpers/export_stage_bytes.py":"690777b2d99c3ea6284581dbe5f4f1c423d58e91",
    donor_controller:"a02502cb75274abeedab9f8bde82592fed8675a0",
    donor_scope:"7e1852c933a6c9db6e76d712cbcadd9e88443432"
  };
  eq(Object.keys(F).sort(),Object.keys(fixed).sort(),"exact complete source/authority/helper closure");
  for(const [name,sha] of Object.entries(fixed)){
    const rec=authenticate(F[name].raw,F[name].record,"whole original "+name);
    ok(rec.git_blob===sha,"selected immutable identity "+name);
  }
  const S=JSON.parse(F.scope.raw), B=JSON.parse(F.inactive.raw), C=F.controller.raw;
  const H=JSON.parse(F["authority/ancestry3-handoff.original.json"].raw);
  const A=JSON.parse(F["authority/foundation-copy-authority.json"].raw);
  const R=JSON.parse(F["authority/admitted25-root.original.json"].raw);
  const P=JSON.parse(F["authority/admitted25-peer.original.json"].raw);
  const D=JSON.parse(F.donor_scope.raw);
  ok(S.schema==="p196-critical-ancestry3-strict-foundation-spec-v1","strict component schema");
  ok(S.status==="SOURCE_ONLY_INACTIVE_NO_CURRENT_FOUNDATION_COPY","source-only status");
  eq(S.infrastructure,[],"no extra infrastructure compiler");
  eq(S.allowed_axioms,["Classical.choice","Quot.sound","propext"],"only standard allowed axioms");
  eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"unchanged finite native caps");
  eq(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"no previous ancestry3 native attempt");
  eq(S.runtime,A.runtime,"historical authority and selected runtime identical");
  eq(S.runtime,D.runtime,"literal previously selected R95 runtime contract");
  ok(S.limits.virtual_memory_bytes===8589934592&&S.limits.threads===1&&S.limits.one_cpu===true&&S.limits.default_stack_unchanged===true,"8GiB one thread default stack");
  ok(S.limits.per_audit_wall_seconds===60&&S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800,"finite audit and overall envelope");
  const expectedCounts={fresh_modules:3,new_full_endpoints:6,explicit_arguments:27,source_compiles:3,same_object_replays:3,full_audit_files:3,native_stages:9,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:6,initial_context_objects:1,initial_context_files:8,final_context_objects:4,final_context_files:11,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:27,supplemental_explicit_arguments:0,full_audit_examples:6};
  eq(S.counts,expectedCounts,"exact strict1/2 to1/8 to4/11 scope");
  const literalCounts=JSON.parse(C.match(/^COUNTS = (\{.*\})$/m)[1]);
  eq(literalCounts,S.counts,"controller counts equal complete fixed scope");
  const literalSpec=JSON.parse(C.match(/^SPEC = (\{.*\})$/m)[1]);
  eq(literalSpec,pin(F.scope.record),"controller authenticates this complete scope");
  eq(pin(B.controller_record),pin(F.controller.record),"inactive binding exact controller");
  eq(pin(B.scope_record),pin(F.scope.record),"inactive binding exact scope");
  ok(B.state==="INACTIVE_SOURCE_ONLY_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION","inactive binding cannot activate");
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"])ok(B[key]===null,"unbound future "+key);
  for(const key of ["future_current_execution","future_carrier_authority","future_foundation_copy"])ok(S[key]===null,"fixed scope future field "+key);
  ok(A.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"&&A.status==="EXISTING_ACCEPTED_R95_FOUNDATION_SOURCE_OBJECT_BINDING_NO_CURRENT_COPY","genuine historical Foundation authority schema/status");
  ok(R.schema==="p196-root179-original317-scoped-native-admission-v1"&&R.status==="ROOT_SCOPED_NATIVE_ACCEPTANCE","genuine Root accepted25 schema/status");
  ok(P.schema==="p196-original317-independent-native-review-v1"&&P.status==="PASS_SCOPED_NATIVE4_FULL5_69","genuine peer accepted25 schema/status");
  eq(S.foundation_authority.admitted_parent,A.admitted_parent,"existing admitted parent context");
  eq(S.foundation_authority.compact_record,A.compact_record,"exact retained compact identity");
  eq(S.foundation_authority.record,B.foundation_authority,"inactive historical authority identity");
  authenticate(F["authority/foundation-copy-authority.json"].raw,S.foundation_authority.record,"scope authenticates genuine Foundation authority");
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"]){eq(R[k],A.admitted_parent[k],"Root historical "+k);eq(P.original_execution[k],A.admitted_parent[k],"peer historical "+k);}
  eq(R.retained_context,P.final60_context,"complete old60 context agreement without native rerun");
  ok(Object.keys(R.retained_context).length===60&&Object.keys(P.final25_objects).length===25,"existing accepted25 context cardinalities");
  const foundation=S.foundation;
  ok(foundation.module==="P196.Foundations.LychrelDigitSums","single existing dependency");
  eq(pin(foundation.source),pin(A.source),"historically bound exact Foundation source");
  eq(pin(foundation.object),pin(A.object),"historically bound exact Foundation object");
  ok(pin(foundation.source).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&pin(foundation.object).git_blob==="63f80c5d3211e3835241337b7622593246519fb3","no same-name substitution");
  eq(S.foundation_context,{[foundation.context_source]:foundation.source,[foundation.context_object]:foundation.object},"only two Foundation input files");
  for(const [path,rec] of Object.entries(S.foundation_context)){eq(pin(R.retained_context[path]),pin(rec),"Root source/object binding "+path);eq(pin(P.final60_context[path]),pin(rec),"peer source/object binding "+path);}
  eq(pin(P.final25_objects[foundation.module]),pin(foundation.object),"accepted exact object binding");
  ok(A.current_carrier===null&&A.current_copy_receipt===null&&R.canonical_ledger_written===false,"no invented current copy or canonical admission");
  const names=["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor","P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction","P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"];
  eq(S.targets.map(t=>t.module),names,"exact dependency order");
  eq(H.modules.map(t=>t.module),names,"complete original handoff order");
  eq(S.targets.map(t=>t.full_statements.map(f=>f.explicit_arguments)),[[6,6],[5,5,0],[5]],"six full endpoint arities including nullary theorem");
  eq(S.dependency_closure.nodes,[foundation.module,...names],"strict four-module semantic closure");
  eq(S.dependency_closure.edges,names.map((name,i)=>({from:name,to:i?names[i-1]:foundation.module})),"exact sequential imports");
  ok(S.dependency_closure.old_native_stages===0&&S.dependency_closure.other24_parent_objects_installed===0,"old proof work remains zero");
  let args=0,full=0;const fixedPaths=[];
  for(let i=0;i<3;i++){
    const t=S.targets[i],m=H.modules[i],src=m.source.raw,audit=m.imported_audit.raw;
    authenticate(src,t.source,"new literal source "+t.module);
    authenticate(audit,t.audit,"new literal audit "+t.module);
    eq(pin(t.source),pin(m.source.pin),"handoff source "+t.module);
    eq(pin(t.audit),pin(m.imported_audit.pin),"handoff audit "+t.module);
    const imports=[...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
    eq(imports,[i?names[i-1]:foundation.module],"source import closure "+t.module);
    eq(imports,t.imports,"manifest imports "+t.module);
    eq([...audit.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),[t.module],"audit imports compiled target "+t.module);
    ok(!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(src+"\n"+audit),"no proof holes or new unjustified axiom "+t.module);
    eq([...src.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),t.source_print_names,"source axiom queries "+t.module);
    eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),t.audit_axiom_endpoints,"imported audit axiom queries "+t.module);
    eq(t.endpoints,m.endpoints.map(e=>e.name),"all original public endpoints "+t.module);
    eq(t.source_axiom_endpoints,t.endpoints,"source endpoint query coverage "+t.module);
    eq(t.audit_axiom_endpoints,t.endpoints,"imported endpoint query coverage "+t.module);
    eq(t.supplemental_statements,[],"no synthetic supplemental theorem "+t.module);
    ok([...audit.matchAll(/^example(?:\s|$)/gm)].length===m.full_endpoint_count,"full imported example count "+t.module);
    for(let j=0;j<t.full_statements.length;j++){
      const f=t.full_statements[j],e=m.endpoints[j];
      eq(f.public_header,e.complete_public_header,"original full public header "+f.endpoint);
      eq(f.full_block,e.literal_imported_example,"original full imported caller "+f.endpoint);
      eq(f.explicit_arguments,e.explicit_arguments,"original explicit arity "+f.endpoint);
      ok(count(src,f.public_header+" := by")===1,"unique original theorem "+f.endpoint);
      ok(count(audit,f.full_block)===1&&count(audit,f.full_header+f.header_delimiter)===1&&count(audit,f.full_call)===1,"unique complete caller "+f.endpoint);
      args+=f.explicit_arguments;full++;
    }
    fixedPaths.push(t.source.path,t.audit.path);
  }
  ok(args===27&&full===6,"full27 argument total and six endpoints");
  eq(S.fixed_input_files.map(f=>f.path),fixedPaths,"exact six fixed Lean/audit files");
  eq(S.dependency_closure.initial_context_paths,[foundation.context_source,foundation.context_object,...S.targets.flatMap(t=>[t.context_source,t.context_audit])],"all eight initial paths");
  eq(S.dependency_closure.final_object_paths,[foundation.context_object,...S.targets.map(t=>t.context_object)],"all four final objects");
  const actual=H.modules[2].source.raw;
  for(const span of ["by_cases hNine : L = 9","columnSum_symmetric d 9 0","cases t with","decimalLength 196 = 3","DecimalWidthGrowth.numeric196_width_bounds t","representation_next (orbit 196 t) e q W he","same_width_step_eq_iff_pair_sums","nine_column_prefix_impossible q W hq hOldWidth"])ok(actual.includes(span),"actual196 boundary/composition "+span);
  for(const text of ['check_binding(binding, spec)','require(exact_paths(self.inputs) == expected_inputs','copy["current_carrier_fully_authenticated"] is True','copy["compact_fully_authenticated"] is True','copy["project_objects_installed"] == 1','copy["other_parent_project_objects_installed"] == 0','g.require_identity(self.carrier_record, b["current_carrier_record"]','self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)','for kind in ("compile", "replay", "audit")','observations["compile"] == observations["audit"]','len(self.accepted) == 3 and len(self.objects) == 4 and len(final) == 11','len(self.stage_records) == 9','len(self.raw_exporter.completed) == 67'])ok(C.includes(text),"new controller boundary "+text);
  ok(C.indexOf('self.prepare()\n        self.observed_compiler("before-native")')>=0,"copy authentication before all native stages");
  ok(C.includes('"completed_prefix_requires_separate_root_and_peer_admission": failure is not None'),"partial prefix never automatic admission");
  ok(C.includes('"accepted_dependency_compiles": 0')&&C.includes('"accepted_dependency_replays": 0')&&C.includes('"accepted_dependency_audits": 0'),"copy-only accepted dependency policy");
  eq(S.output_contract.native_stage_prefixes,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit","07-compile","08-replay","09-audit"],"exact nine future stages");
  ok(S.output_contract.success_raw_members===67&&S.exporter_limits.raw_export_max_files===67&&S.exporter_limits.raw_export_chunk_bytes===32768,"bounded67 future native originals");
  eq(S.output_contract.extra_native_members,["critical-ancestry3-foundation-validation.json","critical-ancestry3-acceptance.json","attempt-result.json"],"separate validation acceptance and attempt originals");
  return {schema:"p196-critical-ancestry3-root-source-review-v1",status:"PASS_FOCUSED_SOURCE_CONTRACT_REVIEW_NATIVE_UNRUN",checks,check_count:checks.length,failures:0,selected:{controller:pin(F.controller.record),scope:pin(F.scope.record),inactive:pin(F.inactive.record)},mathematical_scope:{modules:names,full_endpoints:6,explicit_arguments:27,stages:9,only_old_dependency:foundation.module,old_native_reruns:0},findings:["Exact source, imported audit, endpoint arguments and sequential dependency closure preserved from the existing handoff.","Historical Root and peer admission bind the sole Foundation source/object to the exact R95 runtime; no current carrier or copy is asserted.","Actual196 statement retains Canonical and width>=9, handles width9 symmetry and t=0 separately, and joins the same predecessor to the generic first-nine obstruction.","Controller authenticates a genuine current copy before three ordered compile/replay/full-audit triples; partial output is not automatic acceptance."],qualification:"Source contract and literal control-flow inspection only. Python execution, Lean compilation, kernel replay, axiom observations, current copy custody and independent component review remain outstanding.",operations:{focused_source_review:1,old_review_replays:0,old_proof_replays:0,native:0,provider_originals:0,activation:0}};
}

