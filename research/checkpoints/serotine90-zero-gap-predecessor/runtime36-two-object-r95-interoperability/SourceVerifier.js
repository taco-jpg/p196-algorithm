function verifyTwoObjectInteroperabilitySource(input) {
  "use strict";
  const U=new Function(input.byte_utility+";return P196RawDataBytes;")();
  const checks=[];
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
  const ident=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  function check(name,ok){checks.push({name,status:ok?"PASS":"FAIL"});if(!ok)throw Error(name);}
  const files=new Map(input.files.map(f=>[f.relative,f]));
  const body=p=>{if(!files.has(p))throw Error("Missing "+p);return files.get(p).body;};
  const rec=p=>pin(files.get(p).record);
  const json=p=>JSON.parse(body(p));
  check("complete17files",files.size===17&&input.files.length===17);
  for(const f of input.files) {
    check("complete-body:"+f.relative,same(pin(ident(f.body)),pin(f.record)));
    if(f.before)check("complete-before:"+f.relative,same(pin(ident(f.before.body)),pin(f.before.record)));
  }
  check("whole-parent-scope",same(pin(ident(input.parent_scope.body)),pin(input.parent_scope.record))
    &&input.parent_scope.record.computed_git_blob==="91664476534743807d20ef0f4ea3378332e1b5e3");
  check("whole-prior311",same(pin(ident(input.previous311_admission.body)),pin(input.previous311_admission.record))
    &&input.previous311_admission.record.computed_git_blob==="71548e7da701beb3bd17bc43ed9b44ceedb27fab");
  const spec=json("interop-spec.json"),binding=json("run-binding.inactive.json"),code=body("interoperability.py");
  const old=JSON.parse(input.parent_scope.body),prior=JSON.parse(input.previous311_admission.body);
  const hand=json("provenance/R95InteroperabilityInputs.json");
  const acceptance=U.parseLosslessJSON(body("parent/continuation-acceptance.json")).value;
  const root=json("parent/root-admission.json"),peer=json("parent/independent-review.json");
  check("unchanged-c7b3-engine",rec("helpers/standalone_gate.py").git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  check("unchanged690-exporter",rec("helpers/export_stage_bytes.py").git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91");
  check("unchanged033d-provenance",rec("provenance/R95InteroperabilityInputs.json").git_blob==="033d1ef9ad833a2cbf22567fdbe8501084615d74");
  check("same-R95-runtime-and-limits",same(spec.runtime,old.runtime)&&same(spec.limits,old.limits)
    &&spec.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
    &&spec.runtime.regular_file_count===4672);
  check("exact2replay2audit-full8-68",spec.counts.object_replays===2&&spec.counts.full_audit_files===2
    &&spec.counts.full_endpoints===8&&spec.counts.explicit_arguments===68&&spec.counts.native_stages===4
    &&spec.counts.source_compiles===0&&spec.counts.dependency_replays===0&&spec.mathematical_credit===0);
  check("current-execution-remains-unbound",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","input_root","runtime_root","parent_context_root","whole_current_carrier_custody"]
    .every(k=>binding[k]===null&&spec.future_current_execution[k]===null)
    &&binding.state==="INACTIVE_ADMITTED317_PARENT_CURRENT_JOB_AND_LOCAL_INPUTS_UNBOUND");
  check("known-parent-is-exact317",binding.parent.source_commit==="103f220a8b01f6adac22aab770041b0fb2965356"
    &&binding.parent.base_commit==="aef991d88fea5717eea4c0caec130141e3aef7d3"
    &&binding.parent.run_id===52043087589&&binding.parent.job_id===160916187701
    &&binding.parent.attempt===1&&binding.parent.artifact_id===17949691791
    &&same(binding.parent,spec.admitted_parent));
  check("317archive-two-field-pin-no-inventedGit",same(binding.parent.carrier_record,
    {bytes:4717784413,sha256:"c97b4bc39b15e922df9d847a141620c3e84dd252813e55c384ecc8c297d75d79"})
    &&code.includes('checked_archive(parent["carrier_record"], "parent carrier")')
    &&code.includes('g.require_identity(self.carrier_record, b["carrier_record"], "whole future carrier")'));
  check("317binding-known-artifact-only",same(binding.parent.carrier_binding_record,
    {bytes:212644,sha256:"43dcebf57d6450e478c3c51cb1171d684aed4f92c15d30e4a18f0a5cbd341712",git_blob:"1e013147edc41c8c3a235ac1ab647c87609a3cf6"})
    &&!files.has("parent/carrier-binding.json"));
  for(const [p,key] of [["parent/continuation-acceptance.json","acceptance_record"],
                       ["parent/root-admission.json","root_admission_record"],
                       ["parent/independent-review.json","independent_review_record"]])
    check("literal-admitted-parent-input:"+p,same(rec(p),pin(binding.parent[key]))
      &&same(pin(spec.parent_evidence_files.find(r=>r.path===p).record),rec(p)));
  check("Root-admission-current-joins",root.status===spec.parent_contract.root_admission_status
    &&root.schema===spec.parent_contract.root_admission_schema
    &&root.original_acceptance.computed_git_blob===rec("parent/continuation-acceptance.json").git_blob
    &&root.native_peer.index==="14c9cddf48efcf1b25f393b5fc6bf719cfe72adb"
    &&root.native_peer.review===rec("parent/independent-review.json").git_blob);
  check("independent317773",peer.status==="PASS_SCOPED_NATIVE4_FULL5_69"&&peer.checks===773
    &&same(pin(peer.original_acceptance_record),rec("parent/continuation-acceptance.json")));
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])
    check("actual-parent-execution:"+k,root[k]===binding.parent[k]&&acceptance[k]===binding.parent[k]
      &&peer.original_execution[k]===binding.parent[k]);
  check("actual25-parent-status",acceptance.schema===spec.parent_contract.acceptance_schema
    &&acceptance.status===spec.parent_contract.acceptance_status
    &&acceptance.fresh_module_count===4&&acceptance.fresh_full_endpoint_count===5
    &&acceptance.fresh_explicit_arguments===69&&acceptance.fresh_same_object_replays===4);
  const parentTexts={};
  for(const r of old.source_nodes)parentTexts[r.context_path]=pin(r);
  for(const r of [...old.infrastructure,...old.targets])parentTexts[r.context_audit]=pin(r.audit_execution||r.audit);
  check("parent35-source-audit-byte-map",same(parentTexts,spec.parent_contract.exact_text_files)&&Object.keys(parentTexts).length===35);
  for(const [p,r] of Object.entries(parentTexts))
    check("observed317-text:"+p,same(pin(acceptance.final_context_records[p]),r));
  const before=Object.fromEntries(Object.entries(prior.retained_context).filter(([p])=>p.endsWith(".olean"))
    .map(([p,r])=>[p.slice(0,-6).replaceAll("/","."),pin(r)]));
  check("exact-known21-metadata",same(before,spec.parent_contract.known21_objects)&&Object.keys(before).length===21);
  for(const [m,r] of Object.entries(before))
    check("observed317-kept-object:"+m,same(pin(acceptance.current_object_epoch_before[m]),r)
      &&same(acceptance.current_object_epoch_before[m],acceptance.current_object_epoch_after[m]));
  const final60=Object.fromEntries(Object.entries(acceptance.final_context_records).map(([p,r])=>[p,pin(r)]));
  check("Root-peer-exact60-joins",Object.keys(final60).length===60&&Object.keys(acceptance.current_object_epoch_after).length===25
    &&same(final60,root.retained_context)&&same(final60,peer.final60_context));
  check("genuine-ledger-retained",same(pin(acceptance.whole_genuine_current295_ledger),spec.parent_contract.genuine_current295_ledger)
    &&acceptance.whole_genuine_ledger_unchanged===true&&acceptance.canonical_ledger_entries_added===0);
  check("observed317-native-order",same(acceptance.current_stage_records.map(r=>r.name),spec.parent_contract.successful_stage_names)
    &&acceptance.current_stage_records.every(r=>r.status==="PASS"));
  const expectedTargetPins=["8d757fe9e24e27360cf8715746ef5acfc1a84c02","3469ce5f871b11fa67293565a866099a2adf2f56"];
  const expectedAudits=["825ee2e5f2c591a4d00dafe81985f292f130daaf","7f0d350905dccaa8de1482156b415638423007c5"];
  let objectCount=0,args=0,endpoints=0;
  for(let i=0;i<2;i++) {
    const r=spec.targets[i],source=body(r.source.path),audit=body(r.audit.path),cap=json(r.capsule.path);
    check("target-source:"+r.module,same(rec(r.source.path),pin(r.source))&&r.source.git_blob===expectedTargetPins[i]);
    check("literal-native-audit:"+r.module,same(rec(r.audit.path),pin(r.audit))&&r.audit.git_blob===expectedAudits[i]);
    check("complete-capsule:"+r.module,same(rec(r.capsule.path),pin(r.capsule))&&cap.schema==="manager82.source35.actual-stage-capsule.v1");
    check("target-counts:"+r.module,r.full_statements.length===[3,5][i]
      &&same(r.full_statements.map(s=>s.explicit_arguments),[[5,7,13],[7,7,7,9,13]][i]));
    for(const s of r.full_statements) {
      check("full-header:"+s.endpoint,source.split(s.public_header).length===2&&audit.split(s.full_header+":= by").length===2);
      check("all-callers:"+s.endpoint,s.argument_names.length===s.explicit_arguments);
      args+=s.explicit_arguments;endpoints++;
    }
    check("exact-import:"+r.module,same(r.imports,i===0?["P196Research82.Source35OriginalRowIdentification"]:[spec.targets[0].module]));
    const members=new Map(cap.files.map(x=>[x.path,x]));
    check("capsule-unique-members:"+r.module,members.size===cap.files.length&&r.payload_members.length===2);
    for(const p of r.payload_members) {
      const f=members.get(p.path),raw=U.decodeCanonicalBase64(f.content,U.LIMITS.logical_record_bytes),a=U.rawIdentity(raw);
      check("original-object:"+p.path,f.encoding==="base64"&&same(pin(a),pin(p.identity))
        &&a.bytes===f.identity.bytes&&a.sha256===f.identity.sha256);
      check("canonical-payload:"+p.path,U.encodeCanonicalBase64(raw)===f.content);
      objectCount++;
    }
    check("source-compiles-credit-zero:"+r.module,r.source_compiles===0&&r.new_mathematical_credit===0);
  }
  check("exact4payload8endpoint68caller-totals",objectCount===4&&endpoints===8&&args===68);
  check("different-Foundation-preserved",hand.dependency_objects.find(r=>r.path==="P196/Foundations/LychrelDigitSums.olean").equal===false
    &&spec.parent_contract.known21_objects["P196.Foundations.LychrelDigitSums"].sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
  for(const x of spec.fixed_input_files)
    check("fixed-component-read:"+x.path,files.has(x.path)&&same(rec(x.path),pin(x.record)));
  check("spec-controller-binding-pin-closure",same(binding.component_spec,rec("interop-spec.json"))
    &&same(binding.controller_record,rec("interoperability.py"))
    &&code.includes("SPEC = "+JSON.stringify(rec("interop-spec.json"))));
  const clauses=[
   ["inactive-first", 'b["state"] == "ROOT_BOUND_SUCCESSFUL25_PARENT_FOR_INTEROPERABILITY"'],
   ["exact-parent", 'parent == spec["admitted_parent"]'],
   ["actual-job", 'os.environ.get("GITHUB_JOB") == b["job_name"]'],
   ["actual-workflow", 'os.environ.get("GITHUB_WORKFLOW") == b["workflow_name"]'],
   ["safe-parent-root", 'self.parent_context = g.root_directory(binding["parent_context_root"])'],
   ["whole60-set", 'exact_paths(self.parent_context) == set(historical)'],
   ["full-runtime", 'g.runtime_inventory(self.scope, self.runtime)'],
   ["whole-carrier", 'self.carrier_record = g.file_record(self.carrier_path, b["carrier_record"]["bytes"])'],
   ["known21", 'g.require_identity(pin(before[module]), expected, "known R95 object " + module)'],
   ["restoration-not-old-stat", 'g.read_pinned(self.parent_context, relative, pin(record), record["bytes"], self.protected_inputs)'],
   ["capsule-canonical", 'base64.b64encode(raw).decode("ascii") == original["content"]'],
   ["capsule-source", 'g.require_identity(actual, member["identity"], "accepted Runtime36 object")'],
   ["no-object-overwrite", 'row["module"] not in self.objects'],
   ["only-replay-audit", 'kind in ("replay", "audit")'],
   ["official-replay", '[str(self.checker), "-v", row["module"]]'],
   ["full-audit", '[str(self.lean), *g.FLAGS, "--root=" + str(self.context), row["context_audit"]]'],
   ["same-full-context", 'after == before'],
   ["exact-audit-axioms", 'axioms == row["expected_axioms"]'],
   ["final-whole-integrity", 'self.protected_unchanged(full=True)'],
   ["old25-stats", 'all(final[p] == r for p, r in self.parent_snapshot.items())'],
   ["final27-68", 'len(self.objects) == 27 and len(final) == 68'],
   ["raw-stage-on-failure", 'self.export("stage", name)'],
   ["failure-closed", '"FAILED_NO_COMPLETE_INTEROPERABILITY_ACCEPTANCE"'],
   ["raw-retention", 'self.raw_exporter.collect_existing()'],
   ["no-canonical-key", '"canonical_replay_key": None'],
   ["no-ledger", '"canonical_ledger_written": False'],
   ["no-provider", '"provider_requests_by_component": 0']
  ];
  for(const [name,clause] of clauses)check("concrete-controller-guard:"+name,code.includes(clause));
  check("only-inherited-finite-process",code.includes("class Interoperability(g.StandaloneGate):")
    &&code.includes("self.process(name, command, cap)")&&!code.includes("subprocess.Popen")
    &&!code.includes("urllib")&&!code.includes("requests.")&&!code.includes('"-o"')
    &&!code.includes('self.stage('));
  const run=code.slice(code.indexOf("    def run(self):"),code.indexOf("    def close_receipt("));
  check("four-explicit-stage-loop",run.includes('self.interop_stage(number, "replay", row)')
    &&run.includes('self.interop_stage(number, "audit", row)')
    &&run.indexOf("self.prepare()")<run.indexOf('self.compiler_observation("before-native")')
    &&run.includes('number == 4'));
  check("FirstBit-follows-Ordered-full-acceptance",run.indexOf('self.interop_stage(number, "audit", row)')
    <run.indexOf('self.accepted[row["module"]]')&&code.includes("self.direct_dependencies(row)"));
  check("final-budget-before-acceptance",run.indexOf("self.remaining()\n        self.status")>=0);
  check("same-direct-dictionary-keys",Object.keys(binding.parent).includes("carrier_record")
    &&Object.keys(spec.parent_contract).includes("root_admission_schema")
    &&Object.keys(spec.parent_contract).includes("independent_review_schema"));
  const lookupBodies=[
   [code.slice(code.indexOf("def check_binding("),code.indexOf("class Interoperability")), "b", binding],
   [code.slice(code.indexOf("    def validate_parent_receipt("),code.indexOf("    def prepare(")), "receipt", acceptance],
   [code.slice(code.indexOf("    def validate_parent_receipt("),code.indexOf("    def prepare(")), "p", spec.parent_contract],
   [code.slice(code.indexOf("    def prepare("),code.indexOf("    def install_candidate(")), "root_review", root],
   [code.slice(code.indexOf("    def prepare("),code.indexOf("    def install_candidate(")), "peer_review", peer]
  ];
  for(const [source,name,value] of lookupBodies) {
    const keys=[...new Set([...source.matchAll(new RegExp("\\b"+name+'\\["([^"]+)"\\]',"g"))].map(m=>m[1]))];
    check("all-direct-field-accesses:"+name,keys.every(k=>Object.prototype.hasOwnProperty.call(value,k)));
  }
  check("complete17-pair-inverse",input.inverse.files.length===17&&input.inverse.counts.changed_component_files===3
    &&input.inverse.counts.added_actual317_records===3&&input.inverse.counts.unchanged_literal_files===11);
  for(const pair of input.inverse.files) {
    const f=files.get(pair.after.body_ref);
    check("inverse-after:"+f.relative,f.path===pair.path&&same(pin(pair.after.record),rec(f.relative)));
    if(f.before)check("inverse-before:"+f.relative,pair.before.body_ref==="before:"+f.relative
      &&same(pin(pair.before.record),pin(f.before.record)));
    else if(pair.before)check("inverse-unchanged:"+f.relative,pair.before.body_ref===f.relative
      &&same(pin(pair.before.record),pin(pair.after.record)));
    else check("inverse-create:"+f.relative,f.kind==="LITERAL_ADMITTED317_EVIDENCE");
  }
  check("no-runtime-or-provider-execution-claimed",input.source_only===true&&input.python_ast_native_execution===false
    &&input.provider_archive_ref_actions===0);
  return {schema:"p196-runtime36-r95-two-object-source-check-result-v1",status:"PASS_SOURCE_COMPONENT_ONLY",
    check_count:checks.length,checks,
    scope:{replay_modules:2,replays:2,full_audit_files:2,full_endpoints:8,explicit_arguments:68,
      source_compiles:0,new_mathematical_credit:0,parent_objects:25,final_objects:27,parent_context:60,final_context:68},
    selected:{controller:rec("interoperability.py"),spec:rec("interop-spec.json"),inactive_binding:rec("run-binding.inactive.json")},
    real_parent:spec.admitted_parent,current_execution_bound:false,carrier_or_native_execution:false,
    qualification:"The complete component is source-reviewed. Actual Runtime36-to-R95 compatibility requires all four future native stages with the live authenticated317 context; none was run here."};
}