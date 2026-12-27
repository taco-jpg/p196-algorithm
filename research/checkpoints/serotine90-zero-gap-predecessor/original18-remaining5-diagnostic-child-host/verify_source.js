function verifyRemainingFiveDiagnosticHost(input) {
  const U=new Function(input.utility+";return P196RawDataBytes;")();
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),checks=[];
  function ck(name,ok){checks.push({name,status:ok?"PASS":"FAIL"});if(!ok)throw Error(name);}
  function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;
    const x=Object.keys(a).sort(),y=Object.keys(b).sort();return x.length===y.length&&x.every((k,i)=>k===y[i]&&eq(a[k],b[k]));}
  function pin(x){return{bytes:x.bytes,sha256:x.sha256,computed_git_blob:x.computed_git_blob||x.git_blob};}
  const inv=input.inverse,F=Object.fromEntries(inv.files.map(r=>[r.name,r]));
  ck("seven complete source pairs",inv.files.length===7&&Object.keys(F).length===7);
  ck("four creations and two unchanged copies",inv.files.filter(r=>r.before===null).length===4&&inv.files.filter(r=>r.before===r.after).length===2);
  let count=0;
  for(const r of inv.files){
    ck("final identity "+r.name,eq(id(r.after),r.after_identity));
    ck("prior identity "+r.name,r.before===null?r.before_identity===null:eq(id(r.before),r.before_identity));
    let b=r.before===null?"":r.before;
    for(const [n,s]of r.stages.entries()){
      ck("forward span "+r.name+"/"+n,b.slice(s.offset_utf16,s.offset_utf16+s.old_text.length)===s.old_text);
      b=b.slice(0,s.offset_utf16)+s.new_text+b.slice(s.offset_utf16+s.old_text.length);
      ck("stage hash "+r.name+"/"+n,eq(id(b),s.after));count++;
    }
    ck("whole forward "+r.name,b===r.after);
    for(const [n,s]of [...r.stages].reverse().entries()){
      ck("inverse span "+r.name+"/"+n,b.slice(s.offset_utf16,s.offset_utf16+s.new_text.length)===s.new_text);
      b=b.slice(0,s.offset_utf16)+s.old_text+b.slice(s.offset_utf16+s.new_text.length);
    }
    ck("whole inverse "+r.name,b===(r.before===null?"":r.before));
  }
  ck("twenty-four positioned source stages",count===24);
  const H=F["remaining5_host.py"].after,C=F["continuation_control.py"].after;
  const S=JSON.parse(F["host-spec.json"].after),O=JSON.parse(input.donors.scope);
  const B=JSON.parse(F["run-activation.json"].after),CS=JSON.parse(F["continuation-spec.json"].after),W=F["workflow.inactive.yml"].after;
  ck("exact old c7b3 engine",id(input.donors.standalone).computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  ck("exact runtime extraction donor",id(input.donors.runtime_helper).computed_git_blob==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
  ck("exact complete old scope",id(input.donors.scope).computed_git_blob==="821468971a2d208f998f649fda832922410da6ca");
  ck("exact continuation baseline",F["continuation_control.py"].before_identity.computed_git_blob==="7b6921b2875e6810f6437dcb4c824663810379be");
  ck("exact unchanged continuation spec",F["continuation-spec.json"].after_identity.computed_git_blob==="38e28ad03aec5b47642ab1ced6e25f57e46457bf");
  ck("exact unchanged raw-stage exporter",F["export_stage_bytes.py"].after_identity.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91");
  ck("original302 facts remain literal",eq(S.original302,CS.original302));
  ck("finite native limits unchanged",eq(S.native_limits,O.limits));
  ck("future parent fields remain unbound",["source_commit","base_commit","run_id","job_id","attempt","root_diagnostic_review","payload_files","regular_files"].every(k=>S.parent[k]===null));
  ck("future artifact remains unbound",Object.values(S.parent.artifact).every(x=>x===null));
  ck("source decision and effective scope unbound",S.source_decision===null&&S.effective_scope===null);
  ck("actual activation/base unbound",["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>B[k]===null));
  ck("all current runtime identities unbound",Object.values(S.future).every(x=>x===null));
  const donors={continuation:C,continuation_spec:F["continuation-spec.json"].after,exporter:F["export_stage_bytes.py"].after,
    standalone:input.donors.standalone,scope:input.donors.scope,runtime_helper:input.donors.runtime_helper};
  ck("every frozen helper pin matches full bytes",Object.entries(donors).every(([k,b])=>eq(pin(id(b)),pin(S.frozen[k]))));
  ck("host exact spec pin",H.includes('SPEC_GIT = "'+id(F["host-spec.json"].after).computed_git_blob+'"'));
  ck("workflow exact source pins",W.includes(id(H).computed_git_blob)&&W.includes(id(F["host-spec.json"].after).computed_git_blob));
  ck("activation complete pin closure",B.workflow_git_blob===id(W).computed_git_blob&&B.controller_git_blob===id(H).computed_git_blob&&B.spec_git_blob===id(F["host-spec.json"].after).computed_git_blob);
  const rows=O.targets.slice(1);
  ck("exact five remaining modules",rows.length===5&&eq(rows.map(r=>r.module),CS.continuation.remaining_modules.map(r=>r.module)));
  ck("six literal full endpoints",rows.reduce((n,r)=>n+r.full_statements.length,0)===6);
  ck("eighty-six full caller arguments",rows.reduce((n,r)=>n+r.full_statements.reduce((a,t)=>a+t.explicit_arguments,0),0)===86);
  ck("fifteen plus five retained objects",O.accepted_dependencies.length===15&&O.infrastructure.length===4&&O.targets.length===6&&S.counts.retained_objects===20&&S.counts.final_objects===25);

  const obligations=[
    ["pre-intake unresolved guard",'def source_preflight(spec, raw):\n    require_bound(spec)',H],
    ["sole parent artifact route",'str(self.spec["parent"]["artifact"]["id"]) + "/zip"',H],
    ["current actual job precedes parent transfer",'self.current_job(token)\n        archive = self.acquire(token)',H],
    ["exact two activation paths",'changed == {w["active_path"]: "A", w["activation_path"]: "M"}',H],
    ["all outer files joined to binding",'set(members) == set(binding["files"]) | {p["binding"]["member"]}',H],
    ["all204 original files authenticated",'len(self.original_files) == 204',H],
    ["whole302 virtual inside parent",'view = TimedSeekReader(original_stream, original_pin["bytes"], self.remaining)',H],
    ["no physical295 duplicate",'"original295_materialized": False',H],
    ["exact carried R95 helper",'adapter.extract_runtime(self.original_runtime_zip)',H],
    ["runtime request counter zero",'adapter.counts = {"runtime_archive_endpoint_request_attempts": 0}',H],
    ["two-source-record scope equality",'selected == expected',H],
    ["target source pin overlay",'target[key] = new_pin[key]',H],
    ["DAG node source pin overlay",'nodes[0][key] = new_pin[key]',H],
    ["full public headers retained",'text.count(row["full_header"]) == 1',H],
    ["imports retained",'imports == target["imports"]',H],
    ["58 exact selected physical inputs",'len(records) == 58',H],
    ["executed audit pinned before suffix projection",'execution_pin = row.get("audit_execution", row["audit"])',H],
    ["exact audit print suffix only",'raw.endswith(suffix)',H],
    ["supplied audit unchanged after suffix projection",'install_input(row["audit_input"], raw, row["audit"])',H],
    ["native loop excludes completed RowID",'rows = self.scope["targets"][1:]',C],
    ["native starts at stage12",'number = 11',C],
    ["native ends at stage26 with exactly15",'number == 26 and len(self.stage_records) == 15',C],
    ["virtual archive names exactly two",'virtual = {p["retained_runtime_zip"], p["retained_original295_zip"]}',C],
    ["virtual record set exact",'set(archive_records) == virtual',C],
    ["202physical plus2virtual closure",'len(actual_members) + 2 == p["regular_files_including_binding"]',C],
    ["virtual ZIP never becomes a protected filesystem path",'if member in virtual:\n            rec = archive_records[member]',C],
    ["new outer identity remains distinct",'"whole_current_diagnostic_carrier": self.carrier_record',C],
    ["historical original302 retains exact identity",'"historical_original302_archive": spec["original302"]["artifact"]',C],
    ["retained source matches old accepted context",'byte_view(self.context_fixed[source_relative]) ==\n                        byte_view(old_context[source_relative])',C],
    ["prefix native/process exact join",'native["process"] == process',C],
    ["prefix raw streams complete",'process["raw_streams_complete"] is True',C],
    ["prefix same-object context continuity",'before == previous_after',C],
    ["prefix direct dependency identity join",'inputs["direct_dependency_objects"] == native["direct_dependency_objects"]',C],
    ["prefix raw axiom report equality",'axioms == native["observed_axioms"]',C],
    ["native final resource guard",'self.remaining()\n            self.status = "FIVE_REMAINING_MODULES',C],
    ["per-process failure raw export",'finally:\n                self._export(lambda: self.raw_exporter.process(name), failure)',C],
    ["per-stage failure raw export",'finally:\n                self._export(lambda: self.raw_exporter.stage(name), failure)',C],
    ["no synthetic ledger additions",'"canonical_ledger_entries_added": 0',C],
    ["whole genuine ledger preserved",'"whole_genuine_ledger_unchanged": True',C],
    ["whole child custody moved once",'os.rename(child, target)',H],
    ["collector cannot declare native acceptance",'"native_acceptance_claimed_by_collector": False',H]
  ];
  for(const[name,needle,hay]of obligations)ck(name,hay.includes(needle));
  ck("old artifact IDs are blocked",eq(S.forbidden_new_artifact_ids,[17942371062,17786433755,17936872470,17933437945]));
  ck("only one artifact endpoint expression",(H.match(/\/actions\/artifacts\//g)||[]).length===1);
  ck("no runtime downloader call",!H.includes('.acquire_runtime(')&&!H.includes('.runtime_response('));
  ck("one actual endpoint counter before request",H.indexOf('self.counts["parent_archive_endpoint_requests"] = 1')<H.indexOf('location = None'));
  ck("partial bytes owned before transfer",H.indexOf('fd = os.open(partial',H.indexOf('    def acquire('))<H.indexOf('response = self.response_parent(token)'));
  ck("virtual295 cannot be reopened as protected path",!C.includes('protected[str(g.regular_path(root, p["retained_original295_zip"]))]'));
  ck("58 paths independently derived",O.exact_input_texts.length+1+O.source_nodes.length+O.infrastructure.length+O.targets.length+O.accepted_dependencies.length===58);
  ck("collector observes counter before whole archive hashing",H.indexOf('events = sorted',H.indexOf('def collect('))<H.indexOf('for directory, dirs, names in os.walk(out',H.indexOf('def collect(')));
  ck("workflow isolated branch and own path",W.includes(S.workflow.active_path)&&W.includes(S.branch));
  ck("always collect and upload",(W.match(/if: always\(\)/g)||[]).length===2);
  ck("unchanged single-thread and VM cap",W.includes('LEAN_NUM_THREADS: "1"')&&W.includes('ulimit -v 8388608'));
  ck("no runtime installation/build",!W.includes('elan')&&!W.includes('curl ')&&!W.includes('lake build'));
  ck("source-only execution qualifications",inv.qualifications.provider_requests===0&&inv.qualifications.native_executed===false&&inv.qualifications.ast_executed===false);
  ck("virtual actual records projected to the frozen git_blob schema",C.includes('g.require_identity(byte_view(rec), expected, member)'));
  ck("retained295 uses the same exact actual-record projection",C.includes('g.require_identity(byte_view(archive_records[p["retained_original295_zip"]]),'));
  return{schema:"p196-original18-remaining5-source-checks-v1",status:"PASS_SOURCE_ONLY_INACTIVE",
    checks:checks.length,native_ready:false,unresolved:["actual diagnostic carrier","reviewed stage12 source","effective scope","actual activation"],
    results:checks};
}
