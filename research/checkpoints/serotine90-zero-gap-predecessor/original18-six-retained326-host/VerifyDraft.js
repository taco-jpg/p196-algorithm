function verifyOriginal18SixFuture326Draft(input, U) {
  const checks = [];
  const stable = x => x === null || typeof x !== "object" ? JSON.stringify(x) :
    Array.isArray(x) ? "[" + x.map(stable).join(",") + "]" :
    "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + stable(x[k])).join(",") + "}";
  const eq = (a,b) => stable(a) === stable(b);
  const check = (name, ok) => { checks.push({name, pass:!!ok}); if (!ok) throw Error(name); };
  const ident = body => U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes));
  const project = r => ({bytes:r.bytes, sha256:r.sha256, computed_git_blob:r.computed_git_blob || r.git_blob});
  const inv=input.inverse, files=Object.fromEntries(inv.file_pairs.map(r=>[r.path,r]));
  check("exact five complete draft pairs", inv.file_pairs.length === 5 && new Set(inv.file_pairs.map(r=>r.path)).size === 5);
  check("eighteen positioned source derivations", inv.stage_count === 18 && inv.file_pairs.reduce((n,r)=>n+r.stages.length,0) === 18);
  for (const row of inv.file_pairs) {
    check("whole baseline identity " + row.path, eq(ident(row.before),row.before_record));
    check("whole selected identity " + row.path, eq(ident(row.after),row.after_record));
    let text = row.before;
    for (const [i,step] of row.stages.entries()) {
      check("forward positioned span " + row.path + ":" + i, text.slice(step.offset_utf16,step.offset_utf16+step.before.length)===step.before);
      text=text.slice(0,step.offset_utf16)+step.after+text.slice(step.offset_utf16+step.before.length);
    }
    check("complete forward reproduction " + row.path,text===row.after);
    for (const [i,step] of [...row.stages].reverse().entries()) {
      check("inverse positioned span " + row.path + ":" + i,text.slice(step.offset_utf16,step.offset_utf16+step.after.length)===step.after);
      text=text.slice(0,step.offset_utf16)+step.before+text.slice(step.offset_utf16+step.after.length);
    }
    check("complete inverse reproduction " + row.path,text===row.before);
  }
  const s=JSON.parse(files[input.directory+"/host-spec.json"].after), p=s.parent;
  const c=files[input.directory+"/original18_six_host.py"].after;
  const w=files[input.directory+"/workflow.inactive.yml"].after;
  const a=JSON.parse(files[input.directory+"/run-activation.json"].after);
  check("immutable selected component controller",s.component.controller.computed_git_blob==="95e39b33cff2fd07476650c91f3816828db2c967" && eq(ident(input.component_controller),s.component.controller));
  check("immutable selected component scope",s.component.spec.computed_git_blob==="51ea71f438e04c776ac401df305a6c7c34c70b05" && eq(ident(input.component_scope),s.component.spec));
  const scope=JSON.parse(input.component_scope);
  check("unchanged component eighteen stages",scope.counts.native_stages===18 && scope.counts.explicit_arguments===114);
  check("base and supplier and final context boundaries",eq(s.component.base_parent,{objects:25,context_files:60}) && eq(s.component.merged_parent,{objects:28,context_files:71}) && s.component.initial_context_files===83 && eq(s.component.final_context,{objects:34,context_files:89}));
  check("native and preparation limits remain literal",eq(s.native_limits,scope.limits) && eq(s.preparation_limits,scope.preparation_limits));
  check("six immutable target rows retained by component",scope.targets.length===6 && eq(scope.targets.map(r=>r.full_statements.map(x=>x.explicit_arguments)),[[18],[18],[18],[0,6,18],[18],[18]]));
  const required=input.component_read_closure.required_repository_files.concat([input.component_read_closure.inactive_binding_template]);
  check("forty source files including thirty-nine component inputs",required.length===39 && s.source_files.length===40);
  const byPath=Object.fromEntries(s.source_files.map(r=>[r.path,project(r)]));
  for(const r of required)check("exact component read path "+r.path,eq(byPath[r.path],project(r.record)));
  check("literal transport body and path",files[input.directory+"/helpers/custody_transport.py"].after===files[input.directory+"/helpers/custody_transport.py"].before && eq(byPath[s.transport.path],project(s.transport)));
  check("whole selected controller spec pin",c.includes('SPEC_GIT = "'+ident(files[input.directory+"/host-spec.json"].after).computed_git_blob+'"'));
  check("workflow exact controller and spec pins",w.includes(ident(c).computed_git_blob) && w.includes(ident(files[input.directory+"/host-spec.json"].after).computed_git_blob));
  check("activation exact three selected source pins",a.controller_git_blob===ident(c).computed_git_blob && a.spec_git_blob===ident(files[input.directory+"/host-spec.json"].after).computed_git_blob && a.workflow_git_blob===ident(w).computed_git_blob);
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt","payload_files","regular_files","upload_prefix","root_host_review","fresh_carrier_clearance","owner_reviews","native326_admission","independent326_review","terminal_observation","upload_root_observation"]) check("unknown actual326 field remains NULL "+k,p[k]===null);
  check("unknown actual326 artifact tuple",eq(p.artifact,{id:null,bytes:null,sha256:null}));
  check("unknown actual326 binding tuple",eq(p.binding,{member:"artifact-bindings.json",bytes:null,computed_git_blob:null,sha256:null}));
  check("all current source execution identities unbound",Object.values(s.future).every(x=>x===null));
  check("inactive activation null authority",a.state==="INACTIVE_SOURCE_ONLY" && ["parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"].every(k=>a[k]===null));
  check("parent status fails first executable authority predicate",p.status==="UNBOUND_NO_ORIGINAL326_OUTPUT_OBSERVED" && c.includes('require(p["status"] == "ROOT_BOUND_SUCCESSFUL326_FULL_CUSTODY"'));
  check("guard precedes source metadata and native path",c.includes('def source_preflight(spec, raw):\n    require_bound_parent(spec)') && c.includes('    def run(self):\n        require_bound_parent(self.spec)'));
  check("exact current326 producer source map",eq(p.reviewed_source_records,input.producer_source_records) && Object.keys(p.reviewed_source_records).length===14);
  check("fixed original326 producer schemas",p.collector_schema==="p196-n4-spatial-retained323-complete-custody-v1" && p.source_gate_schema==="p196-n4-spatial-retained323-source-gate-v1" && p.original_host_result_schema==="p196-n4-spatial-retained323-host-result-v1");
  check("fixed parent status is a required future value, not an observed claim",p.original_host_success_status==="TWO_NEW_MODULES_TWO_FULL_ENDPOINTS16_ACCEPTED" && p.native326_admission===null);
  check("current326 whole output route",s.paths.archive==="original/current326.zip" && s.paths.partial==="original/UNVERIFIED-current326.zip");
  check("two historical archive roles remain distinct",p.retained_current323_member==="original/current323.zip" && p.retained_compact_member==="retained/compact320.zip");
  check("no old carrier endpoint permitted",s.forbidden_artifact_ids.includes(17953300472) && s.forbidden_artifact_ids.includes(17951617177) && s.forbidden_artifact_ids.includes(17949691791));
  check("entire producer member set authenticated",c.includes('set(members) == set(binding["files"]) | {p["binding"]["member"]}') && c.includes('records[member] = self.stream_member(archive, info, expected, destination)'));
  check("whole323 is streamed without materialization",c.includes('elif member == p["retained_current323_member"]:\n') && c.includes('"Carried original323 archive differs from its exact prior authority")\n                    destination = None'));
  check("only compact historical archive materializes",s.explicit_local_historical_archive_materializations===1 && s.recursive_history_copies===0);
  check("complete producer N4 receipt and binary pointers retained",c.includes('("observed_N4_ilean", p["N4_auxiliary_ilean"]["path"])') && c.includes('("observed_N4_ilean_receipt", p["N4_auxiliary_ilean"]["receipt"])'));
  check("current326 collector and result ancestor identities joined",c.includes('result["whole_current323_record"]') && c.includes('result["retained_compact320_record"]') && c.includes('binding["parent_current323_artifact"] == ancestor["artifact"]'));
  check("component class and exact state exist",input.component_controller.includes("class OriginalSix(g.StandaloneGate):") && c.includes("self.component.OriginalSix(") && c.includes('state="ROOT_BOUND_COMPACT25_AND_EXISTING_SUPPLIERS_FOR_SIX_FRESH"'));
  check("component owns separate supplier installations",c.includes('self.component.CompactInput(self.scope, binding)') && !c.includes("def install_supplier(") && scope.counts.additional_existing_objects===3);
  check("collector retains whole output and supplier validation",c.includes('files.get("child/evidence/original18-six-acceptance.json")') && c.includes('files.get("child/evidence/accepted28-validation.json")') && c.includes("os.rename(path, target)"));
  check("collector count observed before complete inventory",c.indexOf('# Observe the small original counter')<c.indexOf('for directory, dirs, names in os.walk(out'));
  check("hidden-file-safe always custody upload",w.includes("include-hidden-files: true") && w.includes("if: always()") && w.includes("compression-level: 0"));
  check("exact isolated workflow and unchanged hosted native caps",w.includes(s.workflow.active_path) && w.includes(s.branch) && w.includes("timeout-minutes: 60") && w.includes("ulimit -v 8388608") && w.includes('LEAN_NUM_THREADS: "1"'));
  check("transport envelopes are explicit and not measured identities",s.resource_bound_qualification.actual326_archive_bytes===null && s.resource_bound_qualification.native_limits_unchanged===true);
  return {schema:"p196-original18-six-future326-draft-checks-v1",status:"PASS_INACTIVE_SOURCE_INTERFACE_ONLY",passed:checks.length,failed:0,checks,qualifications:{actual326_observed:false,positive_binding_executed:false,python_ast_or_controller_executed:false,native_executed:false,provider_requests:0,ref_mutations:0,unchanged_component_proofs_reviewed_again:false}};
}
