"use strict";
// Source and metadata only. No filesystem, network, archive, object or native access.
function validate(files, coreText, H) {
  const checks=[];
  function ck(name, condition) { checks.push({name, passed:!!condition}); if(!condition) throw Error(name); }
  const core=JSON.parse(coreText), plan=JSON.parse(files["plan.json"]);
  const req=JSON.parse(files["required_accepted_pairs.json"]);
  const runtime=JSON.parse(files["runtime_and_builder.json"]);
  const assessment=JSON.parse(files["assessment.json"]);
  const evidence=JSON.parse(files["custody_evidence.json"]);
  const comp=JSON.parse(files["candidate_comparison.json"]);
  const peer=JSON.parse(files["adopted_peer.json"]);
  const source=files[plan.proposal.source_file];
  ck("exact607core", H.sha256(coreText)==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
  ck("core607count", core.pairs.length===607);
  ck("unchangedtargetsource", H.sha256(source)===plan.proposal.source_sha256 && H.gitBlobOfText(source,H.utf8)===plan.proposal.source_git_blob);
  ck("sourcebytes", H.utf8(source).length===plan.proposal.source_bytes);
  const ins=H.inspectLeanSource(source), by=new Map(core.pairs.map(x=>[x.module,x]));
  ck("newtargetnotaccepted", !by.has(plan.proposal.module));
  ck("fouraudits", ins.audits.length===4 && JSON.stringify(ins.audits)===JSON.stringify(plan.proposal.registered_endpoints));
  ck("samepeer", H.sha256(files["adopted_peer.json"])===plan.proposal.independent_peer.sha256);
  ck("adoptedpeerpass", peer.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API" && peer.source.sha256===H.sha256(source));
  ck("sourceheartbeats", source.includes("set_option maxHeartbeats 4000000"));
  const reach=new Set(), external=new Set();
  function visit(n) { if(reach.has(n)||external.has(n))return; const p=by.get(n); if(!p){external.add(n);return;} reach.add(n); p.imports.forEach(visit); }
  ins.imports.forEach(visit);
  ck("closure244",reach.size===244 && req.pairs.length===244 && req.pair_count===244);
  ck("exactnonprojectimports",JSON.stringify([...external])===JSON.stringify(req.non_project_imports));
  ck("noprojectimportmissing",[...external].every(n=>!n.startsWith("P196.")));
  const seen=new Set();
  for(const row of req.pairs) {
    const old=by.get(row.module), ix=core.pairs.findIndex(p=>p.module===row.module)+1;
    ck("included:"+row.module,reach.has(row.module)&&!seen.has(row.module));seen.add(row.module);
    ck("exacttuple:"+row.module,!!old&&old.source_sha256===row.source_sha256&&old.object_sha256===row.object_sha256&&JSON.stringify(old.imports)===JSON.stringify(row.imports));
    ck("appendorder:"+row.module,ix===row.accepted_append_order);
    ck("canonicalpaths:"+row.module,/^P196(?:\.[A-Za-z0-9_]+)+$/.test(row.module)&&row.source_relative===row.module.replaceAll(".","/")+".lean"&&row.object_relative===row.module.replaceAll(".","/")+".olean");
  }
  ck("prefix225later19",req.pairs.filter(x=>x.accepted_append_order<=514).length===225&&req.pairs.filter(x=>x.accepted_append_order>514).length===19);
  ck("minimumcheckedclosure",Math.min(...comp.candidates.map(x=>x.accepted_closure_count))===244);
  ck("fivecandidatecomparison",comp.candidates.length===5&&comp.root_queue_order_unchanged===true);
  ck("exactbuilder",H.sha256(files["helpers/trusted_build.py"])==="28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00"&&H.gitBlobOfText(files["helpers/trusted_build.py"],H.utf8)===runtime.trusted_builder.git_blob);
  ck("native607toolidentity",runtime.original607_runtime_authority.lean_sha256===runtime.tools.lean_sha256&&runtime.original607_runtime_authority.checker_sha256===runtime.tools.checker_sha256);
  ck("sixruntimewrappers",runtime.existing_carrier.parts.length===6&&runtime.existing_carrier.parts.every((p,i)=>p.index===i&&!p.expired));
  ck("runtimepartswholelength",runtime.existing_carrier.parts.reduce((n,p)=>n+p.part_bytes,0)===560416578);
  ck("guardidentity",plan.resources.cpu_count===1&&plan.resources.lean_threads===1&&plan.resources.max_heartbeats===4000000&&plan.resources.rlimit_as_bytes===8589934592&&plan.resources.rlimit_cpu_seconds===1200&&plan.resources.subprocess_wall_timeout_seconds===1200);
  ck("schedulewithoverhead",Object.values(plan.prospective_workflow.step_budgets_minutes).reduce((a,b)=>a+b,0)+plan.prospective_workflow.overhead_reserve_minutes===plan.prospective_workflow.job_timeout_minutes);
  ck("transportunresolved",plan.transport.manifest===null&&plan.transport.artifact_id===null&&plan.transport.runner_readable_location===null);
  ck("runtimepathsunbound",plan.runtime.runner_class===null&&plan.runtime.lean_absolute_path===null&&plan.runtime.checker_absolute_path===null);
  ck("inactive",plan.active===false&&plan.prospective_workflow.activation_allowed===false&&!plan.prospective_workflow.file_created&&!plan.prospective_workflow.ref_created);
  ck("oldrefhold",plan.prospective_workflow.old_ffba_ref==="HOLD_UNCHANGED");
  ck("norebuildorcredentialfallback",!plan.transport.accepted_compilation_fallback&&!plan.transport.accepted_checker_replay_fallback&&!plan.transport.source_only_substitution_for_olean&&!plan.transport.raw_signed_library_urls_in_git&&!plan.transport.provider_credentials_changes);
  ck("nodirectexecutionclaim",assessment.status==="BLOCKED_ON_AUTHENTICATED_OBJECT_TRANSPORT"&&assessment.accepted_count===607&&!plan.acceptance_claim);
  ck("zeroexecutions",Object.values(assessment.artifact_action_scope).every(n=>n===0));
  ck("librarydeltanotfull",evidence.latest_library.new_original_objects===5&&!evidence.latest_library.full607_closure&&evidence.latest_library.bytes===4870490);
  ck("metadataonlyrepositoryinventory",evidence.repository_search_scope.artifact_entries_inspected===100&&evidence.repository_search_scope.artifact_collection_total===6393);
  ck("nativepublicationsnotcarriers",evidence.git_publications.every(p=>p.object_payload_files===0&&p.files.every(x=>!x.path.endsWith(".olean"))));
  return {schema:"p196-inactive-custody-plan-data-validation/v1",status:"PASS",check_count:checks.length,checks,execution_context:"CLOUD_V8_SOURCE_AND_METADATA_ONLY",authority_revalidated:false,object_reads:0,archive_reads:0,compiler_calls:0,checker_calls:0,ref_updates:0,workflow_activations:0};
}
