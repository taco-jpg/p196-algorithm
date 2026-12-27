function verifyPrefixClockControls(input, H, G) {
  const checks = [];
  const check = (name, pass, evidence = {}) => checks.push({name, pass: !!pass, evidence});
  const eq = (a,b) => JSON.stringify(H.canon(a)) === JSON.stringify(H.canon(b));
  const pin = p => ({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
  const r = input.roles, packet=input.packet.json, api=input.api.json;
  const inv=input.inverse.json, plan=input.plan.json, old=r.baseline_plan.json;
  const files = Object.fromEntries(Object.values(r).filter(a=>a?.pin&&typeof a.text==="string").map(a=>[a.pin.git_blob,a]));
  for (const a of input.primaryBodies) files[a.pin.git_blob]=a;
  const expectedTarget="P196.NeutralNineCap.EightBulkFourHeadPrefixClockExclusion";
  const expectedEndpoint="NeutralNineCap.EightBulkFourHeadPrefixClockExclusion.returning_phase_eight_seven_prefix_classes_impossible";
  const expectedBranch="research/e8-hosted-prefix-clock-crop623-01";
  const expectedCI="research/ci/e8_prefix_clock_crop623_native01_v1";
  function textTransform(label, desc, beforeArtifact, afterArtifact, expectedGroups, expectedRegions) {
    check(label+".whole_before",eq(pin(desc.before),beforeArtifact.pin),{actual:beforeArtifact.pin});
    check(label+".whole_after",eq(pin(desc.after),afterArtifact.pin),{actual:afterArtifact.pin});
    check(label+".group_and_region_counts",desc.groups.length===expectedGroups&&desc.groups.reduce((n,g)=>n+g.regions.length,0)===expectedRegions,{groups:desc.groups.length,regions:desc.groups.reduce((n,g)=>n+g.regions.length,0)});
    let s=beforeArtifact.text;
    for(let gi=0;gi<desc.groups.length;gi++){
      const g=desc.groups[gi], prefix=label+"."+gi+"."+g.label;
      check(prefix+".before_pin",eq(G.textPin(s),pin(g.before)),{pin:g.before});
      const regs=[...g.regions].sort((a,b)=>a.before_start_utf16-b.before_start_utf16);
      check(prefix+".nonoverlap",regs.every((a,i)=>a.before_start_utf16>=0&&a.before_end_utf16>=a.before_start_utf16&&(!i||regs[i-1].before_end_utf16<=a.before_start_utf16)));
      for(let ri=0;ri<regs.length;ri++){
        const z=regs[ri];
        check(prefix+".before_region."+ri,s.slice(z.before_start_utf16,z.before_end_utf16)===z.before&&z.before_end_utf16-z.before_start_utf16===z.before.length,{start:z.before_start_utf16,end:z.before_end_utf16});
      }
      for(const z of [...regs].reverse())s=s.slice(0,z.before_start_utf16)+z.after+s.slice(z.before_end_utf16);
      check(prefix+".after_pin",eq(G.textPin(s),pin(g.after)),{pin:g.after});
      for(let ri=0;ri<regs.length;ri++){
        const z=regs[ri];
        check(prefix+".after_region."+ri,s.slice(z.after_start_utf16,z.after_end_utf16)===z.after&&z.after_end_utf16-z.after_start_utf16===z.after.length,{start:z.after_start_utf16,end:z.after_end_utf16});
      }
    }
    check(label+".forward_exact",s===afterArtifact.text);
    for(let gi=desc.groups.length-1;gi>=0;gi--){
      const g=desc.groups[gi];
      for(const z of [...g.regions].sort((a,b)=>b.after_start_utf16-a.after_start_utf16)){
        check(label+".reverse_region."+gi+"."+z.after_start_utf16,s.slice(z.after_start_utf16,z.after_end_utf16)===z.after);
        s=s.slice(0,z.after_start_utf16)+z.before+s.slice(z.after_end_utf16);
      }
      check(label+".reverse_pin."+gi,eq(G.textPin(s),pin(g.before)));
    }
    check(label+".reverse_exact",s===beforeArtifact.text);
  }
  textTransform("wrapper",inv.wrapper,r.baseline_wrapper,input.wrapper,4,4);
  textTransform("workflow",inv.workflow,r.baseline_workflow,input.workflow,8,45);
  const roots=inv.plan.groups.map(g=>g.path.join("."));
  check("plan.exact_eight_roots",eq(roots,["branch","helpers","proof","schema","scope","workflow_path","wrapper","cohort_id"]),{roots});
  const rebuilt=JSON.parse(JSON.stringify(old));
  for(const g of inv.plan.groups){
    check("plan.before."+g.path[0],g.path.length===1&&eq(rebuilt[g.path[0]],g.before));
    rebuilt[g.path[0]]=g.after;
    check("plan.after."+g.path[0],eq(plan[g.path[0]],g.after));
  }
  check("plan.forward_entire_object",eq(rebuilt,plan));
  for(const g of [...inv.plan.groups].reverse()) rebuilt[g.path[0]]=g.before;
  check("plan.reverse_entire_object",eq(rebuilt,old));
  for(const key of Object.keys(old).filter(k=>!roots.includes(k))){
    check("plan.unchanged_root."+key,eq(old[key],plan[key]));
  }
  check("plan.complete_bodies",eq(pin(inv.plan.before),r.baseline_plan.pin)&&eq(pin(inv.plan.after),input.plan.pin));
  check("api.function_counts",api.functions.length===65&&api.function_count===65&&api.unchanged_function_count===64);
  const changed=[];
  for(const file of api.function_files){
    const b=files[file.before.git_blob],a=files[file.after.git_blob];
    check("api.file."+file.role,!!b&&!!a&&eq(b.pin,pin(file.before))&&eq(a.pin,pin(file.after)),{before:file.before,after:file.after});
    const rows=api.functions.filter(f=>f.role===file.role);
    for(const side of ["before","after"]){
      const src=side==="before"?b.text:a.text;
      const matches=[...src.matchAll(/^( *)def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)].filter(m=>m[1].length===0).map(m=>({name:m[2],start:m.index}));
      check("api.complete_function_name_set."+file.role+"."+side,eq(matches.map(m=>m.name),rows.map(f=>f.name)),{names:matches.map(m=>m.name)});
      for(const f of rows){
        const z=f[side],prefix="api.span."+file.role+"."+f.name+"."+side;
        check(prefix,src.slice(z.start_utf16,z.end_utf16)===z.text&&eq(G.textPin(z.text),pin(z.pin))&&z.name===f.name,{start:z.start_utf16,end:z.end_utf16,pin:z.pin});
        check(prefix+".start",matches.some(m=>m.name===f.name&&m.start===z.start_utf16),{declared:z.start_utf16});
      }
    }
    for(const f of rows){
      const same=f.before.text===f.after.text;
      check("api.unchanged_claim."+file.role+"."+f.name,same===f.unchanged);
      if(!same) changed.push(file.role+"."+f.name);
    }
    if(file.role!=="wrapper")check("api.entire_helper_unchanged."+file.role,b.text===a.text&&eq(b.pin,a.pin));
  }
  check("api.only_common_changed",eq(changed,["wrapper.common"]),{changed});
  const fcommon=api.functions.find(f=>f.role==="wrapper"&&f.name==="common");
  const expectedCommon=fcommon.before.text.replace("e8-hosted-native-fixed-crop623-seven-fifteen-three-wrapper-plan-v1","e8-hosted-native-fixed-crop623-prefix-clock-wrapper-plan-v1").replace('p["proof"]["target_count"] == 3','p["proof"]["target_count"] == 1');
  check("api.common_exact_schema_and_count",expectedCommon===fcommon.after.text);
  const helperNames=["unchanged_packer","unchanged_restore","unchanged_delta_assembler","unchanged_diagnostic","unchanged_gate","unchanged_utility","unchanged_validator","unchanged_base_transport","unchanged_download","unchanged_installer","unchanged_base_assembler"];
  for(const name of helperNames)check("helpers.full_body."+name,eq(G.textPin(r[name].text),r[name].pin),{pin:r[name].pin});
  check("identity.branch_and_workflow",plan.branch===expectedBranch&&plan.workflow_path===".github/workflows/research-e8-hosted-prefix-clock-crop623-01.yml");
  check("identity.wrapper",plan.wrapper.path===expectedCI+"/run_native.py"&&plan.wrapper.sha256===input.wrapper.pin.sha256&&plan.wrapper.bytes===input.wrapper.pin.bytes);
  check("identity.target_and_endpoint_count",plan.proof.target_count===1&&plan.proof.endpoint_count===1&&eq(plan.proof.target_order,[expectedTarget])&&eq(plan.proof.endpoint_counts,[1]));
  check("identity.raw_source_scan",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(r.source.text));
  const frozen=r.frozen_plan.json;
  check("source.frozen_order",eq(frozen.target_order,[expectedTarget])&&eq(Object.keys(frozen.modules),[expectedTarget]));
  const target=frozen.modules[expectedTarget];
  check("source.complete_source_binding",target.sha256===r.source.pin.sha256&&target.bytes===r.source.pin.bytes&&eq(plan.scope.mathematical_sources.map(x=>pin(x)),[r.source.pin]));
  check("source.endpoint",eq(target.endpoints,[expectedEndpoint])&&eq(r.source_api.json.public_endpoints.map(x=>x.name),[expectedEndpoint]));
  check("source.imports",eq(target.imports,["P196.NeutralNineCap.EightBulkLocalColumns","P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]));
  check("source.literal_imports",eq([...r.source.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]),target.imports));
  check("source.literal_options",eq([...r.source.text.matchAll(/^set_option .+$/gm)].map(m=>m[0]),target.options));
  const headers=r.source_api.json.public_endpoints;
  for(const x of headers) check("source.public_type."+x.name,r.source.text.includes(x.header+" := by")&&eq(G.textPin(x.header),pin(x.header_pin)),{header_pin:x.header_pin});
  check("source.print_exact_single_unqualified_inside_namespace",eq([...r.source.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),["returning_phase_eight_seven_prefix_classes_impossible"])&&r.source.text.indexOf("#print axioms returning_phase_eight_seven_prefix_classes_impossible")<r.source.text.lastIndexOf("end NeutralNineCap.EightBulkFourHeadPrefixClockExclusion"));
  check("source.admitted_local_identity",plan.proof.source_commit==="6823353c10ce87a3c2989ab18b99803c44f7b8c8"&&plan.proof.source_tree==="a4c7f87b890baca01f0d59d6e4a89917bd8c2fe3");
  check("source.plan_hash",plan.proof.plan_bytes===r.frozen_plan.pin.bytes&&plan.proof.plan_sha256===r.frozen_plan.pin.sha256);
  check("source.gate_intake_utility",plan.proof.controller_sha256===r.unchanged_gate.pin.sha256&&plan.proof.intake_sha256===r.unchanged_validator.pin.sha256&&plan.proof.utility_sha256===r.unchanged_utility.pin.sha256&&frozen.runner_sha256===r.unchanged_gate.pin.sha256&&frozen.intake_sha256===r.unchanged_validator.pin.sha256&&frozen.utility_sha256===r.unchanged_utility.pin.sha256);
  check("input.exact_pins",plan.accepted_input.pairs===623&&plan.accepted_input.modules_sha256===r.input_map.pin.sha256&&plan.accepted_input.intake_receipt_sha256===r.input_receipt.pin.sha256&&plan.accepted_input.source_plan_sha256===r.input_plan.pin.sha256);
  const map=r.input_map.json, original=r.original622_map.json, required=r.required.json;
  check("input.counts",Object.keys(map).length===623&&Object.keys(original).length===622&&Object.keys(required.records).length===101);
  for(const [name,record] of Object.entries(original))check("input.original_record."+name,eq(map[name],record));
  const extra=Object.keys(map).filter(name=>!(name in original));
  check("input.only_crop_added",eq(extra,["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]),{extra});
  for(const [name,record] of Object.entries(required.records)){
    check("input.required_record."+name,eq(map[name],record));
    for(const imp of record.imports.filter(x=>x.startsWith("P196.")))check("input.required_import."+name+"->"+imp,imp in required.records);
  }
  check("input.required_counts",required.count===101&&required.original_record_count===100&&required.accepted_crop_count===1&&required.canonical_map_created===false);
  check("input.target_not_preaccepted",!(expectedTarget in map));
  check("scope.no_external_pending",r.source_dependencies.json.pending_provider_count===0&&eq(api.fixed_scope.pending_external_providers,[])&&eq(api.fixed_scope.same_cohort_edges,[]));
  check("scope.logical102",r.source_dependencies.json.logical_count===102);
  check("scope.no_acceptance",packet.current_native_result===null&&packet.current_native_context===null&&plan.scope.new_targets_verified===0&&plan.scope.new_gate_invoked===false&&plan.scope.new_mathematical_acceptance===false);
  check("scope.no_accepted_recompile_replay",plan.scope.all623_accepted_sources_recompiled===false&&plan.scope.all623_accepted_sources_replayed===false);
  check("limits.all_unchanged",eq(plan.limits,old.limits)&&eq(api.limits,plan.limits));
  check("limits.fixed_caps",plan.limits.job_minutes===360&&plan.limits.restore_cpu_seconds===1200&&plan.limits.original_proof_stage_limits.proof_action_cpu_seconds===1200&&plan.limits.original_proof_stage_limits.address_space_bytes===8589934592&&plan.limits.gate_outer_wall_seconds===18000);
  const wf=input.workflow.text,wrap=input.wrapper.text;
  for(const literal of [expectedBranch,plan.workflow_path,input.plan.pin.sha256,input.wrapper.pin.sha256,"21559","persist-credentials: false","sparse-checkout-cone-mode: false","cancel-in-progress: false"]){
    check("workflow.literal."+literal,wf.includes(literal));
  }
  check("workflow.no_old_control_identity",!wf.includes("e8_seven_fifteen_three_crop623_native01_v1")&&!wf.includes("research-e8-hosted-seven-fifteen-three-crop623-01"));
  check("workflow.wrapper_guard_not_old",!wf.includes("st_size == 21693")&&wf.includes("21559"));
  check("guard.first_attempt",wrap.includes('GITHUB_RUN_ATTEMPT')&&wrap.includes('== "1"'));
  check("guard.assertions_enabled",wrap.includes("__debug__"));
  check("audit.type_qualification",api.type_audit_qualification==="Full theorem types are bound by exact source/API and strict compilation. The imported audit emits #print axioms only.");
  return {schema:"p196.prefixclock-native01-independent-controls-checks.v1",checks,check_count:checks.length,pass:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),changed_functions:changed,text_groups:{wrapper:4,workflow:8},text_regions:{wrapper:4,workflow:45},json_groups:8,source_status:"UNCOMPILED",runtime_actions:0,original_acquisitions:0,opaque_body_reads:0,LOCAL_commit_GETs:0,ref_actions:0};
}
