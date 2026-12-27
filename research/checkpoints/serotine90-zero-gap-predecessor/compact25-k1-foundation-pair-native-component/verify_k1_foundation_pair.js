function verifyKOneFoundationPairComponent(input, U) {
  "use strict";
  const checks = [];
  function check(label, value) {
    if (!value) throw new Error("K1 source check failed: " + label);
    checks.push({label, status: "PASS"});
  }
  function canon(v) {
    if (Array.isArray(v)) return "[" + v.map(canon).join(",") + "]";
    if (v && typeof v === "object") return "{" + Object.keys(v).sort().map(k => JSON.stringify(k) + ":" + canon(v[k])).join(",") + "}";
    return JSON.stringify(v);
  }
  const eq = (a,b) => canon(a) === canon(b);
  function identity(raw) {
    const r = U.rawIdentity(U.utf8Encode(raw, U.LIMITS.logical_record_bytes));
    return {bytes:r.bytes,sha256:r.sha256,git_blob:r.computed_git_blob};
  }
  const pin = r => ({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob || r.computed_git_blob});
  const samePin = (raw,r) => eq(identity(raw),pin(r));
  const occurrences = (s,t) => t.length ? s.split(t).length-1 : -1;
  function args(header,name) {
    let p=name.length;
    while(/\s/.test(header[p]||"")) p++;
    const names=[];
    while(header[p]==="(") {
      const start=++p;let depth=1;
      while(depth&&p<header.length){if(header[p]==="(")depth++;if(header[p]===")")depth--;p++;}
      if(depth) throw Error("Unclosed binder");
      const group=header.slice(start,p-1),colon=group.indexOf(":");
      if(colon<0) throw Error("Untyped binder");
      names.push(...group.slice(0,colon).trim().split(/\s+/));
      while(/\s/.test(header[p]||""))p++;
    }
    if(header[p]!==":")throw Error("Incomplete public result boundary");
    return names;
  }
  function pyBlock(raw, marker) {
    const at=raw.indexOf(marker);
    if(at<0||raw.indexOf(marker,at+marker.length)>=0)throw Error("Nonunique Python source marker: "+marker);
    const indent=marker.length-marker.trimStart().length;
    const tail=raw.slice(at+marker.length), next=new RegExp("\\n(?= {0,"+indent+"}(?:def |class ))").exec(tail);
    return raw.slice(at,next?at+marker.length+next.index:raw.length).trimEnd();
  }
  const files=input.files, raw=p=>files[p].raw, spec=JSON.parse(raw("scope.json")), binding=JSON.parse(raw("run-binding.inactive.json"));
  const ctl=raw("k1_foundation_pair.py"), old=input.baseline.controller.raw, oldSpec=JSON.parse(input.baseline.scope.raw), oldBinding=JSON.parse(input.baseline.binding.raw);
  const api=JSON.parse(raw("API.json")), types=JSON.parse(raw("FullTypes.json")), closure=JSON.parse(raw("ReadClosure.json"));
  check("source-only input qualification",input.schema==="p196-k1-foundation-pair-complete-source-input-v1"&&input.qualification==="SOURCE_ONLY_STATIC_SOURCE_DATA_CHECKS_NO_PYTHON_LEAN_OR_NATIVE_EXECUTION");
  check("all 21 final files are present",Object.keys(files).length===21);
  for(const [path,f] of Object.entries(files))check("complete final identity: "+path,samePin(f.raw,f.record));
  for(const [name,v] of Object.entries(input.baseline))check("complete baseline identity: "+name,samePin(v.raw,v.record));
  for(const [name,v] of Object.entries(input.authority))check("reused source-control identity: "+name,samePin(v.raw,v.record));
  check("complete Foundation identity",samePin(input.foundation.raw,input.foundation.record)&&pin(input.foundation.record).git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("complete byte utility identity",samePin(input.utility.raw,input.utility.record)&&pin(input.utility.record).git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  check("whole inverse identity",samePin(input.inverse.raw,input.inverse.record));
  const inverse=JSON.parse(input.inverse.raw);
  check("whole inverse counts",eq(inverse.counts,{pairs:21,derivations:3,literal_copies:14,creations:4,stages:36,positions:51}));
  check("inverse selects executed baseline",inverse.baseline_index==="63afdda7568d6fb89205c1bc5f31769bd4720e9a");
  let stages=0,positions=0,copies=0,creations=0;
  for(const p of inverse.pairs){
    let current=p.before;
    let valid=samePin(p.before,p.before_record)&&samePin(p.after,p.after_record)&&current!==undefined;
    for(const stage of p.stages){
      stages++;
      valid=valid&&samePin(current,stage.before_record);
      let end=0,next="",delta=0;
      for(const q of stage.positions){
        positions++;
        valid=valid&&q.before_offset_utf16>=end&&current.slice(q.before_offset_utf16,q.before_offset_utf16+q.before.length)===q.before;
        valid=valid&&q.after_offset_utf16===q.before_offset_utf16+delta;
        valid=valid&&U.utf8Encode(current.slice(0,q.before_offset_utf16),U.LIMITS.logical_record_bytes).length===q.before_offset_bytes;
        next+=current.slice(end,q.before_offset_utf16)+q.after;end=q.before_offset_utf16+q.before.length;
        delta+=q.after.length-q.before.length;
      }
      next+=current.slice(end);
      for(const q of stage.positions)valid=valid&&U.utf8Encode(next.slice(0,q.after_offset_utf16),U.LIMITS.logical_record_bytes).length===q.after_offset_bytes;
      valid=valid&&samePin(next,stage.after_record);current=next;
    }
    check("full forward positions and identities: "+p.path,valid&&current===p.after&&files[p.path].raw===p.after);
    let reverse=p.after;
    for(const stage of [...p.stages].reverse()){
      let end=0,next="";
      for(const q of stage.positions){
        if(reverse.slice(q.after_offset_utf16,q.after_offset_utf16+q.after.length)!==q.after)throw Error("Inverse mismatch "+p.path);
        next+=reverse.slice(end,q.after_offset_utf16)+q.before;end=q.after_offset_utf16+q.after.length;
      }
      reverse=next+reverse.slice(end);
      if(!samePin(reverse,stage.before_record))throw Error("Inverse stage identity "+p.path);
    }
    check("full inverse restoration: "+p.path,reverse===p.before);
    if(p.stages.length===0){copies++;check("literal inherited body: "+p.path,p.before===p.after&&pin(p.after_record).git_blob===p.origin);}
    if(p.origin==="WHOLE_FILE_CREATION"){creations++;check("complete creation: "+p.path,p.before===""&&p.stages.length===1);}
  }
  check("counted 21 pairs / 36 stages / 51 positions",inverse.pairs.length===21&&stages===36&&positions===51&&copies===14&&creations===4);
  check("exact controller baseline",inverse.pairs[0].before===old&&inverse.pairs[0].origin==="b4e2995be267cdf4e78021758f8340a33b4337f2");
  check("exact scope baseline",inverse.pairs[1].before===input.baseline.scope.raw&&inverse.pairs[1].origin==="889d096e4c244ab96239003edff580196c223449");
  check("exact binding baseline",inverse.pairs[2].before===input.baseline.binding.raw&&inverse.pairs[2].origin==="805dd75bd48ac58ed7d474d9cee80fbf94b71a3d");
  const scopeChanges=Object.keys(spec).filter(k=>!eq(spec[k],oldSpec[k]));
  check("only nine scope fields changed",eq(scopeChanges,["schema","status","counts","targets","dependency_closure","paths","fixed_input_files","qualification","source_control"]));
  check("only five inactive binding fields changed",eq(Object.keys(binding).filter(k=>!eq(binding[k],oldBinding[k])),["schema","state","supplier_mode","controller_record","scope_record"]));
  for(const k of ["infrastructure","runtime","limits","allowed_axioms","exporter_limits","admitted_parent","parent_contract","parent_context","compact_producer","preparation_limits","helpers"])
    check("literal protected baseline: "+k,eq(spec[k],oldSpec[k]));
  check("entire CompactInput class literal",pyBlock(ctl,"class CompactInput:")===pyBlock(old,"class CompactInput:"));
  check("entire historical parent validator literal",pyBlock(ctl,"    def validate_parent_receipt(")===pyBlock(old,"    def validate_parent_receipt("));
  check("unchanged strict helper stage implementation",samePin(raw("helpers/standalone_gate.py"),{bytes:47799,git_blob:"c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",sha256:"bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e"}));
  check("unchanged raw exporter",pin(files["helpers/export_stage_bytes.py"].record).git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91");
  check("unchanged exact R95 helper",pin(files["helpers/exact_r95.py"].record).git_blob==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
  check("fixed exact scope pin in controller",ctl.includes("SPEC = "+JSON.stringify(pin(files["scope.json"].record))));
  check("exact controller and scope binding pins",eq(pin(binding.controller_record),pin(files["k1_foundation_pair.py"].record))&&eq(pin(binding.scope_record),pin(files["scope.json"].record)));
  const expectedCounts={fresh_modules:2,new_full_endpoints:5,explicit_arguments:47,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:25,retained_parent_context_files:60,new_fixed_source_audit_files:4,initial_context_files:64,final_context_objects:27,final_context_files:66,accepted_dependency_compiles:0,accepted_dependency_replays:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:30,supplemental_explicit_arguments:17,full_audit_examples:7};
  check("exact 2 / 5 / 47 / 7 / 6 scope",eq(spec.counts,expectedCounts)&&eq(api.counts,expectedCounts)&&ctl.includes(JSON.stringify(expectedCounts)));
  check("25 old objects and 60 whole context records",spec.parent_contract.modules.length===25&&Object.keys(spec.parent_context).length===60);
  check("only Foundation dependency restored",spec.dependency_closure.length===1&&spec.dependency_closure[0].module==="P196.Foundations.LychrelDigitSums"&&eq(pin(spec.dependency_closure[0].source),pin(input.foundation.record)));
  check("accepted Foundation object stays exact",spec.dependency_closure[0].object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&spec.dependency_closure[0].object.bytes===13922984);
  const expectedModules=["P196.Direct196Nongrowth.KOneFirstPair","P196.Direct196Nongrowth.KOneEighteenIncoming"];
  const expectedSources=["4f4d0bc5d556d64d863f18c0e9d85f802732a091","90d7d214965a7589206e6b327523720998448f89"];
  const expectedAudits=["b11b01303e759b1d9b6ab4a29614ca8f40675528","110056805d687d0b1bd361d773ba7b0d09f54cfd"];
  check("exact two target order",eq(spec.targets.map(t=>t.module),expectedModules));
  let primary=0,supplemental=0,exampleCount=0,queryCount=0;
  for(let n=0;n<2;n++){
    const t=spec.targets[n],s=raw(t.source.path),a=raw(t.audit.path);
    check("literal selected source "+n,samePin(s,t.source)&&t.source.git_blob===expectedSources[n]&&t.git_blob===expectedSources[n]);
    check("literal selected combined audit "+n,samePin(a,t.audit)&&t.audit.git_blob===expectedAudits[n]);
    const imports=[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
    check("Foundation-only imports "+n,eq(imports,["P196.Foundations.LychrelDigitSums"])&&eq(t.imports,imports));
    check("audit imports exact target "+n,eq([...a.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[t.module]));
    check("full primary endpoint set "+n,t.endpoints.length===[2,3][n]&&eq(t.full_statements.map(h=>h.endpoint),t.endpoints));
    check("full primary arities "+n,eq(t.full_statements.map(h=>h.explicit_arguments),[[6,4],[4,5,11]][n]));
    const namespace=[...s.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]);
    check("actual theorem namespace "+n,eq(namespace,[t.module.slice(5)]));
    const printed=[...s.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),printedAudit=[...a.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
    check("all actual nonempty source queries "+n,eq(printed,t.source_print_names)&&printed.length===[2,3][n]&&eq(printed.map(p=>namespace[0]+"."+p),t.endpoints));
    check("unique complete imported queries "+n,eq(printedAudit,t.endpoints)&&new Set(printedAudit).size===printedAudit.length&&eq(printedAudit,t.audit_axiom_endpoints));
    check("query status never treats absence as axiom-free "+n,t.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED"&&eq(t.source_axiom_endpoints,t.endpoints));
    queryCount+=printed.length;
    for(const h of t.full_statements){
      const name=h.endpoint.split(".").pop();
      check("full public header/caller "+h.endpoint,
        occurrences(s,h.public_header+" := by")===1&&occurrences(a,h.full_header+h.header_delimiter)===1&&occurrences(a,h.full_call)===1&&
        h.full_header==="example"+h.public_header.slice(("theorem "+name).length)&&eq(args(h.public_header,"theorem "+name),h.argument_names)&&
        eq(args(h.full_header,"example"),h.argument_names)&&h.explicit_arguments===h.argument_names.length&&h.audit_git_blob===expectedAudits[n]);
      primary+=h.explicit_arguments;
    }
    check("one complete supplemental example "+n,t.supplemental_statements.length===1);
    for(const h of t.supplemental_statements){
      check("full supplemental header/caller "+n,
        occurrences(a,h.full_block)===1&&occurrences(a,h.full_header+h.header_delimiter)===1&&h.full_block.includes(h.full_call)&&
        eq(args(h.full_header,"example"),h.argument_names)&&h.explicit_arguments===h.argument_names.length&&h.explicit_arguments===[6,11][n]&&
        t.endpoints.includes(h.endpoint)&&h.audit_git_blob===expectedAudits[n]);
      supplemental+=h.explicit_arguments;
    }
    const ex=[...a.matchAll(/^example\b/gm)];
    check("all combined examples retained "+n,ex.length===[3,4][n]&&t.audit_examples===ex.length&&eq(t.audit_example_arities,[[6,4,6],[4,5,11,11]][n]));
    exampleCount+=ex.length;
    check("exact source/audit context paths "+n,t.context_source===t.module.replaceAll(".","/")+".lean"&&t.context_object===t.module.replaceAll(".","/")+".olean"&&t.context_audit==="ImportedAudits/"+t.module.split(".").pop()+".combined.lean");
    check("new module not in old objects "+n,!spec.parent_contract.modules.includes(t.module)&&!Object.hasOwn(spec.parent_context,t.context_source)&&!Object.hasOwn(spec.parent_context,t.context_object));
    check("no prior attempt or native acceptance "+n,t.prior_native_attempts===0&&t.source_native_acceptance===null);
    check("API exact selected target "+n,eq(api.targets[n],t));
    check("full-types exact public/supplemental boundaries "+n,eq(types.targets[n].public_statements,t.full_statements)&&eq(types.targets[n].supplemental_examples,t.supplemental_statements));
  }
  check("primary30 plus supplemental17 gives47",primary===30&&supplemental===17&&primary+supplemental===47);
  check("seven examples and five distinct queries",exampleCount===7&&queryCount===5);
  check("public type counts",types.primary_endpoints===5&&types.primary_arguments===30&&types.supplemental_arguments===17&&types.total_arguments===47&&types.examples===7);
  const composition=JSON.parse(raw("source-control/CombinedAuditComposition.json"));
  for(let n=0;n<2;n++){
    const a=composition.selections[n],c=a.composition,body=a.supplement.content.slice(c.supplement_prefix_omitted.length);
    check("literal primary/supplementary source history "+n,
      a.supplement.content.startsWith(c.supplement_prefix_omitted)&&body.endsWith(c.supplement_duplicate_axiom_suffix_omitted)&&
      samePin(a.primary.content,a.primary)&&samePin(a.supplement.content,a.supplement)&&
      a.primary.content+c.separator+body.slice(0,-c.supplement_duplicate_axiom_suffix_omitted.length)===raw(spec.targets[n].audit.path));
  }
  const peer=JSON.parse(raw("source-control/CombinedAuditPeerReceipt.json"));
  check("completed 117-check source clearance reused",peer.status==="FULL_LITERAL_READBACK_EXACT_REPRODUCTION_SOURCE_ONLY_UNCOMPILED"&&peer.checks===117&&peer.groups===7&&peer.defects===0&&peer.source_or_audit_changes===0);
  check("combined-audit review whole identities",pin(files["source-control/CombinedAuditPeerReceipt.json"].record).git_blob==="1b779ad29abf67e028ef493e558e068e2ae7811e"&&pin(files["source-control/CombinedAuditPeerReview.json"].record).git_blob==="e1a5b801690a9e1f54a9e6ebc6b6b4204ce2eccc");
  check("no proof or inherited suites rerun",eq(input.no_old_suite_reproduction,{baseline:0,source_proofs:0,combined_audit_117:0})&&spec.source_control.combined_audit_suite_rerun===0&&spec.source_control.source_suites_rerun===0);
  check("three-node / two-edge graph",closure.project_source_nodes===3&&closure.project_import_edges===2&&closure.inter_target_edges===0&&closure.source_graph.length===3);
  for(const row of closure.source_graph)check("graph source and direct imports "+row.module,row.module==="P196.Foundations.LychrelDigitSums"?eq(pin(row.source),pin(input.foundation.record)):eq(pin(row.source),pin(spec.targets.find(t=>t.module===row.module).source))&&eq(row.imports,["P196.Foundations.LychrelDigitSums"]));
  check("ten current component paths",closure.component_files===10&&closure.required_component_paths.length===10&&closure.required_component_paths.every(p=>Object.hasOwn(files,p)));
  check("new4 source/audit paths and two objects",closure.new_source_audit_context_paths.length===4&&closure.new_object_paths.length===2&&new Set([...Object.keys(spec.parent_context),...closure.new_source_audit_context_paths]).size===64&&new Set([...Object.keys(spec.parent_context),...closure.new_source_audit_context_paths,...closure.new_object_paths]).size===66);
  check("final27 object count",25+closure.new_object_paths.length===27&&closure.final_context_objects===27&&closure.final_context_files===66);
  check("two exact compile/replay/audit triplets",eq(api.ordered_stages.map(x=>[x.number,x.kind,x.module]),expectedModules.flatMap((m,n)=>["compile","replay","audit"].map((k,j)=>[n*3+j+1,k,m]))));
  check("only six native stage loop",ctl.includes('for kind in ("compile", "replay", "audit"):')&&occurrences(ctl,"self.stage(number, kind, row, \"NEW_SOURCE\")")===1&&ctl.includes("len(self.stage_records) == 6"));
  check("kernel replay and full audit match unchanged",ctl.includes('require(observations["compile"] == observations["audit"],')&&!/def (?:stage|run_process|remaining)\(/.test(ctl.slice(ctl.indexOf("class KOneFoundationPair"))));
  check("preserve all parent25/60 losslessly",ctl.includes('all(self.objects[m] == old for m, old in self.parent_objects.items())')&&ctl.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
  check("fixed query and example gates execute before install",ctl.indexOf('Frozen source/audit query set differs')<ctl.indexOf('self.context_fixed[row["context_source"]]')&&ctl.indexOf('Literal complete supplemental audit example differs')<ctl.indexOf('self.context_fixed[row["context_source"]]'));
  check("scoped query evidence is recorded",ctl.includes('"source_observed_axioms": observations["compile"]')&&ctl.includes('"source_axiom_query_count": len(row["source_axiom_endpoints"])')&&ctl.includes('"full_audit_example_count": row["audit_examples"]'));
  check("exact acceptance 5/47/30/17/7",ctl.includes('"fresh_full_endpoint_count": 5')&&ctl.includes('"fresh_explicit_arguments": 47')&&ctl.includes('"fresh_primary_explicit_arguments": 30')&&ctl.includes('"fresh_supplemental_explicit_arguments": 17')&&ctl.includes('"fresh_full_audit_examples": 7'));
  check("distinct success and failure output names",ctl.includes('"k1-foundation-pair-acceptance.json"')&&ctl.includes('"FAILED_NO_FULL_K1_FOUNDATION_PAIR_ACCEPTANCE"')&&ctl.includes('"partial_object_presence_is_not_acceptance": True'));
  check("complete failure custody remains",ctl.includes('finally:\n        if gate is not None:\n            gate.close_receipt(failure)')&&ctl.includes('self.export("stage", name)')&&ctl.includes('"component-preparation-failure.json"'));
  check("strict unchanged resource limits",eq(spec.limits,{overall_wall_seconds:1800,overall_cpu_seconds:1800,per_audit_wall_seconds:60,compiler_version_wall_seconds:30,cleanup_wall_seconds:3,virtual_memory_bytes:8589934592,one_cpu:true,threads:1,default_stack_unchanged:true,per_stream_bytes:16777216,per_output_file_bytes:536870912,small_input_bytes:8388608}));
  const helper=raw("helpers/standalone_gate.py");
  check("strict compiler options inherited",helper.includes("-DautoImplicit=false")&&helper.includes("-DElab.async=false")&&helper.includes("-DwarningAsError=true")&&helper.includes("-j1"));
  check("no N4 sidecar or329 debit selected",!ctl.includes("prior_charge")&&!ctl.includes("retry_debit")&&!ctl.includes("native_history")&&spec.infrastructure.length===0&&spec.targets.every(t=>t.prior_native_attempts===0));
  check("inactive exact K1 state",binding.state==="INACTIVE_SOURCE_ONLY_K1_FOUNDATION_PAIR_FUTURE_COMPACT25_UNBOUND"&&binding.supplier_mode==="RESTORE_ACCEPTED25_BUILD_K1_FOUNDATION_PAIR");
  check("current source/base/run/job and paths NULL",["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","whole_compact_carrier_custody","input_root","runtime_root","whole_current_carrier_custody"].every(k=>binding[k]===null));
  check("future current carrier remains NULL",["source_commit","base_commit","run_id","job_id","attempt","artifact_id","archive_record","selection_record","primary_binding_record","selected_files","archive_files","primary_artifact_id","primary_archive_record","root_custody_review"].every(k=>binding.compact_parent[k]===null)&&spec.future_compact_authority===null&&spec.future_current_execution===null);
  check("no component provider or host action",spec.provider_requests_by_component===0&&binding.provider_requests_by_component===0&&api.entry.provider_requests===0&&api.entry.host_included===false&&api.entry.workflow_included===false);
  check("future authenticated input contract unchanged",eq(binding.parent,oldBinding.parent)&&eq(binding.compact_parent,oldBinding.compact_parent)&&eq(spec.admitted_parent,oldSpec.admitted_parent));
  return {schema:"p196-k1-foundation-pair-focused-source-checks-v1",status:"PASS_SOURCE_ONLY_INACTIVE",count:checks.length,counts:spec.counts,inverse_counts:inverse.counts,source_axiom_queries:[2,3],audit_example_arities:[[6,4,6],[4,5,11,11]],current_execution:null,checks,actions:{python_ast:0,python_runtime:0,lean:0,native:0,provider:0,refs:0,workflows:0,inherited_suites:0,source_proof_suites:0,combined_audit_117_suite:0},qualification:"Pure JavaScript source/data verification. Unchanged proof and native helper suites are reused, not executed. No current object acceptance is claimed."};
}
