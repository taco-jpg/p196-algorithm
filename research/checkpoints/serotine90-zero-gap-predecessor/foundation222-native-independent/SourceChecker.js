function reviewFoundation222Integration(input,U) {
  const checks=[];
  function check(id,ok,detail){checks.push({id,status:ok?"PASS":"FAIL",detail:detail===undefined?null:detail});if(!ok)throw Error("Foundation222 integration: "+id);}
  function canon(v){return Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;}
  function equal(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
  function norm(r){if(!r||typeof r!=="object")throw Error("Missing identity");if(r.git_blob!==undefined&&r.computed_git_blob!==undefined&&r.git_blob!==r.computed_git_blob)throw Error("Conflicting Git aliases");return{bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256};}
  function identity(body){return U.rawIdentity(U.utf8Encode(body,33554432));}
  function auth(w,label){check(label,typeof w.body==="string"&&equal(identity(w.body),norm(w.record)),w.record);return w.body;}
  function occurrences(body,needle){if(!needle)return 0;let n=0,p=0;while((p=body.indexOf(needle,p))>=0){n++;p+=needle.length;}return n;}
  function lines(body,re){return [...body.matchAll(re)].map(m=>m[1]);}
  check("input schema",input.schema==="p196-foundation222-independent-complete-integration-input-v1");
  const I=JSON.parse(auth(input.source_input,"whole author source input"));
  const R=JSON.parse(auth(input.review_support,"whole independent support"));
  const IX=JSON.parse(auth(R.author_index,"sole author index"));
  const AR=JSON.parse(auth(R.author_review,"author review"));
  const AC=JSON.parse(auth(R.author_checks,"saved author checks"));
  check("author857 retained without replay",AC.check_count===857&&AC.failed_checks.length===0&&AR.source_gate.invocations===1);
  check("author qualification",IX.status==="SEALED_SOURCE_ONLY_AUTHOR857_EXACT_NINE_ENDPOINTS_222_NATIVE_UNRUN"&&AR.status==="AUTHOR857_SOURCE_DATA_INVERSE_PASS_NATIVE_UNRUN");
  auth(I.utility,"complete original byte utility");
  check("exact utility selected",equal(norm(I.utility.record),norm(IX.source_gate.utility)));
  const V=JSON.parse(auth(I.inverse,"whole inverse")),P=V.source_pool;
  check("60 complete pooled bodies",Object.keys(P).length===60);
  for(const [git,w] of Object.entries(P)){auth(w,"pool "+git);check("pool key "+git,git===w.record.computed_git_blob);}
  function body(r){const p=P[norm(r).computed_git_blob];if(!p||!equal(norm(p.record),norm(r)))throw Error("Missing exact source body "+norm(r).computed_git_blob);return p.body;}
  function json(r){return JSON.parse(body(r));}
  const H=body(IX.selected.controller),S=json(IX.selected.scope),B=json(IX.selected.inactive),API=json(IX.api),O=json(IX.output_contract),T=json(IX.type_closure);
  check("selected interface pins",equal(API.selected,IX.selected)&&equal(O.selected,IX.selected)&&equal(norm(T.scope),norm(IX.selected.scope)));
  check("three immutable source pins",IX.selected.controller.computed_git_blob==="50067bd6c35de6beadc3ed04a071ecc75c6b1fe6"&&IX.selected.scope.computed_git_blob==="bf0975316d0cfc0959c9e832cc52e64a631d9669"&&IX.selected.inactive.computed_git_blob==="c71a4696ffdc502f3244fb5736539d478ae2ab1b");
  check("controller exact spec literal",equal(norm(JSON.parse(H.match(/^SPEC = (.+)$/m)[1])),norm(IX.selected.scope)));
  const counts={fresh_modules:2,new_full_endpoints:9,explicit_arguments:222,source_compiles:2,same_object_replays:2,full_audit_files:2,native_stages:6,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:4,initial_context_objects:1,initial_context_files:6,final_context_objects:3,final_context_files:8,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:222,supplemental_explicit_arguments:0,full_audit_examples:9};
  for(const [label,c] of [["scope",S.counts],["controller",JSON.parse(H.match(/^COUNTS = (.+)$/m)[1])],["api",API.counts],["output",O.counts],["types",T.counts],["index",IX.scope]])check(label+" exact counts",equal(c,counts));
  check("scope entry predicates applicable",S.schema==="p196-foundation222-strict-foundation-spec-v1"&&S.status==="INACTIVE_SOURCE_ONLY_EXACT_222_PENDING_NATIVE"&&H.includes('spec["schema"] == "'+S.schema+'"')&&H.includes('spec["status"] == "'+S.status+'"'));
  check("inactive current binding is distinct from required active state",B.schema===API.binding.schema&&B.state==="INACTIVE_SOURCE_ONLY_NO_CURRENT_FOUNDATION_COPY_OR_EXECUTION"&&API.binding.active_state==="ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_222"&&B.state!==API.binding.active_state);
  check("active binding exact state/supplier guards",H.includes('binding["state"] == "'+API.binding.active_state+'"')&&H.includes('binding["supplier_mode"] == "'+B.supplier_mode+'"')&&API.binding.supplier_mode===B.supplier_mode);
  check("inactive selected identity joins",equal(norm(B.controller_record),norm(IX.selected.controller))&&equal(norm(B.scope_record),norm(IX.selected.scope)));
  check("23 binding keys",Object.keys(B).length===23&&equal(Object.keys(B).sort(),API.binding.keys.slice().sort()));
  check("14 future binding fields NULL",API.binding.current_null_fields.length===14&&API.binding.current_null_fields.every(k=>B[k]===null));
  check("scope future authority remains NULL",S.future_current_execution===null&&S.future_carrier_authority===null&&S.future_foundation_copy===null&&API.current_carrier===null&&API.current_execution===null&&API.current_native_acceptance===null);
  const selected=new Map(V.selected_runtime.map(r=>[r.path,r.record])),base=new Map(V.baseline_runtime.map(r=>[r.path,r.record]));
  check("runtime inventory sizes",selected.size===19&&V.selected_runtime.length===19&&base.size===29&&V.runtime_pairs.length===19);
  check("author runtime publication exact",equal(IX.runtime_files,V.selected_runtime));
  for(const p of V.runtime_pairs)check("whole runtime pair "+p.path,equal(norm(selected.get(p.path)),norm(p.after))&&typeof body(p.before)==="string"&&typeof body(p.after)==="string"&&(p.unchanged?equal(norm(p.before),norm(p.after)):true));
  check("all removed donor paths accounted",equal([...base.keys()].filter(k=>!selected.has(k)).sort(),V.removed_donor_runtime_paths.slice().sort()));
  let stages=0,positions=0;
  for(const d of V.derivations){
    let current=body(d.before);
    for(const stage of d.stages){stages++;check(d.role+" stage-before "+stage.label,equal(identity(current),norm(stage.before)));
      for(const span of stage.spans){
        check(d.role+" span-before "+positions,equal(identity(current),norm(span.before_record)));
        const pos=span.positions;
        check(d.role+" positioned text "+positions,Array.isArray(pos)&&pos.length>0&&pos.every((p,i)=>Number.isInteger(p)&&p>=0&&current.slice(p,p+span.old_text.length)===span.old_text&&(i===0||p>=pos[i-1]+span.old_text.length)));
        let forward=current;
        for(let i=pos.length-1;i>=0;i--)forward=forward.slice(0,pos[i])+span.new_text+forward.slice(pos[i]+span.old_text.length);
        check(d.role+" span-after "+positions,equal(identity(forward),norm(span.after_record)));
        let reverse=forward;const reversePositions=pos.map((p,i)=>p+i*(span.new_text.length-span.old_text.length));
        for(let i=reversePositions.length-1;i>=0;i--){const p=reversePositions[i];if(reverse.slice(p,p+span.new_text.length)!==span.new_text)throw Error("Reverse span missing");reverse=reverse.slice(0,p)+span.old_text+reverse.slice(p+span.new_text.length);}
        check(d.role+" exact reverse "+positions,reverse===current);current=forward;positions+=pos.length;
      }
      check(d.role+" stage-after "+stage.label,equal(identity(current),norm(stage.after)));
    }
    check(d.role+" final whole derivation",current===body(d.after));
  }
  check("7 derivations10 stages55 positions",V.derivations.length===7&&stages===10&&positions===55);
  check("no supplied proof/audit modification",V.mathematical_source_changes===0&&V.audit_source_changes===0&&V.old_gate_replays===0&&V.actual_native_invocations===0);
  const donor=json(V.baseline_runtime.find(x=>x.path==="scope.json").record);
  for(const field of ["runtime","limits","allowed_axioms","foundation","foundation_context","foundation_authority","helpers","exact_runtime_zip_record","native_group_caps","prior_native_costs"])check("literal177 "+field,equal(S[field],donor[field]));
  for(const helper of S.helpers)check("literal helper "+helper.path,equal(norm(selected.get(helper.path)),norm(base.get(helper.path)))&&equal(norm(helper.record),norm(selected.get(helper.path))));
  const paths=["foundation222.py","scope.json","run-binding.inactive.json",...S.helpers.map(x=>x.path),...S.authority_files.map(x=>x.path),...S.fixed_input_files.map(x=>x.path)];
  check("complete source path closure",equal([...selected.keys()].sort(),paths.slice().sort())&&new Set(paths).size===19);
  for(const row of [...S.helpers,...S.authority_files])check("authority alias "+row.path,selected.has(row.path)&&equal(norm(row.record),norm(selected.get(row.path))));
  for(const row of S.fixed_input_files)check("source/audit alias "+row.path,selected.has(row.path)&&equal(norm(row),norm(selected.get(row.path))));
  const handoff=json(S.source_control.handoff_record),proposal=json(S.source_control.prior_proposal_record),meta=json(S.source_control.target_metadata_record),author=json(S.source_control.author_reproduction_record),peer=json(S.source_control.independent_reproduction_record),report=json(S.source_control.independent_report_record);
  check("exact authoritative candidate and peer",S.source_control.handoff_record.git_blob==="7dd6d64787eaf1dd2145ed4c94cbb958a04af35d"&&S.source_control.independent_reproduction_record.git_blob==="c79193d7aaa5681b74a0cbef9e34150d2c6cf479"&&S.source_control.independent_report_record.git_blob==="8dac9234f4e07b879d17157b1737b3a631646503");
  check("handoff entry predicates",handoff.schema==="p196-next-foundation222-source-reviewed-v1"&&handoff.status==="INDEPENDENT_SOURCE_REVIEW_CLOSED_RESERVED_AFTER177_NOT_ACTIVATED"&&handoff.all_candidate_source_review_complete===true&&Object.values(handoff.native_bindings).every(v=>v===null));
  check("handoff exact scope/order",equal(handoff.scope,{fresh_modules:2,public_endpoints:9,explicit_arguments:222,strict_stages:6,order:S.targets.map(x=>x.module),accepted_dependencies_recompile:0}));
  check("handoff Foundation context",equal(handoff.context,[{module:S.foundation.module,selected_source:S.foundation.source.git_blob,accepted_object:S.foundation.object.git_blob,copy_authority:S.foundation_authority.record.git_blob}]));
  check("target metadata entry predicates",meta.schema==="p196-foundation222-exact-target-selection-v1"&&meta.status==="SOURCE_ONLY_NATIVE_UNRUN"&&meta.source_review_complete===true&&equal(meta.targets,S.targets));
  check("review reference joins",equal(meta.source_review_references,handoff.reviews)&&equal(meta.source_review_references,S.source_control.source_review_references));
  check("metadata native absence",["current_execution","current_carrier","current_runtime_materialization","current_foundation_copy","current_native_acceptance"].every(k=>meta[k]===null)&&meta.mathematical_source_changes===0&&meta.audit_changes===0&&meta.source_review_reruns===0);
  check("closed1180+22 authority predicates",peer.schema==="p196-independent-high17-one-branch-reproduction-v1"&&peer.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&peer.checks===1180&&peer.findings===22&&peer.native===0&&report.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&report.check_count===1180&&report.finding_count===22&&report.performed.native===0);
  check("historical pending annotation retained, closed peer selected",author.schema==="p196-high17-one-exclusion-reproduction-v1"&&author.status==="SOURCE_ONLY_UNCOMPILED"&&author.native===0&&S.source_control.historical_author_pending_peer_annotation_preserved===true&&S.source_control.closed_peer_successor_is_authoritative===true);
  check("only two selected222 modules",equal(S.targets.map(x=>x.module),["P196.Direct196Nongrowth.HighSeventeenThirdFuturePorts","P196.Direct196Nongrowth.HighSeventeenOneTwelfthMatched"])&&S.infrastructure.length===0);

  const arities=[[32,15,19,29,30,20,20],[29,28]],authorRoles=["forward165","older57"],peerRoles=["foundation_forward","matched"],reportRoles=["forward","matched"];
  let endpointCount=0,argumentCount=0;
  for(let i=0;i<2;i++){
    const t=S.targets[i],sup=handoff.modules[i],old=proposal.modules[i],source=body(t.source),audit=body(t.audit),originalMeta=json(t.source_metadata),type=T.targets[i],label="module"+(i+1);
    check(label+" supplied and prior proposal bytes literal",source===sup.source.raw&&audit===sup.audit.raw&&source===old.source.raw&&audit===old.audit.raw&&body(t.source_metadata)===sup.metadata.raw&&sup.metadata.raw===old.metadata.raw);
    check(label+" source/audit/meta identity",equal(norm(sup.source),norm(t.source))&&equal(norm(sup.audit),norm(t.audit))&&equal(norm(sup.metadata),norm(t.source_metadata)));
    check(label+" closed peer roles",equal(norm(author.current_sources[authorRoles[i]]),norm(t.source))&&equal(norm(peer.current[peerRoles[i]].source),norm(t.source))&&equal(norm(peer.current[peerRoles[i]].audit),norm(t.audit))&&equal(norm(report.current[reportRoles[i]].source),norm(t.source))&&equal(norm(report.current[reportRoles[i]].audit),norm(t.audit)));
    check(label+" original metadata",equal(originalMeta,JSON.parse(sup.metadata.raw))&&originalMeta.module===t.module&&originalMeta.native===0&&equal(originalMeta.endpoints,sup.interfaces));
    check(label+" source-only target",t.prior_native_attempts===0&&t.source_native_acceptance===null&&t.supplemental_statements.length===0);
    check(label+" Foundation-only import",equal(lines(source,/^import (\S+)$/gm),["P196.Foundations.LychrelDigitSums"])&&equal(t.imports,["P196.Foundations.LychrelDigitSums"])&&equal(lines(audit,/^import (\S+)$/gm),[t.module]));
    check(label+" exact namespace",equal(lines(source,/^namespace (\S+)$/gm),[t.module])&&equal(lines(source,/^end (\S+)$/gm),[t.module])&&t.source_query_namespace===t.module);
    check(label+" short query qualification",equal(lines(source,/^#print axioms (\S+)$/gm),t.source_query_tokens)&&equal(t.source_query_tokens.map(x=>t.module+"."+x),t.endpoints)&&equal(t.source_print_names,t.endpoints));
    check(label+" all source/audit queries",equal(lines(audit,/^#print axioms (\S+)$/gm),t.endpoints)&&equal(t.source_axiom_endpoints,t.endpoints)&&equal(t.audit_axiom_endpoints,t.endpoints)&&t.source_axiom_query_status==="ALL_PUBLIC_ENDPOINTS_QUERIED");
    check(label+" complete caller counts",t.full_statements.length===arities[i].length&&equal(t.audit_example_arities,arities[i])&&lines(audit,/^(example)(?:\s|$)/gm).length===arities[i].length);
    check(label+" complete typed closure",Object.keys(type).every(k=>equal(type[k],t[k])));
    check(label+" no forbidden proof escape",!/\b(?:sorry|admit)\b/.test(source)&&!/\b(?:sorry|admit)\b/.test(audit)&&!/^\s*(?:axiom|unsafe)\b/m.test(source)&&!/^\s*(?:axiom|unsafe)\b/m.test(audit));
    for(let j=0;j<t.full_statements.length;j++){
      const f=t.full_statements[j],original=sup.interfaces[j],id=label+" endpoint"+(j+1);endpointCount++;argumentCount+=f.explicit_arguments;
      check(id+" public interface literal",f.endpoint===t.module+"."+original.name&&f.public_header===original.header.trimEnd()&&f.return_type===original.return_type&&f.explicit_arguments===original.arity&&equal(f.argument_names,original.arguments)&&equal(f.arguments.map(a=>a.name),original.arguments));
      check(id+" full explicit binders and call",f.explicit_arguments===arities[i][j]&&f.arguments.length===arities[i][j]&&f.full_call===f.full_call_token+" "+f.argument_names.join(" ")&&f.full_call_resolved_endpoint===f.endpoint);
      check(id+" source/audit full blocks",occurrences(source,f.public_header+" := by")===1&&occurrences(audit,f.full_block)===1&&occurrences(audit,f.full_header+f.header_delimiter)===1&&occurrences(audit,"  exact "+f.full_call+"\n")===1);
      check(id+" caller namespace resolution",f.full_call_token===f.endpoint||(f.full_call_token===original.name&&audit.split("\n").filter(l=>l==="open "+t.module).length===1));
    }
  }
  check("9 endpoints222 arguments",endpointCount===9&&argumentCount===222);
  check("one exact Foundation pair",S.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2"&&S.foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3"&&Object.keys(S.foundation_context).length===2);
  check("3-node closure only",equal(S.dependency_closure.nodes,[S.foundation.module,...S.targets.map(t=>t.module)])&&equal(S.dependency_closure.edges,S.targets.map(t=>({from:t.module,to:S.foundation.module})))&&S.dependency_closure.old_native_stages===0&&S.dependency_closure.other_parent_objects_installed===0);
  check("strict initial6 paths",equal(S.dependency_closure.initial_context_paths,[...Object.keys(S.foundation_context),...S.targets.flatMap(t=>[t.context_source,t.context_audit])])&&new Set(S.dependency_closure.initial_context_paths).size===6);
  check("strict final3 object paths",equal(S.dependency_closure.final_object_paths,[S.foundation.context_object,...S.targets.map(t=>t.context_object)]));
  check("direct3 and complete30-field copy",equal(API.direct_input_files,[...Object.keys(S.foundation_context).map(p=>S.paths.foundation_context+"/"+p),S.paths.foundation_copy_receipt])&&S.foundation_copy_contract.required_fields.length===30&&new Set(S.foundation_copy_contract.required_fields).size===30&&equal(API.copy_contract,S.foundation_copy_contract));
  check("copy/binding contracts join",S.foundation_copy_contract.schema==="p196-foundation222-foundation-copy-v1"&&equal(O.binding_and_copy.binding,API.binding)&&equal(O.binding_and_copy.copy,API.copy_contract)&&O.binding_and_copy.separate_originals_count===2);
  check("finite group1200 prior0",equal(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&equal(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0})&&S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.threads===1&&S.limits.per_audit_wall_seconds===60&&S.limits.cleanup_wall_seconds===3);
  check("original axiom allowlist",equal(S.allowed_axioms,["Classical.choice","Quot.sound","propext"]));
  const stageNames=Array.from({length:2},(_,i)=>["compile","replay","audit"].map((kind,j)=>String(3*i+j+1).padStart(2,"0")+"-"+kind)).flat();
  const raw=[];for(const phase of ["before-native","after-native"]){for(const suffix of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/compiler-"+phase+"/"+suffix);raw.push("compiler-"+phase+".json");}
  for(const stage of stageNames){for(const suffix of ["started.json","process-result.json","stdout.bin","stderr.bin"])raw.push("stages/"+stage+"/"+suffix);raw.push("stage-inputs/"+stage+".json","stage-results/"+stage+".json");}
  raw.push("foundation222-foundation-validation.json","foundation222-acceptance.json","attempt-result.json");
  check("literal49 success originals",raw.length===49&&new Set(raw).size===49&&equal(raw,API.output.native_raw_members)&&equal(O.native_output,API.output));
  check("six stages and bounded raw export",S.exporter_limits.raw_export_max_files===49&&S.exporter_limits.raw_export_chunk_bytes===32768&&equal(S.output_contract.native_stage_prefixes,stageNames)&&S.output_contract.success_raw_members===49);
  check("host2 remain distinct and future framing unbound",equal(S.output_contract.separate_host_originals,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"])&&S.output_contract.separate_host_originals_added_to_native===false&&API.output.separate_host_prefix===null&&API.output.separate_host_transfer_ids===null);
  const anchors=[
    ['self.prepare()\n        self.observed_compiler("before-native")',"preparation before compiler"],
    ['for row in self.scope["targets"]:\n            observations = {}\n            for kind in ("compile", "replay", "audit"):','serial two-target triple'],
    ['observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")',"unchanged strict stage"],
    ['set(observations["compile"]) == set(row["source_axiom_endpoints"])',"all source observations"],
    ['set(observations["audit"]) == set(row["endpoints"])',"all audit observations"],
    ['observations["compile"][endpoint] == observations["audit"][endpoint]',"exact observation agreement"],
    ['self.observed_compiler("after-native")',"after compiler observation"],
    ['len(self.accepted) == 2 and len(self.objects) == 3 and len(final) == 8',"strict final epoch"],
    ['len(self.stage_records) == 6 and all(r["status"] == "PASS" for r in self.stage_records)',"six PASS stages"],
    ['all(self.objects[m] == old for m, old in self.parent_objects.items())',"parent object immutable"],
    ['all(final[p] == old for p, old in self.parent_snapshot.items())',"parent context immutable"],
    ['self.protected_unchanged(full=True)',"protected sources/runtime/carrier"],
    ['caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)',"cumulative wall"],
    ['caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)',"cumulative CPU"],
    ['exact_paths(self.inputs) == expected_inputs',"complete direct input"],
    ['copy["historical_archive_extractions"] == 0',"no old extraction"],
    ['copy["accepted_dependency_compiles"] == 0',"no accepted compile"],
    ['copy["accepted_dependency_replays"] == 0',"no accepted replay"],
    ['copy["accepted_dependency_audits"] == 0',"no accepted audit"],
    ['"partial_object_presence_is_not_acceptance": True',"partial object not acceptance"],
    ['"completed_prefix_requires_separate_root_and_peer_admission": failure is not None',"prefix requires separate authority"],
    ['len(self.raw_exporter.completed) == 49',"complete raw success"]
  ];
  for(const [needle,label] of anchors)check(label,H.includes(needle));
  check("serial triple before accepted entry",H.indexOf('for kind in ("compile", "replay", "audit")')<H.indexOf('self.accepted[row["module"]] ='));
  check("after compiler before acceptance write",H.indexOf('self.observed_compiler("after-native")')<H.indexOf('g.write_json(self.evidence / "foundation222-acceptance.json", receipt)'));
  check("binding check before construction",H.indexOf('check_binding(binding, spec)',H.indexOf("def main():"))<H.indexOf('gate = Foundation222(',H.indexOf("def main():")));
  check("physical carrier/runtime authentication preserved",H.includes('g.require_identity(self.carrier_record, b["current_carrier_record"], "whole current carrier")')&&H.includes('self.runtime_records, runtime_raw, _ = g.runtime_inventory(s, self.runtime)'));
  check("no provider/ref code added",!/\b(?:requests|urllib|subprocess|git)\.(?:get|post|run|Popen|check_output)/.test(H)&&!H.includes("urlopen("));
  check("review execution limits",Object.values(R.forbidden_operations).every(v=>v===0)&&R.future_current_execution===null&&R.future_current_carrier===null&&R.future_native_acceptance===null);
  return {schema:"p196-foundation222-independent-source-integration-checks-v1",status:"PASS_SOURCE_ONLY_NO_NATIVE_ACCEPTANCE",selected:IX.selected,source_packet:IX.authoritative_candidate,reused_closed_source_peer:IX.closed_source_peer,counts,context:{parent:{objects:1,files:2},initial:{objects:1,files:6},final:{objects:3,files:8}},inverse:{runtime_pairs:19,derivations:7,stages,positions,pool_bodies:60},raw_success_members:49,separate_host_originals:2,author857_reexecutions:0,native:0,actual_reader:0,decoder:0,fixture:0,old_proof_replays:0,qualification:"JavaScript source/data integration review only. No Python AST or Lean compilation. Neither full nor partial native acceptance is claimed.",checks,failed_checks:checks.filter(c=>c.status!=="PASS"),check_count:checks.length};
}
