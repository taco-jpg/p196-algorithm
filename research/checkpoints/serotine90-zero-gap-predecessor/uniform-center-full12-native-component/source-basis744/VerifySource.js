function verifyUniformCenterFull12Source(input,U) {
  const checks=[];function ok(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
  const identity=body=>U.rawIdentity(U.utf8Encode(body,33554432));
  const pin=r=>({bytes:r.bytes,git_blob:r.git_blob||r.computed_git_blob,sha256:r.sha256});
  const same=(a,b)=>JSON.stringify(pin(a))===JSON.stringify(pin(b));
  const canonical=v=>Array.isArray(v)?v.map(canonical):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v);
  const equal=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  ok("source-only schema",input.schema==="p196-uniform-center-full12-native-source-input-v1");
  const inverse=input.inverse,pool=inverse.pool;
  ok("twenty complete runtime pairs",inverse.pairs.length===20&&Object.keys(input.files).length===20);
  ok("three adapted and seventeen literal pairs",inverse.counts.changed_pairs===3&&inverse.counts.literal_pairs===17);
  ok("42 stages and59 positioned source edits",inverse.counts.stages===42&&inverse.counts.positions===59);
  const seen=new Set();
  for(const [i,p]of pool.entries()){ok("whole pool identity "+i,same(identity(p.body),p.record));ok("unique complete pool body "+i,!seen.has(pin(p.record).git_blob));seen.add(pin(p.record).git_blob);}
  function body(ref){ok("valid complete body reference "+ref,Number.isInteger(ref)&&ref>=0&&ref<pool.length);return pool[ref].body;}
  const files={};for(const [path,f]of Object.entries(input.files)){files[path]=body(f.body_ref);ok("selected file identity "+path,same(identity(files[path]),f.record));}
  for(const pair of inverse.pairs){
    const original=body(pair.before.body_ref),expected=body(pair.after.body_ref);let current=original;
    ok("pair original "+pair.path,same(identity(original),pair.before.record));
    ok("pair selected "+pair.path,same(identity(expected),pair.after.record));
    for(const [i,stage]of pair.stages.entries()){
      ok(pair.path+" before "+i,same(identity(current),stage.before));
      let next="",end=0;
      for(const [j,span]of stage.positions.entries()){ok(pair.path+" ordered span "+i+"/"+j,span.offset_utf16>=end);ok(pair.path+" exact removed "+i+"/"+j,current.slice(span.offset_utf16,span.offset_utf16+span.removed.length)===span.removed);next+=current.slice(end,span.offset_utf16)+span.inserted;end=span.offset_utf16+span.removed.length;}
      next+=current.slice(end);ok(pair.path+" after "+i,same(identity(next),stage.after));current=next;
    }
    ok("whole forward "+pair.path,current===expected);
    for(const [i,stage]of [...pair.stages].reverse().entries()){
      ok(pair.path+" reverse starting record "+i,same(identity(current),stage.after));
      let delta=0;const spans=stage.positions.map(s=>{const q={...s,insert_offset:s.offset_utf16+delta};delta+=s.inserted.length-s.removed.length;return q;});
      for(const [j,s]of spans.reverse().entries()){ok(pair.path+" reverse span "+i+"/"+j,current.slice(s.insert_offset,s.insert_offset+s.inserted.length)===s.inserted);current=current.slice(0,s.insert_offset)+s.removed+current.slice(s.insert_offset+s.inserted.length);}
      ok(pair.path+" restored stage "+i,same(identity(current),stage.before));
    }
    ok("whole inverse "+pair.path,current===original);
    ok("runtime pair selection "+pair.path,files[pair.path]===expected);
  }
  const scope=JSON.parse(files["scope.json"]),binding=JSON.parse(files["run-binding.inactive.json"]),control=files["uniform_center_full12.py"];
  const donor=JSON.parse(body(inverse.pairs.find(p=>p.path==="scope.json").before.body_ref));
  const target=scope.targets[0],statement=target.full_statements[0],source=files[target.source.path],audit=files[target.audit.path];
  const module="P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile",endpoint=module+".centered_four_family_seven_steps";
  ok("exact selected proof source",target.git_blob==="4a2326e2e4e784e724c4b5688ea2e4adccf5381d"&&same(identity(source),target.source));
  ok("exact unchanged full12 audit",target.audit.git_blob==="1b7359bcc99fff345b52769e8be652fa9a78ce39"&&same(identity(audit),target.audit));
  ok("single module and endpoint",scope.targets.length===1&&target.module===module&&equal(target.endpoints,[endpoint]));
  ok("one full12 audit",target.full_statements.length===1&&target.audit_examples===1&&equal(target.audit_example_arities,[12])&&statement.explicit_arguments===12);
  ok("no supplemental scope",equal(target.supplemental_statements,[])&&target.supplemental_explicit_arguments===0&&equal(scope.infrastructure,[]));
  const expectedCounts={fresh_modules:1,new_full_endpoints:1,explicit_arguments:12,source_compiles:1,same_object_replays:1,full_audit_files:1,native_stages:3,retained_parent_objects:1,retained_parent_context_files:2,new_fixed_source_audit_files:2,initial_context_objects:1,initial_context_files:4,final_context_objects:2,final_context_files:5,accepted_dependency_compiles:0,accepted_dependency_replays:0,accepted_dependency_audits:0,infrastructure_compiles:0,canonical_ledger_entries_added:0,primary_explicit_arguments:12,supplemental_explicit_arguments:0,full_audit_examples:1};
  ok("strict exact1/2 to1/4 to2/5 counts",equal(scope.counts,expectedCounts));
  ok("literal controller counts",control.includes("COUNTS = "+JSON.stringify(expectedCounts)));
  for(const key of ["runtime","limits","allowed_axioms","native_group_caps","prior_native_costs","foundation","foundation_context","foundation_authority","helpers"])ok("unchanged accepted Foundation/native field "+key,equal(scope[key],donor[key]));
  ok("R95 exact runtime",scope.runtime.manifest_sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&scope.runtime.regular_file_count===4672);
  ok("Foundation source8a865",scope.foundation.source.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ok("Foundation object63f80",scope.foundation.object.git_blob==="63f80c5d3211e3835241337b7622593246519fb3");
  ok("one1200 prior0 group",equal(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&equal(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0}));
  ok("nominal1800 limits unchanged",scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800);
  ok("8GiB one CPU",scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1);
  ok("full imported audit cap60",scope.limits.per_audit_wall_seconds===60);
  ok("exact Foundation-only import",equal([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[scope.foundation.module]));
  ok("exact target-only audit import",equal([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[module]));
  ok("literal dependency edge",equal(scope.dependency_closure.nodes,[scope.foundation.module,module])&&equal(scope.dependency_closure.edges,[{from:module,to:scope.foundation.module}]));
  ok("exact four initial paths",equal(scope.dependency_closure.initial_context_paths,[...Object.keys(scope.foundation_context),target.context_source,target.context_audit]));
  ok("exact two final objects",equal(scope.dependency_closure.final_object_paths,[scope.foundation.context_object,target.context_object]));
  ok("source NOT_QUERIED",target.source_axiom_query_status==="NOT_QUERIED"&&equal(target.source_axiom_endpoints,[])&&equal(target.source_print_names,[]));
  ok("source really has no queries",![...source.matchAll(/^#print axioms (\S+)$/gm)].length);
  ok("audit queries the complete endpoint",equal([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),[endpoint]));
  ok("audit endpoint selected",equal(target.audit_axiom_endpoints,[endpoint]));
  ok("empty compile print observation is not dependency set",scope.source_control.empty_compile_observation_is_not_empty_dependency_set===true&&scope.output_contract.source_observed_axioms===null);
  ok("no inferred empty source axioms",control.includes('"source_observed_axioms": None')&&!control.includes('"source_observed_axioms": observations["compile"]'));
  ok("separate raw compile print observation",control.includes('"source_print_observations": observations["compile"]'));
  ok("observed dependencies only full audit after replay",control.includes('"dependency_observation_origin": "IMPORTED_FULL12_AUDIT_AFTER_SAME_OBJECT_KERNEL_REPLAY"')&&control.includes('"observed_axioms": observations["audit"]'));
  ok("no new proof holes",!/\b(?:sorry|admit|native_decide)\b/.test(source)&&!/\b(?:sorry|admit|native_decide)\b/.test(audit));
  ok("ordinary allowed axioms",equal([...scope.allowed_axioms].sort(),["Classical.choice","Quot.sound","propext"]));
  const publicStart=source.indexOf("theorem centered_four_family_seven_steps "),publicEnd=source.indexOf(" := by",publicStart);
  ok("complete literal public header",publicStart>=0&&publicEnd>publicStart&&source.slice(publicStart,publicEnd)===statement.public_header);
  const actualArgs=[];let pos=statement.public_header.indexOf("(");
  while(pos<statement.public_header.length){while(/\s/.test(statement.public_header[pos]||""))pos++;if(statement.public_header[pos]!=="(")break;let depth=1,j=pos+1;while(depth&&j<statement.public_header.length){if(statement.public_header[j]==="(")depth++;if(statement.public_header[j]===")")depth--;j++;}ok("balanced full12 binder "+actualArgs.length,depth===0);const x=statement.public_header.slice(pos+1,j-1),sep=x.indexOf(" : ");ok("typed binder "+actualArgs.length,sep>0);actualArgs.push({name:x.slice(0,sep),type:x.slice(sep+3)});pos=j;}
  ok("all12 original binder names",equal(actualArgs.map(a=>a.name),input.expected.arguments)&&actualArgs.length===12);
  ok("all12 exact argument types",equal(actualArgs,statement.arguments));
  ok("full quantified imported type",statement.full_header==="example : "+statement.complete_type);
  ok("exact entire function application",statement.header_delimiter===" := "&&statement.full_call==="@"+endpoint);
  ok("one entire unchanged imported block",statement.full_block===statement.full_header+statement.header_delimiter+statement.full_call&&audit.split(statement.full_block).length===2);
  ok("one imported example",([...audit.matchAll(/^example(?:\s|$)/gm)]).length===1);
  for(const [name,f]of Object.entries(input.files))if(name.startsWith("authority/"))ok("exact listed authority "+name,scope.authority_files.some(r=>r.path===name&&same(r.record,f.record)));
  ok("all13 authorities present",scope.authority_files.length===13);
  const A=name=>JSON.parse(files["authority/"+name]);
  const authority=A("foundation-copy-authority.json"),root=A("admitted25-root.original.json"),peer=A("admitted25-peer.original.json");
  ok("historical authority schema unchanged",authority.schema==="p196-root179-critical-ancestry3-foundation-authority-v1"&&control.includes('authority["schema"] == "p196-root179-critical-ancestry3-foundation-authority-v1"'));
  ok("historical authority pair joins",same(authority.source,scope.foundation.source)&&same(authority.object,scope.foundation.object));
  ok("whole25 past context retained as authority only",Object.keys(root.retained_context).length===60&&Object.keys(peer.final25_objects).length===25&&equal(root.retained_context,peer.final60_context));
  for(const [path,r]of Object.entries(scope.foundation_context)){ok("Root admitted pair "+path,same(root.retained_context[path],r));ok("peer admitted pair "+path,same(peer.final60_context[path],r));}
  const packet=A("uniform-center-source-packet.original.json"),author=A("uniform-center-author-review.original.json"),oldPeer=A("uniform-center-independent-reproduction.original.json"),adapter=A("uniform-center-import-adapter.original.json"),metadata=A("uniform-center-endpoints.original.json"),handoff=A("uniform-center-final-handoff.original.json"),importPeer=A("uniform-center-import-peer-reproduction.original.json"),importReport=A("uniform-center-import-peer-report.original.json"),importPacket=A("uniform-center-import-source-packet.original.json");
  ok("exact original1593 review reused",author.passed===true&&author.checks.length===1593&&same(author.source,packet.source)&&same(author.audit,target.audit));
  ok("exact original2917 review reused",oldPeer.checks===2917&&oldPeer.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&same(oldPeer.candidate.source,packet.source));
  ok("exact focused121 import report reused",importReport.passed===true&&importReport.checks_count===121&&importReport.findings_count===14&&importPeer.verdict.checks===121&&importPeer.reused_uniform.replayed===false);
  ok("import peer selected source",same(importReport.modules.find(m=>m.tag==="uniform").current_source,target.source)&&same(importPacket.source,target.source));
  ok("complete original import inverse",adapter.original_source.body.startsWith(adapter.exact_edit.removed)&&source===adapter.exact_edit.inserted+adapter.original_source.body.slice(adapter.exact_edit.removed.length));
  ok("only exact initial import changed",equal(adapter.exact_edit,{offset_utf16:0,removed:"import P196.Direct196Nongrowth.Foundation\n",inserted:"import P196.Foundations.LychrelDigitSums\n"}));
  ok("source proof/API unchanged after import",adapter.public_header_or_proof_body_changes===0&&adapter.original_peer_context_preserved===true&&adapter.actual_native_calls===0);
  ok("owner final scope1/1/12/3",handoff.scope.new_modules===1&&handoff.scope.full_endpoints===1&&handoff.scope.explicit_argument_total===12&&handoff.scope.maximum_compile_replay_audit_stages===3);
  ok("owner complete source bytes",handoff.modules[0].source.raw===source&&same(handoff.modules[0].source.pin,target.source));
  ok("owner complete audit bytes",handoff.modules[0].imported_audit.raw===audit&&same(handoff.modules[0].imported_audit.pin,target.audit));
  const ep=handoff.modules[0].endpoints[0];
  ok("owner full type/header/application",ep.complete_public_header.trimEnd()===statement.public_header&&ep.complete_public_type===statement.complete_type&&ep.literal_imported_example.trimEnd()===statement.full_block);
  ok("Root metadata full type join",metadata.endpoints[0].complete_type===statement.complete_type&&equal(metadata.endpoints[0].argument_names,statement.argument_names));
  for(const [name,o]of Object.entries(handoff.source_records)){ok("complete handoff embedded "+name,same(identity(o.raw),o.pin));}
  ok("complete handoff historical authority body",handoff.foundation.historical_authority.raw===files["authority/foundation-copy-authority.json"]);
  ok("historical input is not a current copy",authority.current_carrier===null&&authority.current_copy_receipt===null&&handoff.foundation.current_copy_receipt===null);
  ok("no whole25 restoration",scope.source_control.no_whole25_or31_context_restoration===true&&scope.dependency_closure.other24_parent_objects_installed===0);
  const engine=files["helpers/standalone_gate.py"],exporter=files["helpers/export_stage_bytes.py"];
  ok("literal engine c7b3",input.files["helpers/standalone_gate.py"].record.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  ok("literal exporter690777",input.files["helpers/export_stage_bytes.py"].record.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91");
  ok("no stage or process override",!/^    def (stage|process|compiler_observation|context_snapshot)\(/m.test(control));
  ok("one serial compile replay audit loop",control.includes('for kind in ("compile", "replay", "audit"):')&&control.includes('observations[kind] = self.stage(number, kind, row, "NEW_SOURCE")'));
  ok("official same-object replay",engine.includes('command = [str(self.checker), "-v", module]')&&engine.includes('require(after == before, "Official replay changed its object or imports")'));
  ok("audit leaves all source/object bytes unchanged",engine.includes('require(after == before, "Imported audit changed objects or source bytes")'));
  ok("unchanged source compiler axiom-subset parser",engine.includes('expected_prints = row["source_axiom_endpoints"]')&&engine.includes('require(set(values) == set(expected), "Incomplete or unexpected printed axioms")'));
  ok("unchanged audit full-statement query parser",engine.includes('expected_prints = [s["endpoint"] for s in row["full_statements"]]'));
  ok("two mandatory original compiler observations",control.includes('self.observed_compiler("before-native")')&&control.includes('self.observed_compiler("after-native")'));
  ok("context final check1/2 to2/5",control.includes('len(self.accepted) == 1 and len(self.objects) == 2 and len(final) == 5')&&control.includes('len(self.stage_records) == 3'));
  ok("full accepted parent epochs preserved",control.includes('all(final[p] == old for p, old in self.parent_snapshot.items())'));
  ok("direct input exact Foundation pair and copy receipt",control.includes('exact_paths(self.inputs) == expected_inputs')&&control.includes('copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2'));
  ok("whole current carrier stays protected",control.includes('g.require_identity(self.carrier_record, b["current_carrier_record"], "whole current carrier")')&&engine.includes('if self.carrier_path is not None:')&&engine.includes('require(file_record(self.carrier_path, old["bytes"]) == old, "Whole carrier changed")'));
  ok("cumulative1200 clamp",control.includes('caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)')&&control.includes('caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)'));
  ok("no provider/network functions",!/(?:\bimport\s+(?:urllib|requests)\b|\b(?:urllib|requests)\.|https?:\/\/|subprocess\.run\(|os\.system\()/.test(control));
  ok("future binding rejects before construction",control.indexOf('check_binding(binding, spec)\n        g.WORK_NAME')>0);
  ok("binding exact selected scope",same(binding.scope_record,input.selected.scope));
  ok("binding exact selected controller",same(binding.controller_record,input.selected.controller));
  const constant=control.match(/^SPEC = (.+)$/m);ok("bound scope constant",!!constant&&same(JSON.parse(constant[1]),input.selected.scope));
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"])ok("NULL current binding "+key,binding[key]===null);
  for(const key of ["future_current_execution","future_carrier_authority","future_foundation_copy"])ok("NULL scope "+key,scope[key]===null);
  ok("current run environment bound",control.includes('os.environ.get("GITHUB_SHA") == binding["source_commit"]')&&control.includes('os.environ.get("GITHUB_RUN_ID") == str(binding["run_id"])'));
  ok("no accepted dependency reruns",binding.accepted_dependency_native_runs===0&&binding.current_native_prior_attempts===0);
  const expectedStages=["01-compile","02-replay","03-audit"],extras=["uniform-center-full12-foundation-validation.json","uniform-center-full12-acceptance.json","attempt-result.json"];
  ok("exact three stage prefixes",equal(scope.output_contract.native_stage_prefixes,expectedStages));
  ok("exact three native extras",equal(scope.output_contract.extra_native_members,extras));
  const members=[];for(const phase of ["before-native","after-native"]){const p="compiler-"+phase;for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+p+"/"+leaf);members.push(p+".json");}for(const p of expectedStages){for(const leaf of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+p+"/"+leaf);members.push("stage-inputs/"+p+".json","stage-results/"+p+".json");}members.push(...extras);
  ok("31 complete native originals",members.length===31&&new Set(members).size===31&&scope.output_contract.success_raw_members===31);
  ok("bounded exporter exact31",scope.exporter_limits.raw_export_max_files===31&&scope.exporter_limits.raw_export_chunk_bytes===32768&&control.includes('len(self.raw_exporter.completed) == 31'));
  ok("failure preserves originals and no full acceptance",control.includes('"FAILED_NO_FULL_UNIFORM_CENTER_FULL12_ACCEPTANCE"')&&control.includes('"partial_object_presence_is_not_acceptance": True')&&control.includes('"completed_prefix_requires_separate_root_and_peer_admission": failure is not None'));
  ok("acceptance requires complete exported originals",control.includes('require(not self.export_errors and not self.raw_exporter.missing_members'));
  for(const [name,value]of Object.entries(input.operations))ok("zero operation "+name,value===0);
  return {schema:"p196-uniform-center-full12-native-source-checks-v1",status:"PASS_SOURCE_ONLY_COMPLETE_UNIFORM_FULL12_NATIVE_COMPONENT",check_count:checks.length,failures:0,checks,selected:input.selected,counts:scope.counts,expected_success_native_members:members,source_axiom_query_status:"NOT_QUERIED",source_observed_axioms:null,source_dependency_observation_policy:"Exact complete imported full12 audit after same-object kernel replay; no dependency conclusion from empty compile output.",native_acceptance:false,operations:input.operations};
}
