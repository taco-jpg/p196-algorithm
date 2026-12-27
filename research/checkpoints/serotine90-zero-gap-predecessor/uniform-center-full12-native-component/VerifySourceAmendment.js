function verifyUniformCenterArgumentShapeAmendment(input,U) {
  const checks=[];function ok(name,value){checks.push({name,pass:!!value});if(!value)throw Error(name);}
  const rec=b=>U.rawIdentity(U.utf8Encode(b,33554432)),pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
  const same=(a,b)=>JSON.stringify(pin(a))===JSON.stringify(pin(b));
  ok("complete narrow input",input.schema==="p196-uniform-center-full12-final-source-amendment-input-v1");
  const inv=input.correction_inverse;
  ok("two changed runtime pairs",inv.pairs.length===2&&inv.counts.pairs===2);
  ok("four precise source/pin spans",inv.counts.stages===4&&inv.counts.positions===4);
  const selected={};
  for(const pair of inv.pairs){let raw=pair.before.body;ok(pair.path+" complete original",same(rec(raw),pair.before.record));ok(pair.path+" complete selected",same(rec(pair.after.body),pair.after.record));
    for(const [i,s]of pair.stages.entries()){ok(pair.path+" stage before "+i,same(rec(raw),s.before));ok(pair.path+" one span "+i,s.positions.length===1);const p=s.positions[0];ok(pair.path+" removed "+i,raw.slice(p.offset_utf16,p.offset_utf16+p.removed.length)===p.removed);raw=raw.slice(0,p.offset_utf16)+p.inserted+raw.slice(p.offset_utf16+p.removed.length);ok(pair.path+" stage after "+i,same(rec(raw),s.after));}
    ok(pair.path+" whole forward",raw===pair.after.body);
    for(const [i,s]of [...pair.stages].reverse().entries()){const p=s.positions[0];ok(pair.path+" inverse inserted "+i,raw.slice(p.offset_utf16,p.offset_utf16+p.inserted.length)===p.inserted);raw=raw.slice(0,p.offset_utf16)+p.removed+raw.slice(p.offset_utf16+p.inserted.length);}
    ok(pair.path+" whole inverse",raw===pair.before.body);selected[pair.path]=pair.after;
  }
  const change=inv.pairs.find(p=>p.path==="uniform_center_full12.py"),span=change.stages[0].positions[0],code=change.after.body;
  ok("only one runtime guard edit",change.stages.length===1);
  ok("exact previous scalar successor guard",span.removed==='and import_packet["full_endpoints"] == 1 and import_packet["arguments"] == 12,');
  ok("exact successor array guard",span.inserted==='and import_packet["full_endpoints"] == 1 and import_packet["arguments"] == [12],');
  ok("old original scalar guard unchanged",code.includes('and packet["full_endpoints"] == 1 and packet["arguments"] == 12'));
  ok("full successor body authenticated",same(rec(inv.genuine_import_successor.body),inv.genuine_import_successor.record));
  ok("full original body authenticated",same(rec(inv.genuine_original_packet.body),inv.genuine_original_packet.record));
  const imported=JSON.parse(inv.genuine_import_successor.body),original=JSON.parse(inv.genuine_original_packet.body);
  ok("genuine successor760f",pin(inv.genuine_import_successor.record).git_blob==="760f98d7602888cb609d67c9005002f80dce507e");
  ok("genuine original1e94",pin(inv.genuine_original_packet.record).git_blob==="1e94fc2f6e197504d6a617019b5cfb17d7df0851");
  ok("genuine successor arguments array12",Array.isArray(imported.arguments)&&imported.arguments.length===1&&imported.arguments[0]===12&&imported.full_endpoints===1);
  ok("genuine original arguments scalar12",original.arguments===12&&original.full_endpoints===1);
  const full=input.complete_inverse;ok("full inverse20 pairs",full.pairs.length===20&&full.counts.pairs===20);
  ok("full inverse46 stages63 spans",full.counts.stages===46&&full.counts.positions===63);
  const pool=full.pool;for(const [i,p]of pool.entries())ok("complete final pool bytes "+i,same(rec(p.body),p.record));
  const file={};for(const p of full.pairs){const b=pool[p.after.body_ref];ok("complete final file "+p.path,same(b.record,p.after.record));file[p.path]=b.body;}
  for(const p of inv.pairs){const fullPair=full.pairs.find(x=>x.path===p.path);ok("same final whole "+p.path,file[p.path]===p.after.body);ok("baseline-to-final suffix "+p.path,JSON.stringify(fullPair.stages.slice(-p.stages.length))===JSON.stringify(p.stages));}
  ok("unchanged full scope75aadd",same(rec(file["scope.json"]),inv.unchanged_scope)&&pin(inv.unchanged_scope).git_blob==="75aadd47e1d36f5d790c9f450d8b5be10318a68a");
  const scope=JSON.parse(file["scope.json"]),binding=JSON.parse(file["run-binding.inactive.json"]);
  ok("exact selected controller pin",same(binding.controller_record,selected["uniform_center_full12.py"].record)&&same(binding.controller_record,input.selected.controller));
  ok("exact selected scope pin",same(binding.scope_record,input.selected.scope));
  ok("exact selected inactive pin",same(rec(file["run-binding.inactive.json"]),input.selected.inactive));
  ok("source4a2326 unchanged",same(rec(file[scope.targets[0].source.path]),inv.unchanged_source)&&pin(inv.unchanged_source).git_blob==="4a2326e2e4e784e724c4b5688ea2e4adccf5381d");
  ok("audit1b7359 unchanged",same(rec(file[scope.targets[0].audit.path]),inv.unchanged_audit)&&pin(inv.unchanged_audit).git_blob==="1b7359bcc99fff345b52769e8be652fa9a78ce39");
  ok("one full12 and three stages preserved",scope.counts.fresh_modules===1&&scope.counts.new_full_endpoints===1&&scope.counts.explicit_arguments===12&&scope.counts.native_stages===3);
  ok("strict1/2 to1/4 to2/5 preserved",scope.counts.retained_parent_objects===1&&scope.counts.retained_parent_context_files===2&&scope.counts.initial_context_files===4&&scope.counts.final_context_objects===2&&scope.counts.final_context_files===5);
  ok("31 originals unchanged",scope.output_contract.success_raw_members===31&&scope.exporter_limits.raw_export_max_files===31);
  ok("source NOT_QUERIED unchanged",scope.targets[0].source_axiom_query_status==="NOT_QUERIED"&&code.includes('"source_observed_axioms": None'));
  ok("both compiler observations and same-object replay unchanged",code.includes('self.observed_compiler("before-native")')&&code.includes('self.observed_compiler("after-native")')&&code.includes('for kind in ("compile", "replay", "audit"):'));
  for(const key of ["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","current_host_source_review","input_root","runtime_root","whole_current_carrier_custody","current_carrier_record","foundation_copy_receipt_record"])ok("current field NULL "+key,binding[key]===null);
  ok("baseline744 body is original",same(rec(input.baseline_source_result.body),input.baseline_source744.result));
  const result=JSON.parse(input.baseline_source_result.body);ok("baseline744 passed without current credit",result.check_count===744&&result.failures===0&&result.native_acceptance===false);
  ok("baseline744 selected old draft only",pin(result.selected.controller).git_blob===pin(change.before.record).git_blob);
  for(const [key,value]of Object.entries(input.operations))ok("zero operation "+key,value===0);
  return {schema:"p196-uniform-center-full12-argument-shape-source-checks-v1",status:"PASS_SOURCE_ONLY_IMPORT_SUCCESSOR_ARRAY_GUARD_CORRECTED",check_count:checks.length,failures:0,checks,selected:input.selected,baseline_source744:input.baseline_source744,full_inverse_counts:full.counts,source_and_audit:input.source_and_audit,qualification:"The exact760f import successor uses arguments:[12], while original1e94 remains arguments:12. Only this guard and dependent controller pins changed. Original744 is reused without execution; no current native proof has run.",operations:input.operations};
}
