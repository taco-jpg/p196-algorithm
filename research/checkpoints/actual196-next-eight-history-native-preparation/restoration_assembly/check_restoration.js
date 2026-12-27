function checkNextEightRestoration(input,received,existing,H){
 const checks=[],check=(name,passed,detail=null)=>{checks.push({name,passed:!!passed,detail});};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),pair=x=>({bytes:x.bytes,sha256:x.sha256}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const a=input.received,b=input.existing,base=JSON.parse(a.base_union_text),wanted=JSON.parse(a.prospective_union_text);
 check("fixed base104 is retained literally",eq(received.union.providers.slice(0,104),base.providers)&&eq(received.union.order.slice(0,104),base.order));
 check("six actual descriptor providers in fixed order",eq(received.union.order.slice(104),wanted.order.slice(104,110)));
 check("received boundaries104/208 to110/220",received.plan.provider_count_before===104&&received.plan.provider_count_after===110&&received.plan.source_object_files_before===208&&received.plan.source_object_files_after===220);
 check("exact new group cases and counts",eq(received.plan.groups.map(g=>[g.case_id,g.module_order.length,g.selected_member_count,g.historical_context_provider_count]),[["run-52155028193",4,31,104],["run-52148455639",2,17,95]]));
 check("two descriptors plus48 member read addresses",received.addresses.length===50&&new Set(received.addresses.map(o=>o.commit+":"+o.path)).size===50);
 check("six opaque objects remain unread",a.members.filter(m=>m.opaque).length===6&&a.members.filter(m=>m.opaque).every(m=>m.text===null&&m.complete_text_read===false));
 check("42 ordinary members complete",a.members.filter(m=>!m.opaque).length===42&&a.members.filter(m=>!m.opaque).every(m=>m.complete_text_read&&eq(H(m.text),pin(m.origin))));
 for(const group of a.groups){
  const d=JSON.parse(group.descriptor.text),c=JSON.parse(group.case.text);
  check(group.case.path+" exact received CASE",eq(H(group.case.text),pin(d.case_origin))&&group.case.commit===d.case_origin.commit&&group.case.path===d.case_origin.path);
  check(d.case_id+" full original partition",eq(d.original_partition,c.original_partition)&&eq(d.accepted_records,c.providers.map(p=>p.accepted_record)));
  check(d.case_id+" original contexts retained",d.historical_context_provider_count===c.original_old_module_count&&eq(d.expected_old_objects,c.expected_old_objects));
  check(d.case_id+" original receiver operations",d.received_original_requests===1&&d.native_processes===0&&d.accepted_proof_processes===0&&d.ref_mutations===0);
  check(d.case_id+" all original types retained",eq(d.full_public_types,Object.fromEntries(c.providers.map(p=>[p.module,p.full_type]))));
  for(const p of c.providers){
   const row=received.union.providers.find(r=>r.module===p.module);
   check(p.module+" accepted source/object unchanged",eq(pair(row.source),d.providers[p.module].source)&&eq(pair(row.object),d.providers[p.module].object));
   check(p.module+" actual carrier binding",row.source.commit===d.carrier.commit&&row.object.commit===d.carrier.commit&&row.transport_status==="VERIFIED_RECEIVED_GIT_BINDING_NATIVE_RESTORATION_PENDING");
   check(p.module+" direct source imports unchanged",eq(row.imports,p.imports)&&row.accepted_key===null);
  }
 }
 let inverse=received.installer;for(const f of [...received.frames].reverse()){
  check("received inverse frame "+f.old.slice(0,48),inverse.split(f.new).length-1===f.count);
  inverse=inverse.split(f.new).join(f.old);
 }
 check("complete received installer inverse",inverse===a.baseline_restorer);
 check("received unchanged validator",received.plan.validator_pin.sha256===H(a.validator_text).sha256&&received.installer.includes("validate_original_members(case, members)"));
 check("received exact cap admits measured largest object",received.plan.measured_largest_object_bytes===4572216&&received.plan.limits.max_object_bytes===8388608&&4572216<8388608);
 check("received aggregate cap bound",received.plan.measured_selected_and_descriptor_bytes===12322856&&12322856<16777216);
 check("received complete plan and union globals",received.installer.includes("PLAN_PIN = "+JSON.stringify(H(received.planText)))&&received.installer.includes("COMPLETE_UNION_PIN = "+JSON.stringify(H(received.unionText))));
 const old95=JSON.parse(b.union95_text),extra174=old95.providers.find(r=>r.module.endsWith(".TenSeventeenFourIncomingProfile"));
 check("union111 retains110 literally",eq(existing.union111.providers.slice(0,110),received.union.providers)&&eq(existing.union111.order.slice(0,110),received.union.order));
 check("exact original174 tuple retained",eq(existing.union111.providers[110],extra174));
 check("git1 local94 certificate versus complete111 explicit",eq(existing.union111.git1_local_subset_certificate,{input_provider_count:94,input_source_object_files:188,local_result_provider_count:95,returned_extra_rows:1,complete_input_count:110,complete_output_count:111}));
 check("union114 literal111 prefix",eq(existing.union114.providers.slice(0,111),existing.union111.providers));
 check("114 complete order and uniqueness",existing.union114.provider_count===114&&existing.union114.source_object_files===228&&new Set(existing.union114.order).size===114&&eq(existing.union114.order,wanted.order));
 for(const row of existing.union114.providers){
  const old=wanted.providers.find(p=>p.module===row.module);
  check(row.module+" accepted114 pair/import tuple",old&&eq(pair(row.source),pair(old.source))&&eq(pair(row.object),pair(old.object))&&eq(row.imports,old.imports)&&row.accepted_key===old.accepted_key);
 }
 check("all three existing providers import existing Foundation only",existing.union114.providers.slice(111).every(r=>eq(r.imports,["P196.Foundations.LychrelDigitSums"])));
 check("no existing3 source/object process",!/\b(?:subprocess|requests|urllib|socket|Popen|os\.system)\b/.test(existing.installer));
 check("no archive extraction to context",!existing.installer.includes(".extractall(")&&!existing.installer.includes(".extract("));
 check("write_new exclusively refuses overwrite",existing.installer.includes('require(not path.exists() and not path.is_symlink(), "Refuse overwrite")')&&existing.installer.includes('with path.open("xb")'));
 check("all existing3 plan bytes bound",existing.installer.includes("PLAN_PIN = "+JSON.stringify(H(existing.planText)))&&existing.installer.includes("BASE_UNION_PIN = "+JSON.stringify(H(existing.union111Text)))&&existing.installer.includes("COMPLETE_UNION_PIN = "+JSON.stringify(H(existing.union114Text))));
 check("common existing4 helpers literal",b.old_existing4_source.includes(existing.copied_blocks.common_helpers));
 const originalStandalone=existing.copied_blocks.standalone_validation.split("\n").map(s=>"    "+s).join("\n");
 check("standalone validation copied without semantics change",b.old_existing4_source.includes(originalStandalone));
 check("TenNineOne ten exact Git addresses",Object.keys(existing.plan.standalone.members).length===10&&existing.addresses.length===11);
 check("TenNineOne source/object/record identity",existing.plan.standalone.accepted_record.source_sha256===existing.plan.standalone.members.source.sha256&&existing.plan.standalone.accepted_record.object.sha256===existing.plan.standalone.members.object.sha256);
 check("TenNineOne null canonical key/trace preserved",existing.plan.standalone.accepted_record.canonical_replay_key===null&&existing.plan.standalone.accepted_record.trace===null);
 check("TenNineOne all three original stages retained",eq(existing.plan.standalone.saved_stage_records.map(x=>x.kind),["compile","replay","audit"])&&existing.plan.standalone.saved_stage_records.every(x=>x.status==="PASS"&&x.returncode===0));
 const p=existing.plan.prefix,ph=existing.plan.physical;
 check("Prefix original archive pin unchanged",eq(pin(p.archive),pin(b.map.modules[1].archive))&&p.archive_file==="original92-actual-evidence.tar.gz");
 check("Prefix all66 original pins retained",eq(p.inventory,JSON.parse(b.prefix_inventory.text))&&Object.keys(p.inventory).length===66);
 check("Prefix original source/object/trace tuple retained",["source","object","trace"].every(role=>eq(p[role],b.map.modules[1][role])));
 check("Prefix canonical report read limitation retained",p.canonical_report.current_complete_body_read===false&&p.canonical_report_complete_body_read_claimed===false);
 check("Prefix exact canonical key recomputation uses original object and trace",existing.installer.includes('sha(TOOLCHAIN.encode("ascii") + selected["object"] + selected["trace"]) == p["accepted_key"]'));
 check("Prefix trace only in evidence",existing.installer.includes('trace_path = evidence / "original-import-traces"')&&existing.installer.includes('not list(context.rglob("*.trace"))'));
 check("Prefix compressed/decompressed caps admit pins",p.archive.bytes===5577941&&5577941<existing.plan.limits.max_prefix_archive_bytes&&17287818<existing.plan.limits.max_prefix_expanded_bytes);
 check("Prefix preserves66 required members without inventing exact total archive count",existing.installer.includes('set(inventory) <= set(names)')&&!existing.installer.includes("len(entries) == 66"));
 check("Physical exact original47/portable43 inventory",Object.keys(ph.full_inventory).length===47&&Object.keys(ph.portable_inventory).length===43&&Object.keys(ph.portable_inventory).every(n=>eq(ph.portable_inventory[n],ph.full_inventory[n])));
 check("Physical exact four exclusions",eq(ph.excluded_original_members,b.map.modules[2].foundation_portable_exclusion)&&ph.excluded_original_members.every(n=>!(n in ph.portable_inventory)));
 check("Physical all six selected pins retained",Object.keys(ph.selected_members).length===6&&eq(ph.selected_members,b.map.modules[2].members));
 check("Physical raw receipt schema is source-derived",H(b.physical_producer.text).sha256===ph.producer_source_pin.sha256&&b.physical_producer.text.includes("'command': command")&&b.physical_producer.text.includes("'stdout_sha256': sha(stdout)")&&b.physical_producer.text.includes("'stderr_sha256': sha(stderr)"));
 check("Physical strict original compile/replay/audit shapes",existing.installer.includes('len(command) == 8')&&existing.installer.includes('len(command) == 3')&&existing.installer.includes('len(command) == 6')&&existing.installer.includes('"--root=" + cwd'));
 check("Physical no invented receipt status/module fields",!existing.installer.slice(existing.installer.indexOf("def physical_members"),existing.installer.indexOf("def restore(")).includes('stage["status"]')&&!existing.installer.slice(existing.installer.indexOf("def physical_members"),existing.installer.indexOf("def restore(")).includes('stage["module"]'));
 check("Physical no old proof replay",existing.installer.includes('"original_artifact_requests": 0')&&existing.installer.includes('"accepted_proof_processes": 0')&&existing.installer.includes('"native_processes": 0'));
 check("Physical all nine original endpoint axioms retained",Object.keys(ph.summary.targets.find(r=>r.module===ph.module).axioms).length===9&&ph.producer_target.endpoints.length===9);
 check("Physical no Foundation overwrite",ph.excluded_original_members.some(n=>n.endsWith("LychrelDigitSums.olean"))&&existing.installer.includes('expected["imports"] == [FOUNDATION]'));
 check("existing3 exact selected aggregate",existing.plan.measured_selected_bytes===2504364&&2504364<8388608);
 check("accepted sources remain import-only",received.plan.native_processes===0&&existing.plan.native_processes===0&&existing.plan.accepted_proof_replays===0);
 const failed=checks.filter(c=>!c.passed);
 return{schema:"p196-next8-restoration-author-checks-v1",status:failed.length?"FAIL":"PASS",checks:checks.length,failures:failed.length,results:checks,
  operations:{python:0,lean:0,native:0,old_proof_replays:0,original_requests:0,original_parser_calls:0,object_or_archive_body_reads:0,ref_mutations:0},
  qualification:"Pure JavaScript source/metadata checks and exact text inverses only. No runtime restoration, Python execution, or native acceptance is claimed."};
}
