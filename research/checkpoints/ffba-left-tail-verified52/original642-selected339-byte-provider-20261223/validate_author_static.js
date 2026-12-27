function validateCopy339(F,oldF,delta,H) {
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), id=t=>H.id(t);
 const code=F["copy_original642_selected339.py"],s=JSON.parse(F["copy642_spec.json"]),C=JSON.parse(F["core673.json"]),prior=JSON.parse(F["prior_selected337_pairs.json"]),rows=JSON.parse(F["selected339_pairs.json"]),A=JSON.parse(F["original642_acceptance_projection.json"]),I=JSON.parse(F["root_authority/original642_root_intake.json"]),P=JSON.parse(F["original642_target_plan.json"]),cat=JSON.parse(F["original642_provider_catalog.json"]),con=JSON.parse(F["consumer_contract.json"]);
 const emit=new Set();
 ck("Current full673 catalog and exact published pin",C.accepted_count===673&&C.pairs.length===673&&id(F["core673.json"]).sha256==="cdf771a524b75316baa826b7a23ecb2c70cda3a826c41c3ae9766aac79393d80");
 ck("All671 previous catalog tuples literal",eq(C.pairs.slice(0,671),JSON.parse(F["history/core671.json"]).pairs));
 ck("Exact two admitted ordinals and failed third",eq(A.accepted_ordinals,[672,673])&&I.failed_position===3&&I.unattempted===19&&I.full_batch_success===false&&A.whole_batch_passed===false);
 ck("Root96 complete authority adopted",I.checks.length===96&&I.checks.every(x=>x.pass)&&I.original_console_acquisitions===1&&I.original_console_status==="PERMANENTLY_CLOSED"&&I.root_payload_acquisitions===0);
 ck("Exact old337 metadata retained",prior.length===337&&eq(prior,[...cat.providers.original641].sort((a,b)=>a.ordinal-b.ordinal))&&prior.reduce((n,r)=>n+r.source.bytes+r.object.bytes,0)===261115540);
 ck("Exact old22 target scope and141 audits",P.accepted_catalog_unchanged===671&&P.targets.length===22&&P.targets.reduce((n,t)=>n+t.expected_audits.length,0)===141);
 ck("Original original642 builder result only two complete",A.successful_targets.length===2&&A.failed_target.position===3&&A.unattempted_targets.length===19);
 ck("Exact two newly accepted tuples",eq(A.new_pairs,C.pairs.slice(671)));
 ck("Expected future output cardinality",rows.length===339&&s.selected_pairs===339&&s.selected_source_object_members===678&&s.opened_member_body_limit===679);
 ck("Expected exact proof/runtime/total bytes",s.selected_pair_bytes===265746537&&s.auxiliary_runtime_archive.bytes===560416578&&s.selected_total_bytes===826163115);
 ck("Fresh enclosing and whole expanded bound",s.artifact.id===17963728668&&s.artifact.size_in_bytes===1117023216&&s.artifact.sha256==="de4b2ae3db1a25ef26e25df61f173647525710cf2c7f0aa1d88e40abc4a519a1"&&s.guards.max_archive_expanded_bytes===1117023216);
 ck("Member and proof-byte bounds unchanged",s.guards.max_archive_members===10000&&s.guards.max_accepted_source_or_object_member_bytes===67108864&&s.guards.runtime_archive_exact_size_exception===560416578);
 ck("Exact transport disk lower bound",s.guards.transport_disk_free_minimum_bytes===1117023216+826163115+64*1024*1024);
 ck("Actual source and prior roots",P.paths.new_target_work_child==="p196_native642_late_repeated_remaining"&&P.paths.provider_work_children.original641==="p196_native642_original641_copy337");
 ck("Archive observations unset",s.member_identity.full_zip_prefix_observed===false&&s.member_identity.crc32_observed===false&&s.member_identity.archive_modes_observed===false);
 for(const [p,pin] of Object.entries(s.input_pins))ck("Pinned full input "+p,typeof F[p]==="string"&&eq(id(F[p]),pin));
 ck("Spec/selection full pin",eq(s.selected_manifest,{path:"selected339_pairs.json",...id(F["selected339_pairs.json"])}));
 let total=0;const groups={};
 for(let i=0;i<rows.length;i++){
  const r=rows[i],a=C.pairs[r.ordinal-1],old=i<337?prior[i]:null,orig=i<337?null:A.successful_targets[i-337],root=i<337?"p196_native642_original641_copy337/lean":"p196_native642_late_repeated_remaining/lean";
  ck("Module/ordinal "+r.ordinal,a?.module===r.module&&(i===0||rows[i-1].ordinal<r.ordinal));
  for(const k of ["module","imports","source_sha256","object_sha256"])ck("Accepted tuple "+r.ordinal+" "+k,eq(r[k],a[k]));
  ck("Accepted import closure "+r.ordinal,r.imports.every(d=>!d.startsWith("P196.")||emit.has(d)));
  emit.add(r.module);
  ck("Current output root "+r.ordinal,r.original_location===root);
  ck("Current provenance "+r.ordinal,r.provenance===(i<337?"ORIGINAL642_SELECTED337_INPUT":"ORIGINAL642_ACCEPTED_SUCCESS_PREFIX"));
  groups[r.provenance]=(groups[r.provenance]||0)+1;
  if(old)ck("Prior exact tuple "+r.ordinal,["ordinal","module","imports","source_sha256","object_sha256"].every(k=>eq(r[k],old[k])));
  else ck("New admitted byte record "+r.ordinal,orig.module===r.module&&orig.object_sha256===r.object_sha256&&orig.source_sha256===r.source_sha256&&orig.position===i-336);
  for(const [k,e]of [["source",".lean"],["object",".olean"]]){
   const x=r[k],rel=r.module.replaceAll(".","/")+e,size=old?old[k].bytes:(k==="source"?P.targets[i-337].source_bytes:orig.object_bytes);
   ck("Relative destination "+r.ordinal+" "+k,x.relative===rel);
   ck("Exact retained suffix "+r.ordinal+" "+k,x.archive_suffix===root+"/"+rel&&x.original_absolute_path==="/home/runner/work/_temp/"+root+"/"+rel);
   ck("Exact accepted body size "+r.ordinal+" "+k,x.bytes===size&&size>0&&size<=67108864);
   ck("Exact accepted body digest "+r.ordinal+" "+k,x.sha256===r[k+"_sha256"]);
   ck("Unobserved archive facts "+r.ordinal+" "+k,x.full_archive_member===null&&x.crc32===null&&x.archive_mode===null);
   ck("Copied mode semantics "+r.ordinal+" "+k,x.mode==="0444"&&x.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
   total+=x.bytes;
  }
 }
 ck("Exact selected339 group counts",eq(groups,{ORIGINAL642_SELECTED337_INPUT:337,ORIGINAL642_ACCEPTED_SUCCESS_PREFIX:2}));
 ck("Exact selected proof bytes and complete closure",total===265746537&&eq([...emit],JSON.parse(F["root_authority/accepted339_closure.json"]).pairs.map(x=>x.module)));
 ck("No failed object selected",!emit.has(A.failed_target.module));
 const r=s.auxiliary_runtime_archive;
 ck("Exact saved runtime suffix",r.archive_suffix==="p196_native642_original641_copy337/runtime/P196_Completion36_Runtime_51818078399.zip"&&r.relative==="runtime/P196_Completion36_Runtime_51818078399.zip"&&r.bytes===560416578&&r.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38");
 ck("Runtime output path really retained by original consumer",JSON.parse(F["root_authority/original642_runtime_projection.json"]).runtime_archive_path==="/home/runner/work/_temp/"+r.archive_suffix);
 ck("Opaque runtime mode/observations",r.full_archive_member===null&&r.crc32===null&&r.archive_mode===null&&r.mode==="0444");

 const before=oldF["copy_original641_selected337.py"];
 let reverse=code;for(const e of [...delta.edits].reverse()){ck("Exact inverse replacement "+e.before_offset,reverse.slice(e.after_offset,e.after_offset+e.after.length)===e.after);reverse=reverse.slice(0,e.after_offset)+e.before+reverse.slice(e.after_offset+e.after.length);}
 ck("Whole prior provider source recovered",reverse===before&&eq(id(before),delta.before)&&eq(id(code),delta.after));
 const funs=t=>{const ms=[...t.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],t.slice(m.index,i+1<ms.length?ms[i+1].index:t.indexOf('if __name__ == "__main__":',m.index)).trimEnd()]));};
 const a=funs(before),b=funs(code);
 ck("All12 functions retained",Object.keys(a).length===12&&Object.keys(b).length===12);
 for(const n of ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"])ck("Full helper literal "+n,a[n]===b[n]);
 ck("Historical downloader byte literal",F["historical_inventory_downloader.py"]===oldF["historical_inventory_downloader.py"]&&id(F["historical_inventory_downloader.py"]).sha256==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
 for(const token of [
 'SPEC_SHA = "'+id(F["copy642_spec.json"]).sha256+'"',
 'CORE_SHA = "'+id(F["core673.json"]).sha256+'"',
 'ARTIFACT_ID = 17963728668','ARTIFACT_BYTES = 1117023216','PAIR_BYTES = 265746537','MAX_TOTAL = 826163115',
 'MAIN_ROOT = "p196_native642_late_repeated_remaining/lean"',
 'PRIOR_ROOT = "p196_native642_original641_copy337/lean"',
 'acceptance["accepted_ordinals"] == list(range(672, 674))',
 'root_intake["status"] == "PASS_TWO_ORIGINALS_FAILED_THIRD_RETAINED"',
 'plan["provider_catalog"]["selected_bytes"] == 261115540',
 'len(selected) == spec["selected_pairs"] == 339',
 'spec["opened_member_body_limit"] == 679',
 'command[-3] == "-o"',
 'receipt["opened_archive_member_bodies"] <= 679',
 'require(len(resolved) == 679',
 'with archive.open(info, "r") as source, destination.open("xb") as out:',
 'require(expanded <= MAX_ARCHIVE_EXPANDED',
 'require(len(matches) == 1',
 'require(current_prefix == prefix',
 'require(file_sha(download) == ARTIFACT_SHA',
 'download = work / "P196_Original642_52079273754.zip"',
 '(work / "selected339_members.partial.json")',
 '(work / "copy642_receipt.json")',
 'return copy642(packet, work)'
 ])ck("Complete provider execution-path literal "+token,code.includes(token));
 ck("One downloader call site",code.split("module.download_artifact(").length===2);
 ck("No provider tool execution or archive extraction introduced",!/(?:subprocess|os\.system|\.extractall\(|\.extract\(|urllib\.request)/.test(code));
 ck("Input validation precedes token/downloader use",code.indexOf("spec, selected, helper = verify_inputs(packet)")<code.indexOf('token = os.environ.get("P196_GITHUB_TOKEN"')&&code.indexOf('token = os.environ.get("P196_GITHUB_TOKEN"')<code.indexOf("module.download_artifact("));
 ck("All selected suffixes resolved before member opening",code.indexOf('require(len(resolved) == 679')<code.indexOf("pair = {"));
 ck("Whole expanded-directory validation before resolution",code.indexOf('require(expanded <= MAX_ARCHIVE_EXPANDED')<code.indexOf("resolved = {}"));
 ck("Output freshness/disjointness/partial retention literal",code.includes('require(not work.exists() and work.parent.is_dir()')&&code.includes("packet not in work.parents and work not in packet.parents")&&code.includes("except BaseException as error:")&&code.includes('"FAILED_COPY_PARTIAL_EVIDENCE_RETAINED"'));
 ck("Current consumer identity binding",eq(con.script_identity,id(code))&&eq(con.specification_identity,id(F["copy642_spec.json"])));
 const E=con.receipt_expected;
 ck("Current consumer numerical scope",E.provider_authority_count===673&&E.copied_pairs===339&&E.copied_source_files===339&&E.copied_object_files===339&&E.opened_archive_member_bodies===679&&E.selected_pair_bytes===265746537&&E.selected_bytes===826163115);
 ck("Current consumer original identity",E.artifact_id===17963728668&&E.artifact_run_id===52079273754&&E.artifact_head===s.original.head&&E.expected_zip_sha256===s.artifact.sha256&&E.expected_zip_bytes===1117023216);
 ck("Current consumer schema/receipt/manifest",con.receipt_file==="copy642_receipt.json"&&con.members_file==="selected339_members.json"&&con.members_sha256_field==="selected339_manifest_sha256"&&E.schema==="p196-original642-selected339-byte-copy-receipt/v1"&&E.status==="PASS_BYTE_COPY_ORIGINAL642_SELECTED339_AND_RUNTIME_ONLY");
 ck("Literal nine zero counters",eq(con.zero_counters,JSON.parse(oldF["consumer_contract.json"]).zero_counters)&&con.zero_counters.length===9&&con.zero_counters.every(k=>code.includes('"'+k+'": 0')));
 ck("Fresh observational fields are not fabricated",E.archive_prefix_previously_observed===false&&E.original642_gate_or_intake_reexecuted===false&&E.ready_for_new_proof_gate===false&&E.new_acceptance_claim===false);
 ck("Exact upload-only exclusion leaf",con.downloaded_enclosing_zip_relative==="P196_Original642_52079273754.zip");
 return {schema:"p196-copy339-author-static-validation/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),subject_executed:false,original_endpoint_calls:0,payload_calls:0,native_calls:0,functions:Object.entries(b).map(([name,text])=>({name,identity:id(text),literal:name in a&&text===a[name]}))};
}
