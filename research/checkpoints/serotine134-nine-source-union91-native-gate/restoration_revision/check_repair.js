function checkRepair(I,C,H) {
  const checks=[];
  const check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,...(detail===null?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
  const count=(s,needle)=>s.split(needle).length-1;
  const parse=s=>JSON.parse(s);
  const old=I.baseline.restorer,cur=C["restore_union91.py"];
  const oldc=I.baseline.controller,curc=C["prepare_nine_union91_gate.py"];
  check("input_schema",I.schema==="p196-nine-carrier-self-manifest-repair-inputs-v1");
  check("actual_retirement_parent",I.retirement.sha==="f0f60bec443d125d7b6013701382020a04b1082a"&&I.retirement.tree.sha==="3b341f31d100d24a51314e3c3eed60557813b70f"&&eq(I.retirement.parents.map(p=>p.sha),["e239efceac8a548ff1d9b27b200e8f07473c4b34"]));
  check("old_restorer_frozen",pinEq(H(old),I.baseline.restorer_pin));
  check("current_restorer_frozen",pinEq(H(cur),I.current.restorer_pin));
  check("old_controller_frozen",pinEq(H(oldc),I.baseline.controller_pin));
  check("current_controller_frozen",pinEq(H(curc),I.current.controller_pin));
  let forward=old;
  I.delta.restorer_frames.forEach((f,i)=>{
    check("restorer_frame_"+i+"_unique",count(forward,f.before)===1);
    forward=forward.replace(f.before,f.after);
  });
  check("seven_restorer_frames",I.delta.restorer_frames.length===7);
  check("complete_restorer_forward",forward===cur);
  let inverse=cur;
  [...I.delta.restorer_frames].reverse().forEach((f,i)=>{
    check("restorer_inverse_"+i+"_unique",count(inverse,f.after)===1);
    inverse=inverse.replace(f.after,f.before);
  });
  check("complete_restorer_inverse",inverse===old);
  const frame=I.delta.controller_frame;
  check("controller_frame_unique",count(oldc,frame.before)===1&&count(curc,frame.after)===1);
  check("controller_only_pin_row_forward",oldc.replace(frame.before,frame.after)===curc);
  check("controller_only_pin_row_inverse",curc.replace(frame.after,frame.before)===oldc);
  function blocks(s) {
    const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];
    return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.length)]));
  }
  const ob=blocks(old),nb=blocks(cur),oc=blocks(oldc),nc=blocks(curc);
  check("restorer_all_declaration_names",eq(Object.keys(ob),Object.keys(nb))&&Object.keys(ob).length===21);
  for(const n of Object.keys(ob))check("restorer_block_"+n,n==="restore_carrier"?ob[n]!==nb[n]:ob[n]===nb[n]);
  check("controller_all_callable_names",eq(Object.keys(oc),Object.keys(nc))&&Object.keys(oc).length===27);
  for(const n of Object.keys(oc))check("controller_block_"+n,oc[n]===nc[n]);
  const retainedGuards=[
    'require(entries <= 4096, "Too many carrier entries")',
    'name = str(relative(member.name))',
    'require(any(path.startswith(name + "/") for path in inventory), "Unbound archive directory")',
    'require(member.isfile() and not member.issparse(), "Nonregular or sparse carrier member")',
    'require(member.size == expected["bytes"] and member.size <= manifest["max_member_bytes"], "Carrier member size differs")',
    'require(source is not None, "Missing carrier member stream")',
    'require(count <= expected["bytes"], "Carrier member overflow")',
    'require(count == expected["bytes"] and digest.hexdigest() == expected["sha256"], "Carrier member bytes differ")',
    'require(selected_bytes <= 67108864, "Selected carrier material exceeds bounded budget")',
    'require(len(data) <= 1048576, "Original receipt exceeds JSON/log cap")',
    'while bounded.read(1024 * 1024):',
    'require(len(wanted) == 170 and len(metadata_names) == 14, "Unexpected selected carrier role count")',
    'require(set(installed) == {row["module"] for row in selected} and all(set(x) == {"source", "object"} for x in installed.values()), "Incomplete carrier provider restoration")',
    'require(pins(raw) == item["pin"] and parse(raw) == item["record"], "Actual accepted receipt differs from frozen original")',
    'require({"bytes": len(raw), "sha256": sha(raw)} == pin, "Actual original stage bytes differ")'
  ];
  retainedGuards.forEach((g,i)=>check("retained_guard_"+i,count(old,g)===1&&count(cur,g)===1));
  check("unexpected_and_duplicate_guard_retained",cur.includes('require(name in archive_inventory and name not in observed, "Unexpected or duplicate carrier member")'));
  check("exact_checksum_bytes_required",cur.includes('require(data == inventory_raw, "Carrier checksum manifest bytes differ")')&&cur.includes('require(metadata[checksum_name] == inventory_raw, "Missing or changed checksum manifest")'));
  check("checksum_role_nonoverlap",cur.includes('require(checksum_name not in wanted and checksum_name not in metadata_names, "Checksum member overlaps selected roles")'));
  check("complete_whitelist_and_total",cur.includes('observed == set(archive_inventory)')&&cur.includes('total == manifest["expected_regular_file_bytes"] + len(inventory_raw)'));
  const inv=parse(C["CARRIER85_INVENTORY.json"]),man=parse(C["CARRIER85_MANIFEST.json"]);
  const checksum=I.checksum.pin;
  check("checksum_exact_pin",pinEq(H(C["CARRIER85_INVENTORY.json"]),checksum)&&checksum.bytes===111032&&checksum.git_blob==="3f02e3eb0118670b5197d325f79217d3fb2d56c2"&&checksum.sha256==="bdabafc2d9397caabc41396799105d1a16ce4e6756faf722f0093e2bd14ae04a");
  check("saved_original_checksum_equal",I.checksum.body===C["CARRIER85_INVENTORY.json"]);
  check("payload_inventory_count",Object.keys(inv).length===605&&man.expected_regular_members===605);
  check("payload_inventory_sum",Object.values(inv).reduce((a,x)=>a+x.bytes,0)===105944620&&man.expected_regular_file_bytes===105944620);
  check("checksum_not_payload_key",!Object.prototype.hasOwnProperty.call(inv,"SHA256SUMS.json"));
  check("producer_complete_pin",pinEq(H(I.producer.body),I.producer.pin));
  check("producer_excludes_self",I.producer.body.includes('for p in paths if p.name!="SHA256SUMS.json"'));
  check("producer_writes_self_before_reenumeration",I.producer.body.includes('save(OUT/"SHA256SUMS.json",inventory)\n    paths=sorted(p for p in OUT.rglob("*") if p.is_file() and not p.is_symlink())'));
  check("producer_archives_exact_regular_files",I.producer.body.includes('for path in paths: handle.add(path,arcname=str(path.relative_to(OUT)),recursive=False)'));
  const union=parse(C["PROVIDER_UNION.json"]),native=parse(C["CARRIER85_NATIVE_ACCEPTANCES.json"]);
  const selected=union.providers.filter(x=>x.restoration==="carrier85"),wanted=new Set();
  selected.forEach(r=>["source","object"].forEach(k=>wanted.add(r[k].member)));
  const nativeNames=new Set(native.records.map(x=>x.member));
  native.records.forEach(r=>Object.keys(r.record.actual_stage_receipts).forEach(n=>nativeNames.add(r.stage_prefix+n)));
  check("carrier_selected_provider_count",selected.length===85&&wanted.size===170);
  check("selected_original_metadata_count",native.records.length===2&&nativeNames.size===14);
  check("checksum_not_selected_authority",!wanted.has("SHA256SUMS.json")&&!nativeNames.has("SHA256SUMS.json"));
  const selectedBytes=[...wanted,...nativeNames].reduce((a,n)=>a+inv[n].bytes,0)+checksum.bytes;
  check("selected_budget_preserved",selectedBytes===44973250&&selectedBytes<67108864);
  check("whole_regular_counts",605+1===I.member_model.physical_archive.regular_members&&105944620+checksum.bytes===I.member_model.physical_archive.regular_file_bytes);
  check("all_archive_caps_unchanged",man.max_decompressed_bytes===134217728&&man.max_member_bytes===13922984&&man.max_part_bytes===4194304&&man.parts.length===8&&man.bytes===30703875&&man.sha256==="b6ed8f7f9ac6766186b436d9ae6362ed3282622fde9e394d4dafcb79327deea5");
  const scope=parse(C["scope.json"]),oldScope=parse(I.baseline.retired_scope),freeze=["status","source_commit","activation_base","root_control_review","independent_control_review"];
  const strip=o=>Object.fromEntries(Object.entries(o).filter(([k])=>!freeze.includes(k)));
  check("scope_only_frozen_fields_reset",eq(strip(scope),strip(oldScope)));
  check("scope_inactive_and_unbound",scope.status==="PREPARED_INACTIVE"&&freeze.slice(1).every(k=>scope[k]===null));
  check("unchanged_targets_and_counts",scope.targets.length===9&&scope.new_module_count===9&&scope.new_endpoint_count===9&&scope.old_module_count===91&&scope.new_native_stages===27&&scope.legacy_module_count===6&&scope.legacy_graft_count===111);
  check("no_accepted_replay",scope.old_builds===0&&scope.old_replays===0&&scope.new_tool_builds===0&&scope.new_trace_files===0&&scope.new_ledger_entries===0&&scope.canonical_verifier_invoked===false);
  const contract=parse(C["CONTROL_REVIEW_CONTRACT.json"]),oldContract=parse(I.baseline.contract);
  check("current_contract_unbound",contract.reviewed_commit===null&&contract.source_identity_binding_pending===true&&contract.current_approval===false);
  check("current_contract_schema",contract.required_report_schema==="p196-r134-nine-source-union91-control-review-v1"&&contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
  check("seventeen_contract_roles",Object.keys(contract.roles).length===17&&eq(Object.keys(contract.roles),Object.keys(oldContract.roles)));
  for(const [role,pin]of Object.entries(contract.roles)){
    const rel=pin.path.slice(I.prefix.length+1);
    check("current_role_"+role,pin.path.startsWith(I.prefix+"/")&&pinEq(H(C[rel]),pin));
    if(!["controller","union_restorer"].includes(role))check("unchanged_role_"+role,pinEq(pin,oldContract.roles[role]));
  }
  check("current_distinct_controls_required",eq(contract.controls_required,["root","independent"])&&contract.distinct_reviewer_strings_required===true&&eq(contract.freeze_fields,freeze));
  check("no_current_old_approval",contract.restoration_revision.fresh_root_control_required===true&&contract.restoration_revision.fresh_independent_control_required===true);
  check("workflow_exactly_unchanged",pinEq(H(C[I.workflow]),I.baseline.file_pins[I.workflow]));
  check("full_type_inventory_unchanged",pinEq(H(C["FULL_TYPE_INVENTORY.json"]),I.baseline.file_pins["FULL_TYPE_INVENTORY.json"]));
  for(const t of scope.targets){
    const short=t.module.split(".").pop();
    for(const role of ["source","audit"]){
      const p=t[role+"_path"].slice(I.prefix.length+1),pinned={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};
      check(short+"_"+role+"_exact",pinEq(H(C[p]),pinned)&&pinEq(pinned,I.baseline.file_pins[p]));
    }
    const p=t.original_source_review.local_file;
    check(short+"_source_review_exact",pinEq(H(C[p]),t.original_source_review)&&pinEq(H(C[p]),I.baseline.file_pins[p]));
  }
  const newInputs=parse(curc.match(/INPUT_PINS=(\{[\s\S]*?\n\})/)[1]);
  check("controller_embedded_restorer_binding",newInputs["restore_union91.py"].bytes===H(cur).bytes&&newInputs["restore_union91.py"].sha256===H(cur).sha256);
  const r=I.failure.result,o=I.failure.outcome;
  check("saved_failure_exact_result_pin",pinEq(H(I.failure.result_text),I.failure.result_pin));
  check("saved_failure_exact_outcome_pin",pinEq(H(I.failure.outcome_text),I.failure.outcome_pin));
  check("measured_failure_no_lean",r.status==="TRANSCRIPT_VALID_NO_ACCEPTED_MODULE"&&r.checks_passed===121&&r.checks_failed===0&&r.native_stage_count===0&&r.accepted_module_count===0&&r.partition.unattempted.length===9);
  check("measured_restore_location",o.location==="restore_union91.py:216 restore_carrier"&&o.exception==="RuntimeError: Unexpected or duplicate carrier member"&&o.preflight.startsWith("PASS"));
  check("root_original_custody_preserved",o.terminal_allowance.state==="CLOSED_SPENT1"&&o.parser_allowance.state==="CLOSED_SPENT1"&&o.artifacts_payload_status==="ALL_UNREAD_0");
  check("failure_has_no_offending_name_claim",o.source_based_diagnosis.qualification.includes("did not print the offending member name"));
  check("author_operations_zero",Object.values(I.operations).every(x=>x===0));
  const restoreContract=parse(C["RESTORATION_CONTRACT.json"]);
  check("documentary_physical_payload_separation",restoreContract.carrier85.regular_members===606&&restoreContract.carrier85.regular_bytes===106055652&&restoreContract.carrier85.payload_inventory_members===605&&restoreContract.carrier85.payload_inventory_bytes===105944620&&restoreContract.carrier85.checksum_manifest.member==="SHA256SUMS.json");
  check("documentary_bounds_not_relaxed",restoreContract.carrier85.max_decompressed_bytes===134217728&&restoreContract.carrier85.max_member_bytes===13922984&&restoreContract.carrier85.max_selected_bytes===67108864);
  check("documentary_current_checks_not_native",parse(C["READINESS.json"]).python_syntax_checked===false&&parse(C["READINESS.json"]).native_executed===false&&parse(C["READINESS.json"]).activation_authorized===false);
  const modelChecks=runMemberModel(I,C);
  for(const c of modelChecks)checks.push(c);
  return {schema:"p196-nine-self-manifest-repair-author-checks-v1",status:checks.every(x=>x.pass)?"STATIC_SOURCE_DELTA_AND_METADATA_MODELS_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,operations:I.operations,qualification:"Pure JavaScript source-byte comparisons and metadata descriptor models only. No Python syntax compilation/execution, archive payload extraction, object-byte intake, original acquisition, Lean, or kernel replay.",native_acceptance:false};
}
function runMemberModel(I,C) {
  const inv=JSON.parse(C["CARRIER85_INVENTORY.json"]),self="SHA256SUMS.json",pin=I.checksum.pin;
  const base=Object.entries(inv).map(([name,p])=>({name,type:"file",sparse:false,bytes:p.bytes,sha256:p.sha256}));
  const selfRow={name:self,type:"file",sparse:false,bytes:pin.bytes,sha256:pin.sha256,text:C["CARRIER85_INVENTORY.json"]};
  const exact=[...base,selfRow],checks=[];
  function validate(rows,{old=false,stream_bytes=106500000,selected_bytes=44973250}={}){
    if(rows.length>4096)throw Error("entry_cap");
    if(stream_bytes>134217728)throw Error("stream_cap");
    if(selected_bytes>67108864)throw Error("selection_cap");
    const expected={...inv};if(!old)expected[self]={bytes:pin.bytes,sha256:pin.sha256};
    const seen=new Set();let total=0;
    for(const m of rows){
      if(typeof m.name!=="string"||!m.name||m.name.includes("\\")||m.name.includes("\0")||m.name.startsWith("/")||m.name.split("/").some(s=>s===".."||s==="."||s===""))throw Error("path");
      if(m.type!=="file"||m.sparse)throw Error("type");
      if(!Object.prototype.hasOwnProperty.call(expected,m.name)||seen.has(m.name))throw Error("unexpected_or_duplicate");
      const p=expected[m.name];if(m.bytes!==p.bytes||m.bytes>13922984)throw Error("size");
      if(m.sha256!==p.sha256)throw Error("hash");
      if(m.name===self&&m.text!==C["CARRIER85_INVENTORY.json"])throw Error("self_bytes");
      seen.add(m.name);total+=m.bytes;
    }
    if(seen.size!==Object.keys(expected).length||total!==105944620+(old?0:pin.bytes))throw Error("incomplete");
    return {members:seen.size,bytes:total};
  }
  function test(name,rows,expectedError=null,opts={}){
    let outcome=null,error=null;
    try{outcome=validate(rows,opts);}catch(e){error=e.message;}
    checks.push({name:"model_"+name,pass:expectedError===null?error===null:error===expectedError,detail:{expected_error:expectedError,actual_error:error,outcome}});
  }
  test("old_payload_manifest_alone",base,null,{old:true});
  test("old_rejects_producer_self_manifest",exact,"unexpected_or_duplicate",{old:true});
  test("new_accepts_exact_606",exact);
  test("new_missing_checksum",base,"incomplete");
  test("duplicate_checksum",[...exact,selfRow],"unexpected_or_duplicate");
  test("duplicate_payload",[...exact,base[0]],"unexpected_or_duplicate");
  test("unexpected_name",[...exact,{...selfRow,name:"unlisted.json"}],"unexpected_or_duplicate");
  test("absolute_path",[{...selfRow,name:"/SHA256SUMS.json"},...base],"path");
  test("parent_traversal",[{...selfRow,name:"../SHA256SUMS.json"},...base],"path");
  test("backslash_path",[{...selfRow,name:"x\\SHA256SUMS.json"},...base],"path");
  test("noncanonical_dot",[{...selfRow,name:"./SHA256SUMS.json"},...base],"path");
  test("checksum_symlink",[{...selfRow,type:"symlink"},...base],"type");
  test("checksum_hardlink",[{...selfRow,type:"hardlink"},...base],"type");
  test("checksum_sparse",[{...selfRow,sparse:true},...base],"type");
  test("checksum_size",[{...selfRow,bytes:pin.bytes+1},...base],"size");
  test("checksum_hash",[{...selfRow,sha256:"0".repeat(64)},...base],"hash");
  test("checksum_same_descriptor_changed_text",[{...selfRow,text:selfRow.text+" "},...base],"self_bytes");
  test("payload_size",[{...base[0],bytes:base[0].bytes+1},...base.slice(1),selfRow],"size");
  test("payload_hash",[{...base[0],sha256:"0".repeat(64)},...base.slice(1),selfRow],"hash");
  test("missing_payload",[...base.slice(1),selfRow],"incomplete");
  test("entry_cap",Array(4097).fill(selfRow),"entry_cap");
  test("decompression_cap",exact,"stream_cap",{stream_bytes:134217729});
  test("selection_cap",exact,"selection_cap",{selected_bytes:67108865});
  return checks;
}
