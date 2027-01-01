export function checkRankCarrierCopy(input, hashText) {
  const checks=[];
  const canonical=v=>v===null?"null":Array.isArray(v)?"["+v.map(canonical).join(",")+"]":typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}":JSON.stringify(v);
  const eq=(a,b)=>canonical(a)===canonical(b);
  const ck=(name,pass)=>checks.push({name,pass:!!pass});
  const pin=(a,b)=>a&&b&&["git_blob","bytes","sha256"].every(k=>!(k in b)||a[k]===b[k]);
  const D=JSON.parse(input.descriptor), I=JSON.parse(input.inverse);
  const receipts=input.receipts.map(JSON.parse), compiles=input.compiles.map(JSON.parse), adoptions=input.adoptions.map(JSON.parse);
  const functions=s=>{
    const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)[^\n]*/gm)],out={};
    a.forEach((m,i)=>out[m[1]]=s.slice(m.index,a[i+1]?.index??s.length).replace(/\n+$/,"")+"\n");
    return out;
  };
  const F=functions(input.helper),B=functions(input.parent);
  ck("descriptor exact immutable identity",pin(hashText(input.descriptor),input.pins.descriptor));
  ck("helper exact immutable identity",pin(hashText(input.helper),input.pins.helper));
  ck("inverse exact immutable identity",pin(hashText(input.inverse),input.pins.inverse));
  ck("whole before source is donor",I.before_source===input.parent);
  ck("whole after source is helper",I.after_source===input.helper);
  ck("inverse donor identity",pin(hashText(input.parent),I.parent));
  ck("inverse current identity",pin(hashText(input.helper),I.current));
  let forward=I.before_source;
  I.operations.forEach((o,i)=>{ck("forward region "+i,forward.slice(o.offset,o.offset+o.before.length)===o.before);forward=forward.slice(0,o.offset)+o.after+forward.slice(o.offset+o.before.length);});
  ck("complete nine-region forward identity",forward===I.after_source&&I.operations.length===9);
  let reverse=I.after_source;
  [...I.operations].reverse().forEach((o,i)=>{ck("reverse region "+i,reverse.slice(o.offset,o.offset+o.after.length)===o.after);reverse=reverse.slice(0,o.offset)+o.before+reverse.slice(o.offset+o.after.length);});
  ck("complete reverse identity",reverse===I.before_source);
  ck("exact seventeen preserved function/class names",eq(I.literal_parent_functions_and_class,["ident","checked","write_json","blob","module_path","audit_output","observe_http_failure","pinned_json","file_identity","check_file","install_provider","assert_provider_integrity","unique_zip_member","identity_fields_match","validate_old_audit","original_compile_payload","NoRedirect"]));
  I.literal_parent_functions_and_class.forEach(n=>ck("literal inherited body "+n,F[n]===B[n]));
  ck("donor redirect sole accounting insertion",F.download_exact_donor.replace('    record_request("artifact_redirect_requests")\n',"")===B.download_exact_donor);
  ck("exact descriptor pin literal",input.helper.includes('DESCRIPTOR_PIN = '+JSON.stringify(input.pins.descriptor)));
  ck("exact artifact allowlist",eq(D.allowed_artifacts,[18347819412,18348108675,18355108777]));
  ck("current exact same runtime",eq(D.official_runtime,input.runtime));
  ck("exact descriptor schema and disabled status",D.schema==="P196_GUARD22_COPY_ONLY_CARRIER_IMPORT_DESCRIPTOR_V1"&&D.status==="DISABLED_COPY_ONLY_COMPONENT_NO_EXECUTION");
  ck("exact counts",eq(D.counts,{providers:3,objects:3,object_bytes:469792,source_bytes:16649,outer_archive_bytes:182972,original_named_audits:10,new_full_public_type_credit:0}));
  ck("all24 saved text identities available",D.text_pins.length===24&&D.text_pins.every(p=>typeof input.text[p.git_blob]==="string"));
  D.text_pins.forEach(p=>ck("saved exact text "+p.git_blob,pin(hashText(input.text[p.git_blob]??""),p)));
  ck("source bytes total",D.providers.reduce((a,p)=>a+p.source.bytes,0)===16649);
  ck("object bytes total",D.providers.reduce((a,p)=>a+p.object.bytes,0)===469792);
  ck("outer ZIP bytes total",D.providers.reduce((a,p)=>a+p.compile_artifact.outer_archive.bytes,0)===182972);
  ck("planned first acquisitions and closed prior endpoints",D.planned_transport.new_external_archive_acquisitions===3&&D.planned_transport.existing_guard_1_through_21_endpoint_rereads===0);
  ck("no selected Git fallback",D.providers.every(p=>p.saved_git_alternative_selected===false&&p.carrier_kind==="ORIGINAL_COMPILE_ARTIFACT_FIRST_ACQUISITION"));
  D.providers.forEach((p,i)=>{
    const r=receipts[i],c=compiles[i],a=adoptions[i],name=p.module;
    let row=a;for(const k of p.adoption_locator)row=row[k];
    ck(name+" original receipt identity",pin(hashText(input.receipts[i]),p.original_receipt));
    ck(name+" compile-only receipt identity",pin(hashText(input.compiles[i]),p.original_compile_receipt));
    ck(name+" original adoption identity",pin(hashText(input.adoptions[i]),p.original_adoption));
    ck(name+" exact canonical adoption row",pin(hashText(canonical(row)+"\n"),p.adoption_row_digest));
    ck(name+" adoption source/object/receipt",pin(row.source,p.source)&&pin(row.object,p.object)&&pin(row.receipt,p.original_receipt));
    ck(name+" original named audit reports",eq(row.audits,i===2?p.exact_ordered_audit_names:p.recorded_audit_reports));
    if(i===2)ck(name+" original third complete audit records",eq(row.inline_axiom_audit,r.inline_axiom_audit)&&eq(row.imported_axiom_audit,r.imported_axiom_audit));
    ck(name+" complete original status",r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status);
    ck(name+" original schema and module",r.schema===p.original_receipt_schema&&r.module===name);
    ck(name+" original compiler entry and provider replay",r.invocations===1&&r.accepted_provider_compiles===0&&r.accepted_provider_replays===0);
    ck(name+" original preserved object and provider integrity",r.compile_preserved_before_checker===true&&r.provider_source_objects_unchanged===true);
    ["source","source_after","object","input_manifest"].forEach(k=>ck(name+" original "+k,pin(r[k],k==="input_manifest"?p.original_manifest:k==="object"?p.object:p.source)));
    ck(name+" embedded source identity",pin(hashText(r.exact_source_utf8),p.source));
    ck(name+" retained historical imports and generation",eq(r.imports,p.imports)&&r.source_commit===p.original_head);
    ck(name+" named-only scope retained",r.verification_scope===p.verification_scope&&r.proof_claim===p.proof_claim&&p.new_full_public_type_credit===0&&eq(p.imported_type_check_names,[])&&eq(r.expected_existing_api_type_checks,[])&&eq(r.imported_api_type_checks.names,[])&&r.imported_api_type_checks.passed===true);
    ck(name+" exact ordered audit count",r.expected_public_theorem_audits===p.exact_ordered_audit_names.length&&r.expected_imported_axiom_reports===p.exact_ordered_audit_names.length);
    ck(name+" imported audit literal script",pin(hashText(r.imported_audit_source_utf8),p.imported_audit_source)&&r.imported_audit_source_utf8===input.text[p.imported_audit_source.git_blob]);
    ck(name+" imported script receipt identity",pin(r.imported_api_type_checks.source,p.imported_audit_source));
    const e=r.original_entry,b=e.binding;
    ck(name+" exact original entry runtime coordinates",String(b.run_id)===String(p.original_run_id)&&b.run_attempt===1&&b.head===p.original_head&&b.module===name&&eq(b.ordered_audits,p.exact_ordered_audit_names));
    ck(name+" preexisting Root entry no write",e.readback_complete===true&&e.repository_write_by_runner===false&&e.created_by_this_controller===false&&r.source_entry_claim_created===true&&r.source_entry_claim_created_by_runner===false);
    ck(name+" original binding source and pin",pin(e.binding_identity,p.original_binding)&&pin(b.source,p.source));
    ck(name+" original direct dependency records",eq(e.resolved_project_providers_before_entry.map(x=>({module:x.module,source:x.source,object:x.object})),p.original_direct_providers));
    ck(name+" exact direct dependency modules",eq(p.original_direct_providers.map(x=>x.module).sort(),p.imports.filter(x=>x.startsWith("P196.")).sort()));
    ck(name+" original exact runtime both sides",eq(r.runtime_integrity_before,p.original_runtime)&&eq(r.runtime_integrity_after,p.original_runtime)&&p.original_runtime.status==="EXACT"&&p.original_runtime.standard_object_count===1471&&eq(p.original_runtime.standard_catalog,D.standard_object_catalog)&&p.original_runtime.lean_sha256===D.official_runtime.executable.sha256);
    ck(name+" all original object versions",r.object_versions.length>0&&r.object_versions[0].stage==="compile"&&r.object_versions.every(x=>pin(x.identity,p.object)));
    ck(name+" all three original stages",eq(Object.keys(r.stages).sort(),["compile","official_checker","imported_axiom_audit"].sort()));
    for(const [stage,s]of Object.entries(r.stages)){
      ck(name+" original stage clean "+stage,s.exit_code===0&&!s.wall_timeout&&s.status==="COLLECTED"&&s.process_created===true);
      for(const stream of ["stdout","stderr"]){const q=s[stream+"_identity"];ck(name+" exact stream "+stage+"/"+stream,pin(hashText(s[stream]),q)&&input.text[q.git_blob]===s[stream]);}
    }
    ck(name+" original checker module report",r.stages.official_checker.stdout.includes("replaying "+name));
    for(const [field,record]of [["inline_axiom_audit",p.recorded_audit_reports],["imported_axiom_audit",p.recorded_imported_audit_reports]]){
      const audit=r[field];ck(name+" original audit exact "+field,audit.passed===true&&eq(audit.reports,record)&&eq(audit.expected,p.exact_ordered_audit_names));
      ck(name+" original audit names and axioms "+field,eq(record.map(x=>x.name),p.exact_ordered_audit_names)&&record.every(x=>(x.axioms??x.axioms_in_reported_order).every(v=>D.allowed_axioms.includes(v))));
    }
    const carrier=r.compile_carrier,d=p.compile_artifact;
    ck(name+" exact archive allowlist row",d.artifact_id===D.allowed_artifacts[i]&&d.donor_id==="rank-"+(i+1));
    for(const k of ["artifact_id","artifact_name","head","outer_archive"])ck(name+" original carrier "+k,eq(carrier[k],d[k]));
    ck(name+" original inner archive and run",String(carrier.run)===String(d.run)&&carrier.immutable_overwrite===false&&eq(carrier.package,d.inner_archive)&&carrier.package_member===d.inner_archive_member_suffix);
    ck(name+" exactly five safe member names",p.members.length===5&&new Set(p.members.map(x=>x.path)).size===5&&p.members.every(x=>!x.path.startsWith("/")&&!x.path.split("/").includes("..")&&!x.path.includes("\\")));
    const m=Object.fromEntries(p.members.map(x=>[x.path,x.identity]));
    ck(name+" member source pin",pin(m[p.source_member],p.source));
    ck(name+" member object pin",pin(m[p.object_member],p.object));
    ck(name+" member compile receipt pin",pin(m[p.compile_receipt_member],p.original_compile_receipt));
    ck(name+" member stdout pin",pin(m[p.compile_stdout_member],r.stages.compile.stdout_identity));
    ck(name+" member stderr pin",pin(m[p.compile_stderr_member],r.stages.compile.stderr_identity));
    ck(name+" compile-only captured schema/entry",c.schema===r.schema&&c.module===name&&c.status==="COMPILE_COLLECTED_AWAITING_CHECKS"&&c.invocations===1&&c.source_commit===p.original_head&&eq(c.imports,p.imports));
    ck(name+" full compile stage literal",eq(c.stages.compile,r.stages.compile)&&eq(Object.keys(c.stages),["compile"]));
    ck(name+" compile object/source/runtime literal",pin(c.object,p.object)&&pin(c.source,p.source)&&pin(c.source_after,p.source)&&eq(c.runtime_integrity_before,r.runtime_integrity_before)&&pin(hashText(c.exact_source_utf8),p.source));
    ck(name+" bounded inflated TAR",p.max_uncompressed_tar_bytes===2097152&&p.members.reduce((sum,x)=>sum+Math.ceil(x.identity.bytes/512)*512+512,0)+1024<2097152);
  });
  const text=input.helper;
  const assertions={
    "no automatic module entry":!/^if __name__/m.test(text),
    "no source/checker subprocess or evaluator":!/\b(?:subprocess|Popen|check_call|check_output|os\.system|eval\(|exec\()/.test(text),
    "sole component entry guard":F.restore_rank_carriers.includes("if _STARTED:")&&F.restore_rank_carriers.includes("_STARTED = True"),
    "metadata exact current allowlist":F.api.includes("artifact not in ARTIFACT_IDS or artifact != _ACTIVE_ARTIFACT or artifact in _METADATA_IDS")&&F.api.includes('_API_JSON("/repos/" + REPO + path, maximum=1024 * 1024)'),
    "unauthenticated redirected byte download":F.download_public.includes("_DOWNLOAD(url, destination, expected, auth=False)")&&F.download_exact_donor.includes('location.startswith("https://")'),
    "full metadata checks preserved":F.download_exact_donor.replace('    record_request("artifact_redirect_requests")\n',"")===B.download_exact_donor,
    "exact one inner ZIP entry":F.verified_compile_archive.includes('len(entries) != 1 or entries[0].filename != donor["inner_archive_member_suffix"]'),
    "bounded gzip expansion":F.verified_compile_archive.includes('packed.read(provider["max_uncompressed_tar_bytes"] + 1)')&&F.verified_compile_archive.includes('len(unpacked) > provider["max_uncompressed_tar_bytes"]'),
    "exact five safe TAR entries":F.verified_compile_archive.includes('len(entries) != 5 or len({m.name for m in entries}) != 5')&&F.verified_compile_archive.includes('not member.isfile()')&&F.verified_compile_archive.includes('"\\\\" in member.name'),
    "full fifteen member byte checks":F.verified_compile_archive.includes('checked(data, expected[member.name], "Exact original compile member " + member.name)'),
    "no extractall or arbitrary extraction":!text.includes("extractall(")&&!text.includes(".extract("),
    "dependency readiness and physical object check":F.validate_rank_receipt.includes("if module not in ready:")&&F.validate_rank_receipt.includes('check_file(module_path(module, ".olean"), dependency["object"]'),
    "original qualification before acquisition":F.restore_rank_carriers.indexOf("validate_rank_receipt(provider, ready)")<F.restore_rank_carriers.indexOf("download_exact_donor(donor)"),
    "member validation before provider install":F.restore_rank_carriers.indexOf("verified_compile_archive(provider, receipt, outer)")<F.restore_rank_carriers.indexOf("installed = install_provider("),
    "exclusive retained source and object files":F.restore_rank_carriers.includes('with retained.open("xb")')&&F.restore_rank_carriers.includes('with retained_source.open("xb")'),
    "provider before readiness integrity":F.restore_rank_carriers.indexOf("assert_provider_integrity()")<F.restore_rank_carriers.indexOf("ready[module] ="),
    "new objects require cloud bytes":F.restore_rank_carriers.includes('"new_object_cloud_bytes_must_be_emitted": True'),
    "current scope remains named audits":F.restore_rank_carriers.includes('"verification_scope": "PUBLIC_THEOREM_AUDITS"')&&F.restore_rank_carriers.includes('"new_full_public_type_credit": 0'),
    "three successes explicitly checked":F.restore_rank_carriers.includes('"new_external_archive_acquisitions": 3')&&F.restore_rank_carriers.includes("if _COUNTS != expected"),
    "failure class only and rethrow":F.restore_rank_carriers.includes("failure = type(exc).__name__\n        raise"),
    "completion report in finally":F.restore_rank_carriers.includes('finally:\n        _ACTIVE_ARTIFACT = None\n        write_json("COPY_ONLY_CARRIER_IMPORT_RESULT.json"'),
    "all original actions and current execution counts zero":F.restore_rank_carriers.includes('"existing_guard_1_through_21_endpoint_rereads": 0')&&F.restore_rank_carriers.includes('"provider_compiler_invocations": 0')&&F.restore_rank_carriers.includes('"imported_type_audit_invocations": 0')&&F.restore_rank_carriers.includes('"official_checker_invocations": 0'),
  };
  for(const [name,pass]of Object.entries(assertions))ck(name,pass);
  return {schema:"P196_GUARD22_COPY_ONLY_COMPONENT_DISTINCT_PEER_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
