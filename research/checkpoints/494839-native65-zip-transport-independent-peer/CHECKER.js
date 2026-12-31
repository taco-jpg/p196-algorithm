function checkZip(I,registry,manifest,selection,ledger,base,textPin){
 const checks=[];const ck=(name,ok)=>checks.push({name,ok:!!ok});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const helper=I.helper.full_source,iv=I.inverse.document,it=I.interface.document,rows=I.rows.document,mm=I.member_manifest.document;
 ck("helper.whole.pin",eq(textPin(helper),I.helper.pin));ck("helper.whole.inverse_text",helper===iv.addition.full_source);
 ck("parent.whole.pin",eq(textPin(base),I.base_controller));ck("old_restore.exact",base.includes(iv.old_restore.full_source));
 ck("old_restore.pin",eq(textPin(iv.old_restore.full_source),iv.old_restore.pin));ck("new_restore.pin",eq(textPin(iv.new_restore.full_source),iv.new_restore.pin));
 let forward=iv.old_restore.full_source;
 for(const [j,o] of iv.restore_operations.entries()){ck("forward."+j+".before",forward.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);forward=forward.slice(0,o.offset_utf16)+o.after+forward.slice(o.offset_utf16+o.before.length);}
 ck("forward.whole",forward===iv.new_restore.full_source);let reverse=forward;
 for(const [j,o] of [...iv.restore_operations].reverse().entries()){ck("reverse."+j+".after",reverse.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);reverse=reverse.slice(0,o.offset_utf16)+o.before+reverse.slice(o.offset_utf16+o.after.length);}
 ck("reverse.whole",reverse===iv.old_restore.full_source);ck("new_restore.embedded",helper.includes(forward));ck("two_changes_only",iv.restore_operations.length===2);
 const names=[...helper.matchAll(/^def (\w+)\(/gm)].map(x=>x[1]);ck("three_new_functions",eq(names,["original64_zip_state65","original64_zip_object65","restore65"]));
 for(const n of names)ck(n+".nonshadowing",!new RegExp("^def "+n+"\\(","m").test(base));
 for(const [n,v] of Object.entries(it.required_globals)){const line=helper.split("\n").find(x=>x.startsWith(n+"="));ck(n+".literal_binding",!!line&&eq(JSON.parse(line.slice(n.length+1)),v));ck(n+".nonshadowing",!new RegExp("^"+n+"\\s*=","m").test(base));}
 ck("canonical.registry1084",registry.length===1084);ck("canonical.ledger773",ledger.consumed_source_ids.length===773);
 ck("manifest.provider_registry_exact",eq(manifest.providers,registry));ck("manifest.providers1084",manifest.provider_count===1084);
 ck("manifest.subjects62",manifest.subjects.length===62);ck("selection.subjects62",selection.subjects.length===62);
 ck("selection.subject_pin_order",eq(manifest.subjects.map(x=>x.source.git_blob),selection.subjects.map(x=>x.source.git_blob)));
 ck("limits",eq(manifest.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("rows.count11",rows.length===11);ck("rows.unique_modules",new Set(rows.map(x=>x.module)).size===11);ck("rows.unique_members",new Set(rows.map(x=>x.provider.member)).size===11);
 ck("member_manifest.archive",eq(mm.archive,it.required_globals.NATIVE65_ORIGINAL64_ARCHIVE_PIN));
 ck("member_manifest.original_run",mm.original_run===52899638109&&mm.original_job===163771010839&&mm.original_head==="de643e2ee28598ec1c566d301696a7cda7c55a25");
 ck("members.count",mm.members.length===1463);const records=new Map(mm.members.map(x=>[x.name,x]));ck("members.unique",records.size===1463);
 ck("members.bounds",mm.members.length<=20000&&mm.members.reduce((s,x)=>s+x.bytes,0)<=536870912);
 ck("members.paths",mm.members.every(x=>x.name&&!x.name.startsWith("/")&&!x.name.includes("\\")&&!x.name.split("/").includes("..")&&!x.name.split("/").includes(".")));
 const rm=new Map(registry.map(x=>[x.module,x]));let bytes=0;
 for(const row of rows){const n=row.module,p=row.provider,mem=records.get(p.member),rec=I.receipts.find(x=>x.module===n).document;bytes+=row.object.bytes;
  ck(n+".canonical_whole_row",eq(row,rm.get(n)));ck(n+".transport",p.kind==="original_zip_archive_member"&&eq(p.archive,mm.archive)&&p.original_run===mm.original_run&&p.original_job===mm.original_job);
  ck(n+".member_object",!!mem&&!mem.is_directory&&mem.git_blob===row.object.git_blob&&mem.bytes===row.object.bytes&&mem.sha256===row.object.sha256);
  ck(n+".receipt_pin",eq(p.receipt,I.receipts.find(x=>x.module===n).pin));ck(n+".native_receipt_required",p.receipt_mode==="native"&&p.adoptable_object_required===true);
  ck(n+".receipt_pass",rec.status==="PASS"&&rec.adoptable_object===true);ck(n+".receipt_module_source",rec.module===n&&(rec.source_git_blob||rec.source?.git_blob)===row.source.git_blob);
  const ob=rec.candidate_object||rec.object;ck(n+".receipt_object",ob?.bytes===row.object.bytes&&ob?.sha256===row.object.sha256);
 }
 ck("objects.bytes",bytes===14296032);ck("all_canonical_zip_rows",eq(rows,registry.filter(x=>x.provider.kind==="original_zip_archive_member")));
 const q=I.receipts.find(x=>x.module.endsWith("Terminal5TenThreeNineFutureAlgebra")).document,o=I.qualified_source69.original.document;
 ck("source69.original_rejection_retained",o.status==="REJECTED"&&o.audit_error==="Exact ordered audits required");
 ck("source69.same_object",eq(q.candidate_object,o.candidate_object));ck("source69.same_source_streams",eq(q.source,o.source)&&eq(q.stdout,o.stdout)&&eq(q.stderr,o.stderr));
 ck("source69.zero_new_invocation",q.additional_compiler_invocations===0&&q.original_invocations===1);ck("source69.qualification_link",eq(q.qualification_record,I.qualified_source69.qualification.pin)&&eq(q.original_receipt,I.qualified_source69.original.pin));
 const snippets=['path.open("xb")',"path.chmod(0o444)","names==set(records)",'row==state["rows"][row["module"]]', 'stream.read(row["object"]["bytes"]+1)','return check(data,row["object"],',"accepted_receipt_record(row, json.loads(receipt_raw))"];
 snippets.forEach((s,j)=>ck("helper.required_surface."+j,helper.includes(s)));
 ck("helper.no_execution_endpoints",!/(subprocess\.|https?:|urlopen|requests\.|invoke\(|install_runtime\(|eval\(|exec\()/m.test(helper));
 ck("execution.zero",Object.values(I.execution).every(x=>x===0));
 return {schema:"P196_NATIVE65_ZIP_INDEPENDENT_CHECKS_V1",scope:"Static source bytes, inverse operations and immutable metadata comparisons; the Python helper was not evaluated.",checks,summary:{checks:checks.length,failures:checks.filter(x=>!x.ok).length}};
}
