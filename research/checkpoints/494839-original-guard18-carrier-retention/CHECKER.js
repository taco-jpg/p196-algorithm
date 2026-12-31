function checkCarrierRetention(I,H){
 const tests=[],ok=(label,value)=>tests.push({label,pass:!!value});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=(text,p)=>eq(H.textPin(text),p);
 const C=I.controller_inverse,W=I.workflow_inverse,T=I.template_inverse;
 const ce=C.edits[0],we=W.edits[0];
 ok("one controller insertion",C.edits.length===1&&ce.kind==="INSERT"&&ce.before==="");
 ok("full old controller identity",pin(C.before.full_text,C.before.pin));
 ok("full current controller identity",pin(C.after.full_text,C.after.pin));
 ok("whole controller forward",C.before.full_text.slice(0,ce.start_utf16)+ce.after+C.before.full_text.slice(ce.start_utf16)===C.after.full_text);
 ok("whole controller reverse",C.after.full_text.slice(0,ce.start_utf16)+C.after.full_text.slice(ce.start_utf16+ce.after.length)===C.before.full_text);
 ok("full old wrapper identity",pin(C.wrapper_before.full_text,C.wrapper_before.pin));
 ok("full new wrapper identity",pin(C.wrapper_after.full_text,C.wrapper_after.pin));
 ok("only wrapper changes",C.before.full_text.replace(C.wrapper_before.full_text,C.wrapper_after.full_text)===C.after.full_text);
 ok("wrapper original prelude literal",C.wrapper_after.full_text===C.wrapper_before.full_text.replace("    return updated,rows\n",ce.after+"    return updated,rows\n"));
 ok("retention follows verified pool checks",C.wrapper_after.full_text.indexOf('carriers=OUT/"root361_object_carriers"')>C.wrapper_after.full_text.indexOf('"Original native object unchanged after external copy "+name)'));
 ok("ready return is literal",C.wrapper_after.full_text.endsWith("    return updated,rows\n"));
 const defs=text=>[...text.matchAll(/^(?:def|class)\s+([A-Za-z_]\w*)/gm)].map(m=>({name:m[1],index:m.index}));
 const oldDefs=defs(C.before.full_text),newDefs=defs(C.after.full_text);
 ok("top-level functions and classes unchanged",eq(oldDefs.map(x=>x.name),newDefs.map(x=>x.name)));
 for(let i=0;i<oldDefs.length;i++){
   if(oldDefs[i].name==="restore_root361_qualified_providers")continue;
   const oldEnd=i+1<oldDefs.length?oldDefs[i+1].index:C.before.full_text.length,newEnd=i+1<newDefs.length?newDefs[i+1].index:C.after.full_text.length;
   ok("unchanged full component "+oldDefs[i].name,C.before.full_text.slice(oldDefs[i].index,oldEnd)===C.after.full_text.slice(newDefs[i].index,newEnd));
 }
 ok("insertion has no network call",!/\b(?:get_blob|api_json|download|request|urlopen)\s*\(/.test(ce.after));
 ok("insertion has no process call",!/\b(?:exec|eval|compile|subprocess|Popen|run|invoke_original_guard|import_type_audit)\s*\(/.test(ce.after));
 ok("exclusive directory",ce.after.includes('carriers.mkdir(exist_ok=False)'));
 ok("literal OUT carrier root",ce.after.includes('carriers=OUT/"root361_object_carriers"'));
 ok("source bytes checked before write",ce.after.includes('raw=check((imports/(row["module"].replace(".","/")+".olean")).read_bytes(),\n                  row["object"],'));
 ok("one carrier per original row",ce.after.includes("for row in rows:")&&ce.after.includes('dest=carriers/(row["module"]+".olean")'));
 ok("exclusive binary file write",ce.after.includes('with dest.open("xb") as stream:'));
 ok("flush fsync",ce.after.includes("stream.write(raw);stream.flush();os.fsync(stream.fileno())"));
 ok("read-only file",ce.after.includes("dest.chmod(0o444)"));
 ok("same object checked after write",ce.after.includes('check(dest.read_bytes(),row["object"],'));
 ok("no readiness mutation",!/(?:ready|updated|rows)\s*(?:\[.*\])?\s*=/.test(ce.after));
 ok("all new names locally bound",ce.after.includes("carriers=")&&ce.after.includes("raw=")&&ce.after.includes("dest=")&&C.before.full_text.includes("import base64, gzip, hashlib, json, os"));
 ok("existing final emitter retained",C.after.full_text.includes('for folder in sorted(OUT.iterdir()):\n                if folder.is_dir(): emit_cloud_files(folder)'));
 ok("existing recursive emitter retained",C.after.full_text.includes('for path in sorted(folder.rglob("*")):')&&C.after.full_text.includes('name=str(path.relative_to(OUT))'));
 ok("cloud header identity unchanged",C.after.full_text.includes('"sha256":sha(raw),"git_blob":blobsha(raw),"zlib_bytes":len(compressed)'));
 ok("single workflow pin edit",W.edits.length===1&&we.kind==="REPLACE_PIN");
 ok("whole old workflow identity",pin(W.before.full_text,W.before.pin));
 ok("whole current workflow identity",pin(W.after.full_text,W.after.pin));
 ok("whole workflow forward",W.before.full_text.slice(0,we.start_utf16)+we.after+W.before.full_text.slice(we.start_utf16+we.before.length)===W.after.full_text);
 ok("whole workflow reverse",W.after.full_text.slice(0,we.start_utf16)+we.before+W.after.full_text.slice(we.start_utf16+we.after.length)===W.before.full_text);
 ok("workflow pins exact current controller",eq(JSON.parse(we.after),C.after.pin));
 ok("workflow retains OUT artifact path",W.after.full_text.includes("path: "+I.contract.emission_contract.existing_artifact_path));
 ok("workflow always uploads",W.after.full_text.includes("if: always()"));
 ok("authority unchanged",eq(I.contract.unchanged_authority,I.old_authority_pin)&&C.after.full_text.includes("AUTHORITY_PIN="+JSON.stringify(I.old_authority_pin)));
 ok("manifest selection unchanged",eq(I.template.manifest,I.old_template.manifest)&&eq(I.template.selection,I.old_template.selection));
 ok("disabled template exact serialization",pin(JSON.stringify(I.template,null,2)+"\n",T.after.pin));
 ok("old disabled template exact serialization",pin(T.before.full_text,T.before.pin));
 const obj=JSON.parse(T.before.full_text);for(const e of T.field_edits){ok("template exact old "+e.path[0],eq(obj[e.path[0]],e.before));obj[e.path[0]]=e.after;}
 ok("template full forward",JSON.stringify(obj,null,2)+"\n"===T.after.full_text);
 for(const e of [...T.field_edits].reverse()){ok("template exact new "+e.path[0],eq(obj[e.path[0]],e.after));obj[e.path[0]]=e.before;}
 ok("template full reverse",JSON.stringify(obj,null,2)+"\n"===T.before.full_text);
 ok("template remains disabled",I.template.status==="TEMPLATE_DISABLED_NO_ACTIVATION"&&I.template.stage_commit===I.old_template.stage_commit);
 ok("template binds current controller workflow authority",eq(I.template.controller,C.after.pin)&&eq(I.template.workflow,W.after.pin)&&eq(I.template.authority,I.old_authority_pin));
 const rows=I.contract.carriers;
 ok("exact21 carrier modules",eq(rows.map(x=>x.module),I.descriptor.copy_modules));
 ok("exact21 unique paths",rows.length===21&&new Set(rows.map(x=>x.carrier_path)).size===21);
 ok("Foundation not copied again",!rows.some(x=>x.module===I.descriptor.overlap.module));
 ok("exact8934672 total bytes",rows.reduce((s,x)=>s+x.original_object.bytes,0)===8934672);
 for(const row of rows){
   const old=I.original_api.rows.find(x=>x.module===row.module),scope=I.original_scope.row_provenance.find(x=>x.module===row.module);
   ok(row.module+": exact original source",eq(row.original_source,old.source));
   ok(row.module+": exact original object",eq(row.original_object,old.object));
   ok(row.module+": exact output path",row.carrier_path==="root361_object_carriers/"+row.module+".olean");
   ok(row.module+": safe validated module",/^P196(?:\.[A-Za-z0-9_]+)+$/.test(row.module));
   ok(row.module+": original audit scope retained",eq(row.original_qualification,scope)&&row.scope_label===old.qualification_scope);
   ok(row.module+": no full-type credit",row.new_full_public_type_credit===0);
 }
 ok("fixed five-source intake unchanged",eq(I.contract.fixed_intake,{sources:5,source_bytes:53684,ordered_audits:47,public_types:65,combined_prior_objects:83,native_prior_objects:62,external_prior_objects:21}));
 ok("all no-execution counters",Object.values(I.contract.execution).every(x=>x===0));
 return{schema:"P196_GUARD18_ROOT361_CARRIER_RETENTION_AUTHOR_CHECKS_V1",comparisons:tests.length,findings:tests.filter(t=>!t.pass),checks:tests,execution:I.contract.execution};
}