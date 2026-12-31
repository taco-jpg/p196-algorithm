function checkGuard8Restorer(c,H){
 const out=[],stable=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(stable):Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])]))):x;
 const eq=(x,y)=>JSON.stringify(stable(x))===JSON.stringify(stable(y)), ck=(n,b)=>out.push({name:n,pass:!!b});
 const text=p=>{const r=c.text[p.git_blob];if(r===undefined)throw Error("missing "+p.git_blob);return r;},json=p=>JSON.parse(text(p));
 const pin=(n,s,p)=>ck(n,eq(H.textPin(s),p));
 pin("new helper bytes",c.helper,c.helper_pin);pin("descriptor bytes",c.descriptor_raw,c.descriptor_pin);
 const d=JSON.parse(c.descriptor_raw),iv=JSON.parse(c.inverse_raw);
 let f=iv.before;for(let i=0;i<iv.operations.length;i++){const o=iv.operations[i];ck("forward region "+i,f.slice(o.at,o.at+o.before.length)===o.before);f=f.slice(0,o.at)+o.after+f.slice(o.at+o.before.length);}
 ck("whole forward",f===c.helper&&f===iv.after);let r=f;
 for(let i=iv.operations.length-1;i>=0;i--){const o=iv.operations[i];ck("reverse region "+i,r.slice(o.at,o.at+o.after.length)===o.after);r=r.slice(0,o.at)+o.before+r.slice(o.at+o.after.length);}
 ck("whole reverse",r===iv.before);pin("literal donor helper",r,iv.old_source);
 ck("no new endpoint/compiler calls",!/api_json\(|download\(|subprocess\.|import_type_audit\(|invoke_original_guard\(|install_runtime\(/.test(c.helper));
 ck("correct actual inventory field",c.helper.includes('inventory["counts"]["raw_files"]==321')&&!c.helper.includes('inventory["counts"]["files"]'));
 const inv=json(d.inventory),review=json(d.root_custody_review),ad=json(d.root_acceptance),b=json(d.batch),cache=json(d.cache),m=json(d.original_manifest);
 const files=Object.fromEntries(inv.files.map(x=>[x.path,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256}]));
 ck("321 unique original members",Object.keys(files).length===321&&inv.counts.raw_files===321);
 ck("whole original raw byte count",inv.files.reduce((s,x)=>s+x.bytes,0)===6664712);
 ck("all original raw bytes published",inv.all_decoded_byte_identities_verified===true&&inv.all_raw_blobs_published===true);
 for(const [n,v] of [["inventory",d.inventory],["batch",d.batch],["fresh_cache",d.cache]])ck("Root review "+n,eq(review[n],v));
 ck("Root accepted exact same records",eq(review.accepted,ad.accepted)&&eq(ad.custody_review,d.root_custody_review));
 ck("Root retained total",review.counts.accepted_objects_total===23&&review.counts.total_preserved_source_audits===289&&review.counts.total_preserved_public_types===195);
 ck("original run/job/head",inv.original_run===d.original_run.run_id&&inv.original_job===d.original_run.job_id&&inv.original_head===d.original_run.head&&ad.run===d.original_run.run_id&&ad.job===d.original_run.job_id);
 ck("original entered order",eq(b.results.map(x=>x.index),[0,2,3,4,6,7]));
 ck("original outcomes",eq(b.results.map(x=>x.status),["REJECTED","PASS","PASS","REJECTED","PASS","PASS"]));
 ck("original no-entry order",eq(b.uninvoked.map(x=>x.index),[1,5])&&b.uninvoked.every(x=>x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0));
 ck("exact original source/type counts",b.source_compiler_invocations===6&&b.new_guard_source_compiler_invocations===6&&b.imported_type_audit_compiler_invocations===4);
 for(const k of ["dependency_cache_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions"])ck("zero "+k,b[k]===0);
 ck("19 prior copied",b.prior_fresh_objects_copied===19&&cache.copied_dependency_count===19&&cache.restored_rows.length===19&&cache.rows.length===0);
 const ctrl={};for(const [k,v] of Object.entries(d.control_members)){ck("control inventory "+k,eq(files[v.path],v.pin));pin("control bytes "+k,text(v.pin),v.pin);ctrl[k]=json(v.pin);}
 for(const k of ["manifest","selection","authority","controller"])ck("original activation "+k,eq(ctrl.activation[k],d["original_"+k]));
 for(const k of ["manifest","selection"])ck("original authority "+k,eq(ctrl.authority[k],d["original_"+k]));
 for(const [k,v] of Object.entries(d.prior_restorations))ck("prior restoration "+k,eq(m[k],v));
 const ax=s=>[...s.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([\s\S]*?)\]|does not depend on any axioms)/g)].map(x=>({declaration:x[1],axioms:x[2]?x[2].split(",").map(x=>x.trim()).filter(Boolean):[]}));
 const ready=new Set(cache.restored_rows.map(x=>x.module));
 for(let pos=0;pos<d.rows.length;pos++){
  const row=d.rows[pos],n=row.index,target=m.build_order[n],q=b.results.find(x=>x.index===n),tag=n+": ";
  for(const [k,v] of Object.entries(ad.accepted[pos]))ck(tag+"admitted "+k,eq(row[k],v));
  ck(tag+"full original descriptor",eq(row.original_target,target));ck(tag+"source/import/audit",eq(row.source,target.source)&&eq(row.imports,target.imports)&&eq(row.audits,target.audits));
  for(const group of ["evidence","type_evidence"])for(const [k,v] of Object.entries(row[group])){
   ck(tag+group+" inventory "+k,eq(files[v.path],v.pin));
   if(k!=="object")pin(tag+group+" complete "+k,text(v.pin),v.pin);
  }
  const raw=Object.fromEntries(Object.entries(row.evidence).filter(([k])=>k!=="object").map(([k,v])=>[k,text(v.pin)]));
  const typed=Object.fromEntries(Object.entries(row.type_evidence).map(([k,v])=>[k,text(v.pin)]));
  const proof=JSON.parse(raw.receipt),qualified=JSON.parse(raw.qualified_receipt),consumed=JSON.parse(raw.consumed),started=JSON.parse(raw.process_started),a=JSON.parse(typed.receipt),entry=JSON.parse(typed.entry);
  ck(tag+"qualified original exactly",eq(qualified,q)&&eq(qualified.original,proof)&&eq(qualified.imported_type_audit,a));
  ck(tag+"both original checks PASS",proof.status==="PASS"&&proof.exit_code===0&&proof.adoptable_object===true&&qualified.status==="PASS"&&qualified.usable_fresh_object===true&&a.status==="PASS"&&a.exit_code===0);
  ck(tag+"original object/source",eq(proof.source,row.source)&&eq(proof.candidate_object,row.object));
  ck(tag+"single original entry",proof.original_invocations===1&&proof.dependency_cache_compiler_invocations===0&&proof.new_guard_source_compiler_invocations===1&&consumed.reentry_allowed===false&&consumed.status==="CONSUMED_BEFORE_PROCESS_ENTRY");
  ck(tag+"original command",consumed.command.length===6&&eq(consumed.command.slice(1,4),["-j","1","-o"])&&consumed.command[5]===target.relative_source&&eq(consumed.target,target));
  ck(tag+"real process",started.module===row.module&&eq(started.source,row.source)&&started.role==="new_guard_source"&&started.dependency_cache_compiler_invocations===0&&started.new_guard_source_compiler_invocations===1&&Number.isInteger(started.pid)&&started.pid>0);
  for(const [kind,stdout,stderr,receipt,names] of [["proof",raw.stdout,raw.stderr,proof,row.audits],["types",typed.stdout,typed.stderr,a,row.type_descriptor.audits]]){
   const pp=H.textPin(stdout),ep=H.textPin(stderr);
   ck(tag+kind+" whole streams",stderr===""&&pp.bytes===receipt.stdout.bytes&&pp.sha256===receipt.stdout.sha256&&ep.bytes===receipt.stderr.bytes&&ep.sha256===receipt.stderr.sha256);
   const parsed=ax(stdout);ck(tag+kind+" parsed ordered audits",eq(parsed,receipt.printed_axioms)&&eq(parsed.map(x=>x.declaration),names));
   ck(tag+kind+" allowed axioms only",parsed.every(x=>x.axioms.every(z=>["propext","Classical.choice","Quot.sound"].includes(z))));
  }
  ck(tag+"source audits count",proof.printed_axioms.length===row.source_audit_count);
  ck(tag+"type descriptor",eq(row.type_descriptor,m.new_source_public_type_audits[n])&&eq(a.source,row.type_descriptor.source)&&a.public_type_count===row.imported_public_type_count&&a.original_subject_proof_recompilations===0&&a.accepted_provider_source_invocations===0&&a.separate_official_object_checker===false);
  ck(tag+"type entry",eq(entry.source,a.source)&&eq(entry.command,a.command)&&eq(entry.limits,m.limits)&&entry.original_subject_proof_recompilations===0&&entry.accepted_provider_source_invocations===0&&entry.automatic_retry_allowed===false);
  ck(tag+"limits literal",eq(proof.limits,m.limits)&&eq(consumed.limits,m.limits)&&eq(a.limits,m.limits));
  ck(tag+"original cache row",eq(cache.verified_new_guard_objects[pos],{module:row.module,fresh:{index:n,source:row.source,object:row.object,origin:"ORIGINAL_GUARD7_SOURCE_BUILD"}}));
  ck(tag+"source import lines",eq(raw.source.split(/\r?\n/).filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),row.imports));
  ck(tag+"topological copied suppliers",row.imports.every(x=>ready.has(x)||["Std","Lean"].includes(x)));
  ck(tag+"new copied module",!ready.has(row.module)&&row.restored_index===19+pos);ready.add(row.module);
 }
 ck("four added totals",d.rows.length===4&&d.rows.reduce((s,x)=>s+x.object.bytes,0)===4755792&&d.rows.reduce((s,x)=>s+x.source_audit_count,0)===35&&d.rows.reduce((s,x)=>s+x.imported_public_type_count,0)===39);
 ck("combined totals",ready.size===23&&cache.restored_rows.reduce((s,x)=>s+x.object.bytes,0)+4755792===30236384);
 return {schema:"P196_GUARD8_RESTORER_TEXT_COMPARISONS_V1",status:out.every(x=>x.pass)?"PASS":"FAIL",comparisons:out.length,findings:out.filter(x=>!x.pass),checks:out,execution:{python:0,lean:0,provider:0,object:0,endpoint:0}};
}
