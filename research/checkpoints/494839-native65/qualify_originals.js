function qualifyNative64(files, manifest, original, helpers) {
  const evidence = new Map(files.map(f=>[f.path,f]));
  const member = new Map(manifest.members.map(m=>[m.name,m]));
  const need=(p)=>{const f=evidence.get("critical/"+p);if(!f)throw Error("Missing "+p);return f;};
  const eq=(a,b)=>helpers.equal(a,b);
  const require=(x,m)=>{if(!x)throw Error(m);};
  const parse=(s)=>[...s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs)].map(m=>({declaration:m[1],axioms:m[2]?m[2].split(",").map(s=>s.trim()).filter(Boolean):[]}));
  const batch=JSON.parse(need("BATCH_RECEIPT.json").text);
  require(batch.selected_source_count===73 && batch.accepted_provider_invocations===0,"Batch scope");
  require(batch.results.length===17 && batch.blocked.length===56,"Original disposition counts");
  const byModule=new Map(batch.results.map(r=>[r.module,r]));
  const available=new Set(original.providers.map(r=>r.module));
  const accepted=[],failed=[],blocked=[];
  let checks=0;
  for (const t of original.subjects) {
    const prefix="source_"+t.index+"/";
    const r=byModule.get(t.module);
    if(!r) {
      const u=JSON.parse(need(prefix+"UNINVOKED.json").text);
      require(u.status==="UNINVOKED_MISSING_ACCEPTED_SUPPLIER" && u.original_invocations===0 && eq(u.source,t.source) && u.module===t.module,"Exact blocked source");
      require(batch.uninvoked.includes(t.source.git_blob),"Batch blocked binding");
      require(!evidence.has("critical/"+prefix+"SOURCE_CONSUMED.json"),"No blocked marker");
      blocked.push({index:t.index,module:t.module,source:t.source,evidence:need(prefix+"UNINVOKED.json").pin,missing_modules:u.missing_modules});
      checks+=3;continue;
    }
    const source=need(prefix+"SOURCE.lean.txt"),consumed=need(prefix+"SOURCE_CONSUMED.json"),receipt=need(prefix+"RECEIPT.json"),stdout=need(prefix+"STDOUT.txt"),stderr=need(prefix+"STDERR.txt");
    const c=JSON.parse(consumed.text),rr=JSON.parse(receipt.text);
    require(eq(source.pin,t.source) && eq(helpers.textPin(source.text),t.source),"Source bytes");
    require(eq(c.target,t) && c.status==="CONSUMED_BEFORE_PROCESS_ENTRY" && c.reentry_allowed===false,"Exact consumed selection");
    require(eq(rr,r) && eq(r.source,t.source) && r.module===t.module,"Exact original receipt and batch join");
    require(r.original_invocations===1 && r.accepted_provider_invocations===0,"Invocation accounting");
    require(eq(r.limits,original.limits) && eq(c.limits,r.limits),"Original limits");
    require(stdout.pin.bytes===r.stdout.bytes && stdout.pin.sha256===r.stdout.sha256 && stderr.pin.bytes===r.stderr.bytes && stderr.pin.sha256===r.stderr.sha256,"Full stream identities");
    require(c.command.length===6 && c.command[1]==="-j" && c.command[2]==="1" && c.command[3]==="-o" && c.command[5]===t.relative_source,"Lean invocation command");
    checks+=7;
    const ff=Object.fromEntries([source,consumed,receipt,stdout,stderr].map(f=>[f.path.slice(("critical/"+prefix).length),f.pin]));
    if(r.status!=="PASS") {failed.push({index:t.index,module:t.module,source:t.source,exit_code:r.exit_code,audit_error:r.audit_error??null,candidate_object:r.candidate_object??null,files:ff});continue;}
    const printed=parse(stdout.text),ins=need(prefix+"INSTALLED_SUPPLIER.json"),installed=JSON.parse(ins.text);
    const objectName=prefix+t.module.split(".").at(-1)+".olean",om=member.get(objectName);
    require(r.exit_code===0 && r.adoptable_object===true,"Accepted compiler result");
    require(eq(printed,r.printed_axioms) && eq(printed.map(r=>r.declaration),t.audits),"Exact ordered original audits");
    require(printed.every(r=>r.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))) && !stdout.text.includes("sorryAx"),"Allowed axiom closure");
    require(om && om.bytes===r.candidate_object.bytes && om.sha256===r.candidate_object.sha256 && om.git_blob===r.candidate_object.git_blob && !om.is_directory,"Exact original archive object");
    require(installed.module===t.module && eq(installed.source,t.source) && eq(installed.object,r.candidate_object) && eq(installed.audits,printed) && installed.accepted_provider_invocations===0 && installed.mode==="0444","Original installed supplier");
    require(t.imports.filter(n=>n.startsWith("P196.")).every(n=>available.has(n)),"Only accepted actual predecessors");
    checks+=6;available.add(t.module);
    accepted.push({index:t.index,module:t.module,source:t.source,imports:t.imports,object:r.candidate_object,object_member:objectName,audits:printed,status:"ORIGINAL_COMPILER_AND_EXACT_AUDITS_ACCEPTED",original_status:"PASS",original_run:52899638109,original_job:163771010839,original_head:"de643e2ee28598ec1c566d301696a7cda7c55a25",original_invocations:1,additional_compiler_invocations:0,files:{...ff,"INSTALLED_SUPPLIER.json":ins.pin},provider:{kind:"original_zip_archive_member",archive:manifest.archive,member:objectName,receipt:receipt.pin,receipt_mode:"native",adoptable_object_required:true,original_run:52899638109,original_job:163771010839}});
  }
  require(accepted.length===10 && failed.length===7 && blocked.length===56,"Final exact counts");
  require(failed.filter(r=>r.exit_code===0).length===1 && failed.find(r=>r.exit_code===0).index===69,"Audit mismatch remains separately qualified");
  return {schema:"P196_NATIVE64_ORIGINAL_TEN_PASS_QUALIFICATION_V1",status:"TEN_EXACT_ORIGINALS_ACCEPTED",checks:checks+4,findings:[],accepted,failed,blocked,archive:manifest.archive,manifest:helpers.textPin(JSON.stringify(manifest)),additional_source_invocations:0,accepted_provider_invocations:0,source69:"Separate same-object namespace qualification required",global_p196:"OPEN"};
}