function checkTerminal69(I,U) {
  const p=JSON.parse(I.plan),api=JSON.parse(I.api),reg=JSON.parse(I.registry);
  const eq=JSON.parse(I.equality),cache=JSON.parse(I.cache),m44=JSON.parse(I.native44),peer=JSON.parse(I.peer);
  const checks=[];
  function ck(name,pass,detail){checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
  ck("two unchanged source bodies",p.tasks.length===2&&api.subjects.every((s,i)=>U.git(s.raw)===s.source.git_blob&&U.bytes(s.raw)===s.source.bytes&&U.sha256(s.raw)===s.source.sha256&&U.eq(p.tasks[i].source,s.source)));
  ck("five complete imported interfaces and40 inputs",p.tasks.reduce((n,t)=>n+t.interfaces.length,0)===5&&p.tasks.flatMap(t=>t.interfaces).reduce((n,t)=>n+t.explicit_inputs,0)===40);
  ck("57 literal accepted API rows",U.eq(p.providers,api.accepted_import_cone)&&p.providers.length===57);
  ck("57 exact915 registry rows",p.providers.every(r=>reg.filter(x=>x.module===r.module).length===1&&U.eq(reg.find(x=>x.module===r.module),r)));
  ck("57 exact Native44 manifest rows",p.providers.every(r=>m44.providers.filter(x=>x.module===r.module).length===1&&U.eq(m44.providers.find(x=>x.module===r.module),r)));
  const positions=new Map(p.providers.map((x,i)=>[x.module,i]));
  ck("acyclic import cone",p.providers.every((r,i)=>r.imports.every(n=>["Std","Lean"].includes(n)||(positions.has(n)&&positions.get(n)<i))));
  ck("two pending dependency order",p.tasks[0].requires_pending.length===0&&U.eq(p.tasks[1].requires_pending,[p.tasks[0].module])&&p.tasks.every(x=>!p.providers.some(r=>r.module===x.module)));
  ck("57 original bytes",p.providers.reduce((n,r)=>n+r.object.bytes,0)===25776232);
  const legacy=p.providers.filter(r=>r.provider.kind==="original_partial_archive_member");
  ck("34 exact old mapping rows",legacy.length===34&&legacy.every(r=>{const ms=eq.members.filter(x=>x.module===r.module);return ms.length===1&&U.eq(ms[0].source,r.source)&&U.eq(ms[0].object,r.object)&&U.eq(ms[0].current_provider,r.provider)&&ms[0].current_destination===r.destination&&ms[0].checkout_archive_member===r.provider.member;}));
  ck("34 archived member rows exact",legacy.every(r=>{const e=eq.members.find(x=>x.module===r.module),c=cache.files[r.provider.member];return e&&c&&U.eq(c,e.checkout_member)&&c.archive_type==="regular"&&c.bytes===r.object.bytes&&c.sha256===r.object.sha256;}));
  ck("34 selected bytes",legacy.reduce((n,r)=>n+r.object.bytes,0)===15086472);
  ck("whole62 equality map retained",eq.members.length===62&&eq.current_raw_object_bytes===25589064);
  ck("whole26 raw archive parts retained",U.eq(p.legacy_checkout_archive,m44.legacy_checkout_archive)&&p.legacy_checkout_archive.parts.length===26&&p.legacy_checkout_archive.parts.every((r,i)=>r.index===i)&&p.legacy_checkout_archive.parts.reduce((n,r)=>n+r.bytes,0)===13393898);
  ck("historical archive label unchanged",cache.status==="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS");
  ck("closed247 plus15 source peer reused",peer.status==="CLOSED_NO_CONCRETE_FINDING_SOURCE_ONLY"&&peer.counts.static_checks===247&&peer.counts.bounded_topics===15&&peer.counts.concrete_findings===0);
  const by=new Map(p.materials.map(x=>[x.pin.git_blob,x]));
  ck("157 unique material aliases",by.size===p.materials.length&&p.materials.length===157&&p.materials.every(x=>x.path==="cas/"+x.pin.git_blob));
  for(const r of p.providers)ck("provider:"+r.module,r.source.bytes>0&&r.object.bytes>0&&by.has(r.source.git_blob)&&r.destination===r.module.replaceAll(".","/")+".olean",{kind:r.provider.kind,source:r.source.git_blob,object_sha256:r.object.sha256});
  for(const name of ["require","sha","blobsha","check","strings","gzip_object","zlib_object","imports_of","accepted_receipt_record"]){
    const start=I.donor.indexOf("def "+name+"("),end=I.donor.indexOf("\ndef ",start+1),body=I.donor.slice(start,end<0?I.donor.length:end);
    ck("literal decoder:"+name,start>=0&&I.script.includes(body));
  }
  ck("no network or proof entry in materializer",!/(?:urlopen|requests\.|urllib\.|subprocess[^\n]*(?:lean|checker))/.test(I.script));
  ck("exact one decompressor entry",(I.script.match(/subprocess\.Popen/g)||[]).length===1&&I.script.includes('["zstd", "-d", "-q", "-c", str(inner)]'));
  ck("fresh single object view",I.script.includes('not out.exists() and not out.is_symlink()')&&I.script.includes('"Single exact57 import view; no shadow object"'));
  ck("materialization is not proof execution",p.materialization.compiler_invocations===false&&p.materialization.kernel_replays===false);
  for(let i=0;i<2;i++){
    const t=p.tasks[i],audit=I.audits[i];
    ck("audit bytes:"+t.module,U.git(audit)===t.audit.git_blob&&U.bytes(audit)===t.audit.bytes&&U.sha256(audit)===t.audit.sha256);
    ck("audit owning import:"+t.module,audit.startsWith("import "+t.module+"\n"));
    ck("source query order:"+t.module,U.eq(t.source_axiom_queries,api.subjects[i].audits));
    ck("audit query order:"+t.module,U.eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),t.imported_audit_queries));
  }
  return {schema:"R94_C375_TERMINAL69_INPUTS_AUTHOR_METADATA_CHECK_V1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NOT_EXECUTED":"BLOCKED",author:"/root/proof_inventory",check_count:checks.length,checks,subject_corrections:[],accepted_proof_or_checker_reruns:0,opaque_payload_acquisitions:0,compiler_invocations:0,materializer_executions:0,qualification:"New input-construction checks only. Closed247+15 donor peer reused; no native acceptance or decoder execution inferred."};
}