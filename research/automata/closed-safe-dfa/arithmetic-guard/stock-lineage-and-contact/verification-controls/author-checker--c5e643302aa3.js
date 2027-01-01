function checkSaved49(I,H){
 const checks=[],findings=[],eq=(name,a,b)=>{const pass=H.equal(a,b);checks.push({name,pass});if(!pass)findings.push({name});},ok=(n,p)=>eq(n,!!p,true),D=I.descriptor,A=I.adoption,C=I.custody,B=I.batch,K=I.cache,F=I.inventory,M=I.parent_manifest;
 for(const [key,raw] of Object.entries(I.raw))eq("Whole input "+key,H.textPin(raw),I.pins[key]);
 eq("Descriptor helper schema",D.schema,"P196_GUARD31_ADOPTED_GUARD30_TWO_OBJECT_DESCRIPTOR_V1");
 eq("Original two admissions",A.source_and_type_admissions.length,2);eq("Original two rejections",A.rejected_sources.length,2);eq("Original four consumed",A.consumed.length,4);eq("Original ten uninvoked",A.uninvoked.length,10);
 eq("Original zero findings",A.findings,[]);eq("Actual1448 checks",A.comparisons,1448);
 eq("Original47 literal cache",B.restored_original_cache,K.restored_rows);eq("Original47 count",B.restored_original_cache.length,47);
 eq("Prior byte total",B.restored_original_cache.reduce((n,r)=>n+r.object.bytes,0),34252224);
 for(const [key,p] of Object.entries(D.parent_saved47.manifest_bindings))eq("Literal prior component "+key,p,M[key]);
 eq("Original manifest pin",D.original_manifest,I.pins.parent_manifest);
 for(const key of ["adoption","custody","inventory","batch","cache","observation","runtime"])eq("Authority "+key,D.authorities[key],I.pins[key]);
 eq("Original closed observer peer",D.authorities.observer_peer,A.observer_peer);eq("Original observer is closed current30",A.observer.git_blob,"4ec17c06470a5aebf3c5ba742a82216095818eb6");
 eq("Custody actual run",C.run_id,A.origin.run_id);eq("Custody actual job",C.job_id,A.origin.job_id);eq("Custody head",C.activation_commit,A.origin.activation_commit);eq("Batch original head",B.head,C.activation_commit);
 eq("Original inventory counts",F.counts,{files:228,chunks:477,raw_bytes:10918042,binary_files:13});eq("Original207 blobs",F.published_unique_blobs,207);
 const members=new Map(F.files.map(x=>[x.path,x.pin]));eq("Unique228 members",members.size,228);
 eq("Original consumed exact",D.original_partition.consumed,A.consumed);eq("Original uninvoked source identities",D.original_partition.uninvoked_sources,A.uninvoked.map(x=>x.source));
 eq("Entered indices",B.results.map(x=>x.index),[0,1,2,3]);eq("Entered dispositions",B.results.map(x=>x.status),["PASS","PASS","REJECTED","REJECTED"]);
 eq("Ten blocked indices",B.uninvoked.map(x=>x.index),[4,5,6,7,8,9,10,11,12,13]);eq("Two original imported processes",B.imported_type_audit_compiler_invocations,2);
 eq("No original provider recompiles",B.restored_provider_compiler_invocations,0);eq("No original new archive",B.new_external_archive_acquisitions,0);
 const known=new Set(B.restored_original_cache.map(x=>x.module)),imports=s=>s.split("\n").filter(x=>/^\s*import\s+/.test(x)).flatMap(x=>x.trim().slice(7).trim().split(/\s+/));
 const audits=s=>{const rows=[],rx=/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs;let x;while((x=rx.exec(s)))rows.push({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(y=>y.trim()).filter(Boolean)});return rows;};
 for(let j=0;j<2;j++){
  const p=D.providers[j],q=A.source_and_type_admissions[j],E=I.evidence[j],target=M.build_order[j];
  eq("New index "+j,p.index,47+j);eq("Original index "+j,p.original_index,j);eq("Source target "+j,p.source,target.source);eq("Original target complete "+j,D.original_targets[j],target);
  for(const key of ["module","source","object","driver","evidence"])eq("Exact admitted "+j+" "+key,p[key],q[key]);
  eq("Actual row locator "+j,p.qualification.path,["source_and_type_admissions",j]);
  eq("Canonical row plus LF "+j,p.qualification.whole_row_digest,H.textPin(H.canonical(q)+"\n"));
  eq("Actual run "+j,p.original_run,{run_id:C.run_id,job_id:C.job_id,head:C.activation_commit,attempt:1});
  eq("Original type count "+j,p.public_type_count,[9,6][j]);eq("Source audits "+j,p.ordered_audits,q.ordered_source_audits);eq("Type audits "+j,p.ordered_audits,q.ordered_type_audits);
  eq("Zero new credit "+j,p.qualification.new_public_type_credit,0);eq("No archive "+j,p.archive_acquisitions,0);
  eq("Original source bytes "+j,H.textPin(E.source),p.source);eq("Original driver bytes "+j,H.textPin(E.driver),p.driver);
  eq("Exact source imports "+j,imports(E.source),p.imports);eq("Exact driver import "+j,imports(E.driver),[p.module]);for(const n of p.imports)ok("Ready dependency "+j+" "+n,known.has(n)||n.startsWith("Init")||n.startsWith("Lean"));known.add(p.module);
  const consumed=JSON.parse(E.consumed),started=JSON.parse(E.started),original=JSON.parse(E.source_receipt),qualified=JSON.parse(E.qualified_receipt),audit=JSON.parse(E.type_receipt),entry=JSON.parse(E.type_entry);
  eq("Consumed whole target "+j,consumed.target,target);eq("Original qualified row "+j,qualified,B.results[j]);eq("Original source receipt "+j,original,qualified.original);eq("Original imported receipt "+j,audit,qualified.imported_type_audit);
  eq("Original PASS source "+j,original.status,"PASS");eq("Original PASS type "+j,audit.status,"PASS");eq("Original exact object "+j,original.candidate_object,p.object);eq("Original exact driver "+j,audit.source,p.driver);
  eq("Original imported type number "+j,audit.public_type_count,p.public_type_count);eq("Exact audit entry command "+j,entry.command,audit.command);
  eq("Original started source "+j,started.source,p.source);eq("Original emitted object member "+j,members.get(q.object_member.path),p.object);
  for(const [name,pin] of Object.entries(p.evidence))eq("Exact original evidence "+j+" "+name,H.textPin(E[name]),pin);
  for(const rec of p.original_members)eq("Original member "+rec.path,members.get(rec.path),rec.pin);
  for(const label of ["source","type"]){const rr=label==="source"?original:audit,out=E[label+"_stdout"],err=E[label+"_stderr"];for(const [part,txt] of [["stdout",out],["stderr",err]]){const pin=H.textPin(txt);eq("Receipt bytes "+j+label+part,pin.bytes,rr[part].bytes);eq("Receipt SHA "+j+label+part,pin.sha256,rr[part].sha256);}eq("Ordered original audits "+j+label,audits(out+err),rr.printed_axioms);eq("Audit names "+j+label,audits(out+err).map(x=>x.declaration),p.ordered_audits);ok("Original clean audits "+j+label,!out.includes("sorryAx")&&!err.includes("sorryAx")&&audits(out+err).every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));}
  eq("Exact retention "+j,p.retained_path,"saved_guard30/"+p.module.split(".").at(-1)+".olean");
 }
 eq("New49 dependency availability",known.size,49);eq("Added byte count",D.providers.reduce((n,p)=>n+p.object.bytes,0),536560);
 eq("Full object count",D.counts.total_qualified_objects,49);eq("Full object bytes",D.counts.total_object_bytes,34252224+536560);eq("Full payload bytes",D.counts.total_payload_bytes,24952601+536560);
 eq("11 full emitted objects",D.counts.fully_emitted_additional_objects,11);eq("Full emitted bytes",D.counts.fully_emitted_additional_object_bytes,4574784+536560);
 eq("Unchanged prior38 omission",D.counts.old38_omission_payload_bytes,20377817);eq("Preserved original15 types",D.counts.original_full_public_types_retained,15);eq("Preserved original9 audits",D.counts.original_ordered_source_audits_retained,9);
 eq("New copy result schema",I.interface.result.schema,"P196_GUARD31_ADOPTED_GUARD30_COPY_RESULT_V1");eq("Copies two",I.interface.result.expected.copies.length,2);
 eq("Whole added helper",I.inverse.entries[0].after_utf8,I.helper);eq("Whole added descriptor",I.inverse.entries[1].after_utf8,I.raw.descriptor);
 for(const e of I.inverse.entries){eq("Empty prior addition "+e.path,e.before_utf8,"");eq("Full added identity "+e.path,H.textPin(e.after_utf8),e.after);}
 ok("Exclusive file creation retained",I.helper.includes('with path.open("xb") as stream:')&&I.helper.includes("os.fsync(stream.fileno())")&&I.helper.includes('path.chmod(0o444);check(path.read_bytes(),p["object"]'));
 ok("Both ready updates follow copy",I.helper.indexOf('ready[p["module"]]')>I.helper.indexOf('obj=get_blob(p["object"])'));
 ok("Separate original source0/1 evidence",I.helper.includes('evidence=evidence_root/("source_"+str(j))'));
 ok("Full emission excludes no new object",I.helper.includes('p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES'));
 ok("No original compiler/archive call",!/(subprocess|Popen|run_command|download_archive|api_json\()/.test(I.helper));
 return{schema:"P196_GUARD31_SAVED49_STATIC_AUTHOR_CHECKS_V1",comparisons:checks.length,checks,findings,helper:I.pins.helper,descriptor:I.pins.descriptor,execution:{helper:0,source_provider_type:0,binary_acquisition:0,original_endpoint:0,archive:0,ref:0}};
}
