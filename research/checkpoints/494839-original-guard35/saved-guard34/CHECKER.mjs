function checkAdopted34(input,H){
 const {descriptor:d,parent_descriptor:pd,parent_helper:ph,helper:h,inverse:iv,adoption:a,custody:c,inventory:i,batch:b,cache:k,manifest:m,readback:rb,prior54,actual58}=input;
 const checks=[];const eq=(label,x,y)=>{checks.push({label,ok:H.equal(x,y)});};const ok=(label,x)=>{checks.push({label,ok:!!x});};
 eq("Whole inverse prior",H.textPin(ph),iv.before);eq("Whole inverse current",H.textPin(h),iv.after);
 eq("Whole inverse literal old bytes",ph,iv.before_utf8);eq("Whole inverse literal new bytes",h,iv.after_utf8);
 let reconstructed=ph;
 for(const op of iv.operations){
  if(op.operation==="SIMULTANEOUS_LITERAL_INTEGER_TOKENS"){
   const edits=[];reconstructed=reconstructed.replace(/\b(?:50|54|35332896|37465576|2132680|2106|315|698|16239878|20|279)\b/g,(v,offset)=>{edits.push({offset,before:v,after:op.mapping[v]});return op.mapping[v];});
   eq("Simultaneous integer-token positions",edits,op.edits);
  }else{eq("Exact edit occurrence count "+op.before,reconstructed.split(op.before).length-1,op.count);reconstructed=reconstructed.split(op.before).join(op.after);}
 }
 eq("Complete literal helper reconstruction",reconstructed,h);
 eq("Current adoption status",a.status,"VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS");
 eq("Closed original comparisons",a.comparisons,2614);eq("Closed original findings",a.findings,[]);
 eq("Prior pool source rows unchanged",actual58.providers.slice(0,54),prior54.providers);
 eq("Prior exact restored rows",b.restored_original_cache,k.restored_rows);
 eq("Restored provider count",b.restored_original_cache.length,54);
 eq("Original invocation indices",b.results.map(x=>x.index),[0,1,2,15,16]);
 eq("Original result statuses",b.results.map(x=>x.status),["PASS","PASS","REJECTED","PASS","PASS"]);
 eq("Original exact uninvoked indices",b.uninvoked.map(x=>x.index),[3,4,5,6,7,8,9,10,11,12,13,14,17,18]);
 eq("Consumed source count",a.consumed.length,5);eq("Rejected whole source count",a.rejected_sources.length,1);
 eq("Provider totals",[a.original_provider_count,a.provider_count_after_admission],[54,58]);
 eq("Original admitted index map",d.providers.map(x=>x.original_index),[0,1,15,16]);
 eq("Current provider positions",d.providers.map(x=>x.index),[54,55,56,57]);
 eq("Original type counts",d.providers.map(x=>x.public_type_count),[2,6,3,1]);
 eq("Original audit counts",d.providers.map(x=>x.ordered_audits.length),[2,6,2,1]);
 eq("Runtime official identity",c.run_id,b.run_id);eq("Same original head",c.activation_commit,b.head);
 eq("Original capture counts",i.counts,{files:375,chunks:824,raw_bytes:18966501,binary_files:24});
 eq("Complete binary readbacks",rb.length,8);
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
 const ready=new Set(prior54.providers.map(x=>x.module));
 for(const [name,pin] of Object.entries(d.parent_saved54.manifest_bindings))eq("Literal prior manifest binding "+name,pin,m[name]);
 eq("Parent literal bindings plus saved32",Object.keys(d.parent_saved54.manifest_bindings).sort(),[...Object.keys(pd.parent_saved50.manifest_bindings),"adopted_guard32_helper","adopted_guard32_descriptor"].sort());
 for(let j=0;j<4;j++){
  const p=d.providers[j],q=a.source_and_type_admissions[j],t=d.original_targets[j],r=b.results.find(x=>x.index===p.original_index),label=p.module+" ";
  for(const name of ["module","source","object","driver","imports","original_run","evidence"])eq(label+name,p[name],q[name]);
  eq(label+"qualification locator",p.qualification.path,["source_and_type_admissions",j]);
  eq(label+"canonical whole adoption row digest",p.qualification.whole_row_digest,H.textPin(JSON.stringify(canonical(q))+"\n"));
  eq(label+"exact original target",t,m.build_order.find(x=>x.index===p.original_index));
  eq(label+"source original target",p.source,t.source);eq(label+"type original target",p.driver,t.public_type_audit.source);
  eq(label+"audit sequence",p.ordered_audits,q.ordered_source_audits);eq(label+"matching imported audits",p.ordered_audits,q.ordered_type_audits);
  eq(label+"qualification document",p.qualification.document,d.authorities.adoption);
  eq(label+"source PASS",r.original.status,"PASS");eq(label+"type PASS",r.imported_type_audit.status,"PASS");
  eq(label+"source exit",r.original.exit_code,0);eq(label+"type exit",r.imported_type_audit.exit_code,0);
  eq(label+"source object",r.original.candidate_object,p.object);
  eq(label+"source type limits",r.original.limits,r.imported_type_audit.limits);eq(label+"current bounded limits",r.original.limits,m.limits);
  eq(label+"source audits count",r.original.printed_axioms.length,p.ordered_audits.length);
  eq(label+"type audits count",r.imported_type_audit.printed_axioms.length,p.ordered_audits.length);
  for(const rr of [r.original,r.imported_type_audit])for(const report of rr.printed_axioms)ok(label+"allowed axioms "+report.declaration,report.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  ok(label+"topological dependencies",p.imports.every(x=>ready.has(x)||["Std","Init"].includes(x)));ready.add(p.module);
  eq(label+"no replay credit",p.qualification.new_public_type_credit,0);
  eq(label+"exact retained path",p.retained_path,"saved_guard34/"+p.module.split(".").at(-1)+".olean");
  eq(label+"complete original member count",p.original_members.length,14);
  for(const x of p.original_members)eq(label+"member "+x.path,x.pin,i.files.find(f=>f.path===x.path)?.pin);
  ok(label+"new object full physical readback",rb.some(x=>H.equal(x.pin,p.object)));
  eq(label+"new object not omitted",i.omission_markers.some(x=>H.equal(x.pin,p.object)),false);
  eq(label+"exact new cache row",k.verified_new_guard_objects[j],{module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD34_SOURCE_BUILD"}});
 }
 eq("Final provider count",ready.size,58);
 eq("Added object byte sum",d.providers.reduce((s,p)=>s+p.object.bytes,0),1188328);
 eq("Final object byte sum",actual58.providers.reduce((s,p)=>s+p.object.bytes,0),38653904);
 eq("Retained raw additional payload sum",d.counts.fully_emitted_additional_object_bytes,7788136+1188328);
 for(const field of ["provider_recompilations","new_external_archive_acquisitions"])eq("No new action "+field,a[field],0);
 for(const field of ["source_compiler","provider_compiler","imported_type_audit","original_endpoint","archive","ref"])eq("Disabled author action "+field,d.execution[field],0);
 for(const gate of ['all(n in ready or n in OFFICIAL_SDK_MODULES','len(ready)==len(restored)==54+j','audits(out.decode("utf-8")+err.decode("utf-8")','with path.open("xb")','path.chmod(0o444)','p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES','p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST','b["restored_original_cache"]==k["restored_rows"]==restored'])ok("Preserved complete helper gate "+gate,h.includes(gate));
 ok("No executable tool expansion",!/\b(?:subprocess|Popen|os\.system|urllib|requests|eval|exec)\s*\(/.test(h));
 return{schema:"P196_ADOPTED34_HELPER_STATIC_REVIEW_V1",status:checks.every(x=>x.ok)?"STATIC_CLOSED_DISTINCT_PEER_PENDING":"FINDINGS",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),native_execution:false,mathematical_credit:0};
}