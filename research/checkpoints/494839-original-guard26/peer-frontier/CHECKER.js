function verifySaved39(I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),eq=(a,b)=>H.canonical(a)===H.canonical(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pin=(s,p)=>eq(H.textPin(s),p3(p));
 const d=I.d,p=d.provider,A=I.A,ad=A.adoption,cu=A.custody,iv=A.inventory,b=A.batch,c=A.cache,rt=A.runtime,m=I.m,v=I.inv;
 ck("whole one-append inverse",v.operations.length===1&&v.operations[0].before==="");
 ck("whole before and after",v.before_utf8===I.parent&&v.after_utf8===I.combined);
 ck("literal old38 plus addition",I.combined===I.parent+I.helper);
 const op=v.operations[0];ck("exact append coordinate",op.offset_utf16===I.parent.length&&op.after===I.helper);
 ck("whole reverse",I.combined.slice(0,op.offset_utf16)+I.combined.slice(op.offset_utf16+op.after.length)===I.parent);
 ck("disabled exact copy status",d.status==="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECT");
 ck("old38 helper exact",pin(I.parent,d.parent_saved38.helper));
 ck("old38 descriptor/catalogue",eq(d.parent_saved38.descriptor,m.prior_descriptor)&&eq(d.parent_saved38.catalogue,m.saved_carrier_catalog));
 for(const[k,w]of Object.entries(I.rawA))ck("authority "+k,pin(w.raw,d.authorities[k]));
 ck("adoption exact status",ad.status==="COMPLETE_ORIGINAL_PARTITION_ONE_SOURCE_AND_FULL_TYPES_ADMITTED"&&ad.comparisons===632&&ad.findings.length===0);
 ck("mixed original partition",ad.source_and_type_admissions.length===1&&ad.rejected_sources.length===1&&ad.consumed.length===2&&ad.uninvoked.length===5);
 ck("counts38 to39",ad.original_provider_count===38&&ad.provider_count_after_admission===39);
 ck("custody anchors",eq(ad.original_custody,d.authorities.custody)&&eq(cu.original_inventory,d.authorities.inventory));
 ck("terminal failure retained",cu.original_run.status==="completed"&&cu.original_run.conclusion==="failure");
 ck("run/head exact",cu.original_run.run_id===b.run_id&&cu.original_run.head===b.head&&cu.original_run.attempt===1);
 ck("84files139chunks2binary",eq(iv.counts,{files:84,chunks:139,raw_bytes:2858169,binary_files:2})&&iv.published_unique_blobs===82);
 ck("literal restored38",eq(b.restored_original_cache,c.restored_rows)&&b.restored_original_cache.length===38);
 ck("historical23/24 anchors",eq(b.guard23_snapshot,m.guard23_snapshot)&&eq(b.guard24_consumption_snapshot,m.guard24_consumption_snapshot));
 ck("separate latest25 snapshot",eq(m.guard25_consumption_snapshot,d.authorities));
 ck("entered statuses",eq(b.results.map(r=>[r.index,r.status]),[[0,"PASS"],[1,"REJECTED"]]));
 ck("original source2/type1 counts",b.source_compiler_invocations===2&&b.new_guard_source_compiler_invocations===2&&b.imported_type_audit_compiler_invocations===1);
 ck("five blocked identities",eq(b.uninvoked.map(r=>r.index),[2,3,4,5,6])&&eq(b.uninvoked.map(r=>r.source),d.original_partition.uninvoked_sources));

 for(const k of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"])ck("zero historical "+k,b[k]===0&&c[k]===0);
 const q=ad.source_and_type_admissions[0];ck("adoption locator",eq(p.qualification.document,d.authorities.adoption)&&eq(p.qualification.path,["source_and_type_admissions",0]));
 ck("whole admission digest",pin(H.canonical(q)+"\n",p.qualification.whole_row_digest));
 for(const k of ["module","source","object","driver","evidence"])ck("adopted "+k,eq(q[k],p[k]));
 ck("original10types6audits",p.public_type_count===q.public_types&&q.public_types===10&&p.ordered_audits.length===6&&eq(q.ordered_source_audits,p.ordered_audits)&&eq(q.ordered_type_audits,p.ordered_audits));
 ck("zero new scope credit",p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
 const members=new Map(iv.files.map(r=>[r.path,r.pin]));ck("84 unique inventory members",members.size===84);
 for(const x of p.original_members)ck("member "+x.path,eq(members.get(x.path),x.pin));
 ck("batch/cache members",eq(members.get("control_evidence/BATCH_RECEIPT.json"),d.authorities.batch)&&eq(members.get("control_evidence/FRESH_CACHE_MANIFEST.json"),d.authorities.cache));
 ck("object member",eq(members.get(p.original_object_member.path),p.original_object_member.pin)&&eq(p.original_object_member.pin,p.object));
 ck("official runtime",eq(rt.archive,m.runtime.archive)&&eq(rt.executable,m.runtime.executable)&&eq(rt.hydration_receipt,m.runtime.hydration_pin)&&rt.version_from_original===m.runtime.version&&rt.version_probe_invocations===0);
 const e=I.E,j=k=>JSON.parse(e[k].raw),co=j("consumed"),st=j("started"),sr=j("source_receipt"),qr=j("qualified_receipt"),tr=j("type_receipt"),te=j("type_entry");
 for(const[k,w]of Object.entries(e))ck("original evidence pin "+k,pin(w.raw,p.evidence[k]));
 ck("source consumed before entry",eq(co.target,d.original_target)&&co.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&co.reentry_allowed===false);
 ck("actual original process",st.pid>0&&eq(st.source,p.source)&&st.module===p.module&&st.new_guard_source_compiler_invocations===1&&st.dependency_cache_compiler_invocations===0);
 ck("whole original qualified row",eq(qr,b.results[0])&&eq(qr.original,sr)&&eq(qr.imported_type_audit,tr));
 ck("PASS source/type gate",qr.status==="PASS"&&qr.usable_fresh_object===true&&sr.status==="PASS"&&sr.exit_code===0&&sr.adoptable_object===true&&tr.status==="PASS"&&tr.exit_code===0);

 ck("exact source/object/driver",eq(sr.source,p.source)&&eq(sr.candidate_object,p.object)&&eq(tr.source,p.driver));
 ck("type count/limits",tr.public_type_count===10&&tr.structure_field_count===0&&eq(sr.limits,m.limits)&&eq(tr.limits,m.limits));
 ck("audit entry",eq(te.source,p.driver)&&eq(te.command,tr.command)&&eq(te.limits,m.limits)&&te.automatic_retry_allowed===false);
 ck("no original provider replay",tr.accepted_provider_source_invocations===0&&tr.original_subject_proof_recompilations===0&&sr.historical_object_reused===false);
 for(const [label,r]of [["source",sr],["type",tr]])for(const stream of ["stdout","stderr"]){const h=H.textPin(e[label+"_"+stream].raw);ck(label+" "+stream+" receipt",h.bytes===r[stream].bytes&&h.sha256===r[stream].sha256);if(r[stream].git_blob)ck(label+" "+stream+" Git",h.git_blob===r[stream].git_blob);}
 const imports=s=>[...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);ck("source imports",eq(imports(I.source),p.imports));ck("driver imports",eq(imports(I.driver),[p.module]));
 ck("source/driver exact pins",pin(I.source,p.source)&&pin(I.driver,p.driver));
 ck("only admitted cache object",eq(c.verified_new_guard_objects,[{module:p.module,fresh:{source:p.source,object:p.object,index:0,origin:"ORIGINAL_GUARD25_SOURCE_BUILD"}}]));
 ck("added exact retained object",p.retained_path==="saved_guard25/CarrySwitchRunPairing.olean"&&p.cloud_bytes==="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION"&&eq(m.adopted_guard25_retention,{path:p.retained_path,pin:p.object}));
 ck("39 exact object bytes",d.counts.combined_objects===39&&d.counts.combined_object_bytes===b.restored_original_cache.reduce((n,r)=>n+r.object.bytes,0)+p.object.bytes);
 ck("38-only omission",d.counts.omitted_parent_payloads===38&&d.counts.omitted_parent_payload_bytes===20377817);
 ck("new object fully emitted count",d.counts.fully_emitted_saved_object_bytes===p.object.bytes&&d.counts.combined_saved_payload_bytes===20377817+p.object.bytes);
 ck("exclusive immutable writes",I.helper.includes('with path.open("xb")')&&I.helper.includes("os.fsync(stream.fileno())")&&I.helper.includes("path.chmod(0o444)"));
 ck("emit before ready",I.helper.indexOf("emit_cloud_files(retained.parent)")<I.helper.indexOf('ready[p["module"]]='));
 ck("never omit extra saved object",I.helper.includes('p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES'));
 ck("no process or archive operation",!/\b(Popen|subprocess|urlopen|tarfile|zipfile|download)\b/.test(I.helper));
 ck("final exact result",I.helper.includes('"P196_GUARD26_ADOPTED_GUARD25_COPY_RESULT_V1"')&&I.helper.includes('"new_source_provider_or_type_invocations":0'));

 for(const label of ["source","type"]){const txt=e[label+"_stdout"].raw+e[label+"_stderr"].raw,rows=[...txt.matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g)].map(x=>({declaration:x[1],axioms:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));ck(label+" exact six ordered audits",eq(rows.map(x=>x.declaration),p.ordered_audits));ck(label+" allowed-only axiom names",rows.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));ck(label+" whole original printed record",eq(rows,j(label+"_receipt").printed_axioms));}

 return {schema:"P196_GUARD26_SAVED39_COMPONENT_DISTINCT_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}

function verifyTextInverse(inv,H,label){
 const checks=[],ck=(name,pass)=>checks.push({name:label+" "+name,pass:!!pass}),pin=(s,p)=>{const h=H.textPin(s);return h.git_blob===p.git_blob&&h.bytes===p.bytes&&h.sha256===p.sha256;};
 let s=inv.previous.text;ck("previous whole identity",pin(s,inv.previous));ck("current whole identity",pin(inv.current.text,inv.current));
 for(let i=0;i<inv.operations.length;i++){const o=inv.operations[i];ck("forward region "+i,s.slice(o.offset_utf16,o.offset_utf16+o.before.length)===o.before);s=s.slice(0,o.offset_utf16)+o.after+s.slice(o.offset_utf16+o.before.length);}
 ck("whole forward exact",s===inv.current.text);for(let i=inv.operations.length-1;i>=0;i--){const o=inv.operations[i];ck("reverse region "+i,s.slice(o.offset_utf16,o.offset_utf16+o.after.length)===o.after);s=s.slice(0,o.offset_utf16)+o.before+s.slice(o.offset_utf16+o.after.length);}
 ck("whole reverse exact",s===inv.previous.text);return checks;
}

function verifyDataInverse(pair,beforeRaw,afterRaw,H){
 const checks=[],ck=(n,v)=>checks.push({name:pair.component+" "+n,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),get=(v,p)=>p.reduce((x,k)=>x[k],v),hash=(s,p)=>{const h=H.textPin(s);return h.git_blob===p.git_blob&&h.bytes===p.bytes&&h.sha256===p.sha256;};let root=JSON.parse(beforeRaw);
 ck("old serialized identity",hash(beforeRaw,pair.before));ck("current serialized identity",hash(afterRaw,pair.after));
 function assign(path,value){if(!path.length){root=value;return;}get(root,path.slice(0,-1))[path.at(-1)]=value;}
 function apply(o,reverse,i){
  const pre=reverse?o.after:o.before,post=reverse?o.before:o.after,n=(reverse?"reverse":"forward")+" "+i+" "+o.op;
  if(o.op==="replace"){ck(n,eq(get(root,o.path),pre));assign(o.path,post);}
  else if(o.op==="splice"){const a=get(root,o.path);ck(n,Array.isArray(a)&&eq(a.slice(o.index,o.index+pre.length),pre));a.splice(o.index,pre.length,...post);}
  else if(o.op==="order"){const a=get(root,o.path);ck(n,eq(Object.keys(a),pre));assign(o.path,Object.fromEntries(post.map(k=>[k,a[k]])));}
  else {const parent=get(root,o.path.slice(0,-1)),key=o.path.at(-1),entries=Object.entries(parent),remove=(o.op==="remove")!==reverse; if(remove){ck(n,entries[o.index]?.[0]===key&&eq(parent[key],o.value));entries.splice(o.index,1);}else{ck(n,!Object.prototype.hasOwnProperty.call(parent,key));entries.splice(o.index,0,[key,o.value]);}assign(o.path.slice(0,-1),Object.fromEntries(entries));}
 }
 pair.operations.forEach((o,i)=>apply(o,false,i));ck("whole forward bytes",JSON.stringify(root,null,2)+"\n"===afterRaw);
 for(let i=pair.operations.length-1;i>=0;i--)apply(pair.operations[i],true,i);
 ck("whole reverse bytes",JSON.stringify(root,null,2)+"\n"===beforeRaw);return checks;
}

function verifyGuard26Controls(I,H){
 const checks=[],ck=(n,v)=>checks.push({name:n,pass:!!v}),eq=(a,b)=>H.canonical(a)===H.canonical(b),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),pin=(s,p)=>eq(H.textPin(s),p3(p)),m=I.m,a=I.a,s=I.s,ctl=I.controller,old=I.parent,inter=I.inter;
 const fn=(text,name)=>{const re=new RegExp("^(?:def|class) "+name+"(?:\\(|:)","m");const q=re.exec(text);if(!q)return null;const tail=text.slice(q.index),end=/\n(?=def |class |if __name__)/.exec(tail);return end?tail.slice(0,end.index+1):tail;};
 for(const n of inter.immutable_functions)ck("literal inherited function "+n,fn(ctl,n)!==null&&fn(ctl,n)===fn(old,n));
 ck("literal SafeRedirect class",fn(ctl,"SafeRedirect")===fn(old,"SafeRedirect"));
 ck("literal failure tail",ctl.slice(ctl.indexOf('if __name__=="__main__":'))===old.slice(old.indexOf('if __name__=="__main__":')));
 ck("current validator exact embedded",ctl.includes(I.validate));ck("current main exact embedded",ctl.endsWith(I.main));ck("current finalizer exact embedded",ctl.includes(I.finalizer));
 ck("old38 exact embedded",ctl.includes(I.saved38));ck("new adopted25 exact embedded",ctl.includes(I.saved25));
 ck("fixed current controller pin",pin(ctl,inter.primary.controller));
 ck("fixed authority pin",pin(I.aRaw,inter.primary.authority));ck("fixed manifest pin",pin(I.mRaw,inter.primary.manifest));ck("fixed selection pin",pin(I.sRaw,inter.primary.selection));
 ck("disabled author status",a.execution_authorized===false&&a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&ctl.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"'));
 ck("fixed task",m.task===a.task&&m.task===inter.task);
 ck("manifest/selection equality",eq(Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k)))));
 const shared=["selection","counts","limits","runtime","prior_descriptor","saved_carrier_catalog","restoration_helper","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard25_retention","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","checkpoint_root","activation_path","global_qualification_policy","owner_freeze"];
 for(const k of shared)ck("authority literal "+k,eq(m[k],a[k]));
 ck("same official runtime",eq(m.runtime,I.oldManifest.runtime));ck("same1200s6GiB1job limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1})&&eq(m.limits,I.oldManifest.limits));
 ck("literal original23 provider anchor",eq(m.guard23_snapshot,I.oldManifest.guard23_snapshot)&&eq(m.prior_descriptor,I.oldManifest.prior_descriptor)&&eq(m.saved_carrier_catalog,I.oldManifest.saved_carrier_catalog)&&eq(m.restoration_helper,I.oldManifest.restoration_helper));
 ck("literal original24 consumption",eq(m.guard24_consumption_snapshot,I.oldManifest.guard24_consumption_snapshot));
 ck("six fixed source ids",m.build_order.length===6&&eq(m.build_order.map(t=>t.source.git_blob),a.source_ids)&&eq(a.source_ids,a.new_guard_source_ids));
 ck("new counts",m.counts.new_guard_sources===6&&m.counts.source_bytes===76964&&m.counts.new_public_types===78&&m.counts.total_source_ordered_axioms===31&&m.counts.driver_bytes===28990);
 ck("restored counts",m.counts.restored_qualified_objects===39&&m.counts.native_qualified_objects===14&&m.counts.external_original_objects===25&&m.counts.restored_object_bytes===30611144&&m.counts.saved_git_payload_bytes===21311521);
 for(const k of ["new_external_archive_acquisitions","root361_new_full_public_type_credit","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes"])ck("current zero "+k,a[k]===0);
 ck("no retry/checker/rebuild",a.automatic_retry_allowed===false&&a.separate_official_object_checker===false&&a.dependency_cache_rebuild_authorized===false&&a.dependency_cache_source_ids.length===0);
 ck("copy before source loop",I.main.indexOf("restore_saved38")<I.main.indexOf("restore_adopted_guard25")&&I.main.indexOf("restore_adopted_guard25")<I.main.indexOf("for index,target"));
 const loop=t=>t.slice(t.indexOf("    for index,target"),t.indexOf("    dependency_calls="));
 ck("literal source/type admission loop",loop(I.main).replaceAll("ORIGINAL_GUARD26_SOURCE_BUILD","ORIGINAL_GUARD25_SOURCE_BUILD")===loop(I.oldMain));
 ck("extra object outside omission",I.finalizer.includes('spec["path"] not in PRIOR_CARRIER_ALLOWLIST')&&I.finalizer.includes('spec["path"] not in OMITTED_PRIOR_CLOUD_FILES'));
 ck("complete inventory requires added copy",I.finalizer.includes('and adopted["complete"]')&&I.finalizer.includes('"copy_result":result_pin'));

 const T=I.types,B=I.bundle,G=I.graph,imports=x=>[...x.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),audits=x=>[...x.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 ck("six complete source and driver bundle",B.rows.length===6&&B.source_bytes===76964&&B.driver_bytes===28990);
 ck("78 complete type rows",T.rows.length===78&&T.modules.length===6&&T.counts.public_types===78&&T.counts.ordered_audits===31);
 for(let i=0;i<6;i++){
  const t=m.build_order[i],r=B.rows[i],pr=I.projections[i],dr=t.public_type_audit,cs=T.rows.filter(c=>c.source_index===i),tm=T.modules[i],k=t.module+" ";
  ck(k+"literal full source",r.full_source===I.raws[t.source.git_blob]&&pin(r.full_source,t.source));
  ck(k+"literal full driver",r.full_driver===I.raws[dr.source.git_blob]&&pin(r.full_driver,dr.source));
  ck(k+"source imports/options",eq(imports(r.full_source),t.imports)&&eq(r.full_source.split("\n").filter(x=>x.startsWith("set_option ")),t.options));
  ck(k+"source audits",eq(audits(r.full_source),t.literal_ordered_audits)&&t.audits.length===t.literal_ordered_audits.length&&t.literal_ordered_audits.every((x,j)=>x===t.audits[j]||x===t.audits[j].replace(t.audit_namespace+".","")));
  ck(k+"driver audits",eq(audits(r.full_driver),dr.literal_ordered_audits)&&eq(dr.audits,t.audits)&&dr.literal_ordered_audits.every((x,j)=>x===dr.audits[j]||x===dr.audits[j].replace(t.audit_namespace+".","")));
  ck(k+"source current peer",eq(p3(pr.api_source),t.source)&&eq(p3(pr.peer_source),t.source)&&pr.peer_status===t.source_authority_binding.peer_status);
  ck(k+"driver current peer",eq(p3(pr.api_driver),dr.source)&&eq(p3(pr.peer_driver),dr.source)&&pr.driver_peer_status===t.driver_authority.peer_status);
  ck(k+"driver full API text",pr.driver_text===null||pr.driver_text===r.full_driver);
  ck(k+"driver imports and count",eq(imports(r.full_driver),[t.module])&&[...r.full_driver.matchAll(/^example\b/gm)].length===t.public_type_count);
  ck(k+"no prohibited source/driver text",![r.full_source,r.full_driver].some(x=>/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(x)));
  const ds=pr.declarations.filter(x=>t.type_authority.public_predicate==="NOT_PRIVATE"?!x.private:x.visibility==="public");
  ck(k+"every public declaration",ds.length===t.public_type_count&&cs.length===ds.length);
  ck(k+"type module identity",tm.module===t.module&&tm.source_index===i&&eq(tm.source,t.source)&&eq(tm.driver,dr.source)&&eq(tm.api,t.author_api)&&eq(tm.type_api,t.driver_authority.api));
  ck(k+"type module exact audit names",eq(tm.source_literal_audits,t.literal_ordered_audits)&&eq(tm.driver_literal_audits,dr.literal_ordered_audits)&&eq(tm.ordered_qualified_audits,t.audits));
  for(let j=0;j<cs.length;j++){
   const c=cs[j],decl=ds[j],p=pr.contracts[j],typed=p.type_contract,n=k+"type"+j+" ";
   ck(n+"exact declaration locator",eq(p.source_declaration,decl));
   ck(n+"complete declaration",decl[c.source_declaration_text_key]===c.complete_source_declaration&&r.full_source.includes(c.complete_source_declaration));
   ck(n+"complete header span",r.full_source.slice(c.source_header_start_utf16,c.source_header_end_utf16)===c.complete_source_header&&c.complete_source_declaration.startsWith(c.complete_source_header));
   ck(n+"complete type from API",(typed.full_type??typed.complete_type)===c.complete_source_type&&typed[c.type_header_key]===c.complete_source_header);
   ck(n+"complete example span",r.full_driver.slice(c.driver_example_start_utf16,c.driver_example_end_utf16)===c.complete_imported_example);
   ck(n+"typed name",Object.prototype.hasOwnProperty.call(typed,"name")&&(typed.qualified_name??typed.name)===c.qualified_name&&c.complete_imported_example.includes(c.qualified_name));
   ck(n+"source driver API identities",eq(c.source,t.source)&&eq(c.driver,dr.source)&&eq(c.api,t.author_api)&&eq(c.type_api,t.driver_authority.api)&&c.type_index===j);
   ck(n+"header example hashes",pin(c.complete_source_header,c.source_header_identity)&&pin(c.complete_imported_example,c.imported_example_identity));
   const expected=typed.imported_example??typed.complete_imported_example??("example :\n  ("+(typed.full_type??typed.complete_type).replaceAll("\n","\n   ")+") :=\n  @"+c.qualified_name);
   ck(n+"complete exact expected example",expected===c.complete_imported_example);
  }
 }

 const d=I.oldDescriptor,cat=I.catalogue,ap=I.saved25Descriptor.provider,exp=cat.rows.map(r=>({...Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,r[k]])),transport_kind:"SAVED_GIT_PROVIDER"})).concat([{...Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,ap[k]])),transport_kind:"ADOPTED_GUARD25_RAW_GIT_PROVIDER"}]);
 ck("exact39 provider graph",eq(G.providers,exp));ck("exact six selected graph",eq(G.selected,m.build_order.map(t=>Object.fromEntries(["index","module","source","imports"].map(k=>[k,t[k]])))));
 ck("exact45 graph counts",eq(G.counts,{providers:39,native:14,external:25,saved_git_providers:39,first_carrier_providers:0,selected:6,modules:45,missing:0,cycles:0,unnecessary:0}));
 const seen=new Set(["Std","Lean"]),pm=new Map(d.saved_git_providers.map(r=>[r.module,r]));
 for(const p of G.providers){ck(p.module+" topological provider",!seen.has(p.module)&&p.imports.every(n=>seen.has(n)));const own=p.transport_kind==="SAVED_GIT_PROVIDER"?pm.get(p.module):ap;ck(p.module+" exact qualified source/object/imports",own&&["module","source","object","imports"].every(k=>eq(p[k],own[k])));seen.add(p.module);}
 for(const t of m.build_order){ck(t.module+" topological source",!seen.has(t.module)&&t.imports.every(n=>seen.has(n)));seen.add(t.module);}
 const all=new Map([...G.providers,...G.selected].map(r=>[r.module,r])),reached=new Set();function visit(n){if(["Std","Lean"].includes(n)||reached.has(n))return;reached.add(n);if(all.has(n))for(const x of all.get(n).imports)visit(x);}
 for(const t of m.build_order)visit(t.module);ck("exact necessary45 cone",reached.size===45&&[...reached].every(x=>all.has(x))&&all.size===45);
 ck("graph module order",eq(G.module_order,[...G.providers,...G.selected].map(x=>x.module)));
 const ctx=I.context,prev=I.previousContext,ad=I.adoption,b=I.batch,members=new Map(I.inventory.files.map(x=>[x.path,x.pin]));
 ck("exact complete prior932 pin",pin(I.previousContextRaw,ctx.prior_context)&&prev.count===932&&prev.excluded_source_ids.length===932);
 ck("exact934 exclusion extension",ctx.count===934&&new Set(ctx.excluded_source_ids).size===934&&eq(ctx.excluded_source_ids,[...prev.excluded_source_ids,...ctx.entered_guard25.map(x=>x.source.git_blob)]));
 ck("two actual25 entries only",eq(ctx.entered_guard25,ad.consumed)&&eq(ctx.entered_guard25.map(x=>x.index),[0,1]));
 ck("five unchanged blocked identities",eq(ctx.guard25_uninvoked,ad.uninvoked)&&ctx.guard25_uninvoked.length===5);
 ck("current six no reentry",m.build_order.every(t=>!ctx.excluded_source_ids.includes(t.source.git_blob)));
 for(const r of ctx.entered_guard25){const c=I.markers[r.index],st=I.starts[r.index],f="source_"+r.index;
 ck(f+" marker inventory",eq(members.get(f+"/SOURCE_CONSUMED.json"),r.marker));ck(f+" entered identity",eq(p3(c.target.source),r.source)&&eq(p3(st.source),r.source)&&c.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&c.reentry_allowed===false&&r.reentry_allowed===false);
 ck(f+" original process",st.new_guard_source_compiler_invocations===1&&st.dependency_cache_compiler_invocations===0&&st.module===r.module);}
 for(const r of ctx.guard25_uninvoked){const x=I.uninvoked[r.index],f="source_"+r.index;
 ck(f+" blocked evidence",eq(members.get(f+"/UNINVOKED.json"),r.evidence.uninvoked)&&eq(x,b.uninvoked.find(y=>y.index===r.index)));ck(f+" no entry",x.status==="EXPLICIT_UNINVOKED"&&x.compiler_invocations===0&&x.blocked_imports.length>0&&!members.has(f+"/SOURCE_CONSUMED.json")&&!members.has(f+"/PROCESS_STARTED.json"));ck(f+" eligible exact selected source",eq(r.source,m.build_order[r.index-1].source)&&!ctx.excluded_source_ids.includes(r.source.git_blob));}
 ck("full six source/type totals",m.build_order.reduce((n,t)=>n+t.source.bytes,0)===76964&&m.build_order.reduce((n,t)=>n+t.public_type_count,0)===78&&m.build_order.reduce((n,t)=>n+t.audits.length,0)===31);
 return{schema:"P196_GUARD26_DISTINCT_WHOLE_CONTROL_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
