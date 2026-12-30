function(I){
 const C=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(name,pass,evidence)=>C.push({name,pass:!!pass,evidence});
 const m=I.m,s=I.s,old=I.os,A=I.A;
 const missing=Object.keys(I.C.accepted).filter(k=>I.C.accepted[k].object_bytes===null);
 ok("original_failed_before_native",I.failure.native_driver_invocations===0&&I.failure.observed_native_stage_count===0,I.failure.status);
 ok("exact_six_original_nulls",missing.length===6&&eq([...missing].sort(),Object.keys(m.recovered_object_sizes).sort()),missing);
 let preflight=true;const six=[];
 for(const p of s.providers){
  const row=I.C.accepted[p.module],oldp=old.providers.find(x=>x.module===p.module);
  if(!row||!oldp){preflight=false;continue;}
  for(const k of ["source","object"]){
   let n=row[k+"_bytes"];
   if(k==="object"&&n===null){
    const a=A.accepted_modules[p.module],t=a?.object_transport_binding,r=p.object_route;
    const v=a&&r.kind==="cache"&&r.encoding==="gzip-base64"&&a.source_git_blob===p.source.git_blob&&a.source_sha256===p.source.sha256&&a.source_bytes===p.source.bytes&&a.source===p.source_path&&a.object===p.object_path&&a.object_sha256===p.object.sha256&&t.kind==="gzip-base64-git-blob"&&t.git_blob===r.identity.git_blob&&t.transport_sha256===r.identity.sha256&&t.transport_bytes===r.identity.bytes&&t.sha256===p.object.sha256&&t.bytes===a.object_bytes&&a.object_bytes===m.recovered_object_sizes[p.module]&&oldp.object.bytes===null&&eq(p.historical_object_identity,oldp.object)&&eq(p.effective_object_size_authority,{git_blob:m.object_size_authority.git_blob,selector:["accepted_modules",p.module,"object_bytes"]});
    n=a?.object_bytes;preflight=preflight&&v;six.push({module:p.module,bytes:n,pass:!!v});
   }
   if(!Number.isInteger(n)||n<=0||p[k].bytes!==n||p[k].sha256!==row[k+"_sha256"])preflight=false;
  }
 }
 ok("all465_complete_effective_preflight",preflight,"Metadata simulation only; no controller execution.");
 ok("six_exact_authority_and_null_bindings",six.length===6&&six.every(x=>x.pass),six);
 const revS=JSON.parse(JSON.stringify(s));for(const p of revS.providers)if(missing.includes(p.module)){p.object.bytes=null;delete p.historical_object_identity;delete p.effective_object_size_authority;}revS.counts.object_bytes=old.counts.object_bytes;
 ok("restoration_delta_exact_inverse",eq(revS,old),"Six effective bytes, six explicit original-null bindings, six authority selectors, one total.");
 ok("all465_source_hash_import_route_identities_retained",s.providers.every((p,i)=>{const q=old.providers[i];return p.module===q.module&&eq(p.source,q.source)&&eq(p.imports,q.imports)&&eq(p.source_route,q.source_route)&&eq(p.object_route,q.object_route)&&p.source_path===q.source_path&&p.object_path===q.object_path&&p.object.sha256===q.object.sha256;}),465);
 ok("459_known_sizes_unchanged",s.providers.filter(p=>!missing.includes(p.module)).every(p=>p.object.bytes===old.providers.find(q=>q.module===p.module).object.bytes),459);
 ok("complete_size_sum",s.providers.reduce((n,p)=>n+p.object.bytes,0)===158416104&&s.counts.object_bytes===158416104&&m.scope.object_bytes===158416104,{old_subtotal:156551672,recovered:1864432});
 for(const k of ["original_plan638","original_plan","original_closure","original_closure461","original_driver","routes","original_routing_packet","records","limits","runtime","runtime_pins","checker","donor","accepted_axioms","toolchain","ownership"])ok("literal_"+k,eq(m[k],I.om[k]),"Unchanged");
 let f=I.or;for(const p of I.rp){if(f.split(p.before).length!==2){f="BAD";break;}f=f.replace(p.before,p.after);}
 let r=I.r;for(const p of [...I.rp].reverse()){if(r.split(p.after).length!==2){r="BAD";break;}r=r.replace(p.after,p.before);}
 ok("seven_runner_patches_exact_inverse",I.rp.length===7&&f===I.r&&r===I.or,I.rp.map(p=>p.label));
 const anchor='        spec = M["donor"]';ok("entire_restoration_native_finally_suffix_literal",I.r.slice(I.r.indexOf(anchor))===I.or.slice(I.or.indexOf(anchor)),"Archive decoding, original driver invocation, protected inputs and final checks unchanged.");
 const part=(r,a,b)=>r.slice(r.indexOf(a),r.indexOf(b));
 ok("identity_gate_literal",part(I.r,"def require_identity(","def write_json(")===part(I.or,"def require_identity(","def write_json("),"No nullable identity bypass.");
 ok("early_fail_closed_complete_sizes",I.r.indexOf("if type(expected_bytes) is not int")<I.r.indexOf(anchor)&&I.r.includes("expected_bytes <= 0")&&I.r.includes("len(missing_sizes) != 6"),"Before donor/archive restoration.");
 const required=[],push=(p,l)=>required.push({bytes:p.bytes,git_blob:p.git_blob||p.blob,sha256:p.sha256,labels:[l],path:(p.git_blob||p.blob)+".blob"});
 for(const t of m.records){push(t.source,"new-source:"+t.module);push(t.audit,"new-audit:"+t.module);}
 for(const p of s.providers){if(p.source_route.kind==="cache")push(p.source_route.identity,"accepted-source:"+p.module);if(p.object_route.kind==="cache")push(p.object_route.identity,"accepted-object-transport:"+p.module);}
 for(const a of s.archives){push(a.original_parts_manifest,"archive-manifest:"+a.key);for(const p of a.parts)push(p.identity,"archive-part:"+a.key+":"+p.index);}
 for(const k of ["original_plan638","original_plan","original_closure461","original_closure","original_driver","restoration","routes","original_routing_packet"])push(m[k],"metadata:"+k);
 push(m.donor.original_result,"metadata:original-main64-result");push(m.object_size_authority,"metadata:object_size_authority");
 ok("exact767_cache_constructor",eq(I.cache,{schema:"p196.d13-hosted-four-byte-cache.v1",entries:required})&&new Set(required.map(p=>p.git_blob)).size===767,required.length);
 const removed=I.oc.entries.filter(x=>!I.cache.entries.some(y=>eq(x,y))),added=I.cache.entries.filter(x=>!I.oc.entries.some(y=>eq(x,y)));
 ok("765_cache_entries_literal",removed.length===1&&removed[0].labels[0]==="metadata:restoration"&&added.length===2&&added.some(x=>x.labels[0]==="metadata:restoration")&&added.some(x=>x.labels[0]==="metadata:object_size_authority"),{unchanged:765,removed:removed.map(x=>x.git_blob),added:added.map(x=>x.git_blob)});
 let w=I.ow;for(const p of I.wp)w=w.replace(p.before,p.after);let wr=I.w;for(const p of [...I.wp].reverse())wr=wr.replace(p.after,p.before);
 ok("three_workflow_hashes_exact_inverse",I.wp.length===3&&w===I.w&&wr===I.ow,"Permissions/authentication/paths/300-minute envelope unchanged.");
 ok("cache_totals",m.input_cache.expected_entries===767&&m.input_cache.expected_labels===767&&m.input_cache.total_bytes===I.cache.entries.reduce((n,p)=>n+p.bytes,0),m.input_cache.total_bytes);
 ok("unchanged_four_seven_twelve_target_scope",m.records.length===4&&m.records.reduce((n,p)=>n+p.endpoints.length,0)===7&&m.scope.native_gates===12,"No accepted provider selected.");
 ok("original_failure_bound",m.prior_setup_failure.result.git_blob==="1917bbb7b7bd180f085ed69d93fb890c4ed90bc9"&&m.prior_setup_failure.native_driver_invocations===0&&m.prior_setup_failure.native_stages===0,"Original null failure remains preserved.");
 return {schema:"p196.d13-size-recovery-first-comparison.v1",status:C.every(x=>x.pass)?"PASS":"FAIL",passed:C.filter(x=>x.pass).length,total:C.length,checks:C,native_calls:0,parser_calls:0,raw_object_decodes:0,raw_archive_downloads:0,ref_mutations:0};
}
