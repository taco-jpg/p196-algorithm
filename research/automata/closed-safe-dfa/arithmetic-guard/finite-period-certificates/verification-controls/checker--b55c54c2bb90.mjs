/* Pure result observer. No network, compiler, controller, subprocess, ref or ledger action. readMember reads already recovered original bytes only. */
function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(a===null||b===null||typeof a!==typeof b)return false;if(typeof a!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>equal(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return equal(ak,bk)&&ak.every(k=>equal(a[k],b[k]));}

function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return"["+v.map(canonical).join(",")+"]";return"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}

function bytesPin(a){if(!(a instanceof Uint8Array))throw Error("Expected original Uint8Array");const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return{git_blob:sha1(b),bytes:a.length,sha256:sha256(a)};}
function decodeUtf8Strict(a){const out=[];for(let i=0;i<a.length;){const x=a[i++];let n,c,min;if(x<128){out.push(String.fromCharCode(x));continue;}if(x>=194&&x<=223){n=1;c=x&31;min=128;}else if(x>=224&&x<=239){n=2;c=x&15;min=2048;}else if(x>=240&&x<=244){n=3;c=x&7;min=65536;}else throw Error("UTF8 lead");if(i+n>a.length)throw Error("UTF8 truncated");for(let j=0;j<n;j++){const y=a[i++];if((y&192)!==128)throw Error("UTF8 continuation");c=(c<<6)|(y&63);}if(c<min||c>1114111||(c>=55296&&c<=57343))throw Error("UTF8 scalar");out.push(String.fromCodePoint(c));}return out.join("");}

function reviewGuard38(I) {
 const rows=[],C=(name,ok,detail=null)=>rows.push({name,pass:!!ok,...(detail===null?{}:{detail})});
 const eq=(a,b)=>canonical(a)===canonical(b);
 const same=(name,a,b)=>C(name,eq(a,b));
 const at=(o,p)=>Array.isArray(p)?p.reduce((v,k)=>v==null?undefined:v[k],o):undefined;
 const clean=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const raw=k=>{const p=I.refs[k];if(!p||!(p.git_blob in I.texts))throw Error("Missing text role "+k);return I.texts[p.git_blob];};
 const J=k=>JSON.parse(raw(k)),pin=(name,s,p)=>same(name,textPin(s),clean(p));
 const imports=s=>Array.from(s.matchAll(/^import\s+([^\n]+)$/gm)).flatMap(m=>m[1].trim().split(/\s+/));
 const audits=s=>Array.from(s.matchAll(/^#print axioms\s+(\S+)/gm)).map(m=>m[1]);
 const fn=(s,n)=>{const x=new RegExp("^def "+n+"\\(","m").exec(s);if(!x)throw Error("Missing function "+n);const e=s.indexOf("\ndef ",x.index+1);return s.slice(x.index,e<0?s.length:e).trimEnd()+"\n";};
 const run=(scope,f)=>{try{f()}catch(e){C(scope+".reviewer_projection_exception",false,String(e));}};
 const m=J("manifest"),s=J("selection"),a=J("authority"),d=J("copy77_descriptor"),ad=J("actual37_adoption"),cu=J("actual37_custody"),inv=J("actual37_inventory"),ba=J("actual37_batch"),ca=J("actual37_cache"),pool=J("actual77"),cx=J("current_consumption_context"),oldcx=J("prior962"),pm=J("historical_original37_manifest");
 const ctl=raw("controller"),pctl=raw("parent_controller"),wf=raw("workflow"),helper=raw("copy77_helper"),v=fn(ctl,"validate_inputs"),main=fn(ctl,"main"),finalizer=fn(ctl,"finalize_prior_cloud_inventory");

 run("pins",()=>{for(const [k,p] of Object.entries(I.refs))pin("whole_text."+k,raw(k),p);});
 run("code_inverse",()=>{
  const z=J("controller_inverse");same("controller_inverse.parent",z.before,I.refs.parent_controller);same("controller_inverse.current",z.after,I.refs.controller);C("controller_inverse.six_regions",z.regions.length===6);
  let f=pctl,b=ctl;
  for(const [i,r] of z.regions.entries()){same("inverse."+i+".old_slice",pctl.slice(r.before_start_utf16,r.before_end_utf16),r.before);same("inverse."+i+".new_slice",ctl.slice(r.after_start_utf16,r.after_end_utf16),r.after);}
  for(const r of [...z.regions].sort((a,b)=>b.before_start_utf16-a.before_start_utf16))f=f.slice(0,r.before_start_utf16)+r.after+f.slice(r.before_end_utf16);
  for(const r of [...z.regions].sort((a,b)=>b.after_start_utf16-a.after_start_utf16))b=b.slice(0,r.after_start_utf16)+r.before+b.slice(r.after_end_utf16);
  same("whole_controller_forward",f,ctl);same("whole_controller_reverse",b,pctl);
  const changed=new Set(["activation_guard","validate_inputs","finalize_prior_cloud_inventory","main"]),names=Array.from(pctl.matchAll(/^def (\w+)\(/gm)).map(m=>m[1]);
  for(const n of names)if(!changed.has(n))same("literal_inherited_function."+n,fn(pctl,n),fn(ctl,n));
  same("activation_guard_only_current_temp",fn(ctl,"activation_guard"),fn(pctl,"activation_guard").replaceAll("original-guard37-ACTIVATE.json","original-guard38-ACTIVATE.json"));
  C("new_helper_entire_exact",ctl.includes(helper.trimEnd()));
  const oldmain=fn(pctl,"main"),currentmark='    for index,target in enumerate(m["build_order"]):',oldmark=oldmain.indexOf(currentmark),newmark=main.indexOf(currentmark);
  C("source_loop_marks_present",oldmark>=0&&newmark>=0);
  if(oldmark>=0&&newmark>=0){let old=oldmain.slice(oldmark,oldmain.indexOf("    dependency_calls=",oldmark)),now=main.slice(newmark,main.indexOf("    dependency_calls=",newmark));same("source_type_disposition_loop_literal_except_origin",now,old.replaceAll("ORIGINAL_GUARD37_SOURCE_BUILD","ORIGINAL_GUARD38_SOURCE_BUILD"));}
  same("complete_exception_finally_tail_literal",ctl.slice(ctl.indexOf('\nif __name__')),pctl.slice(pctl.indexOf('\nif __name__')));
  const zf=J("workflow_inverse");pin("workflow_inverse.before_hash",zf.whole_before_utf8,zf.before);pin("workflow_inverse.after_hash",zf.whole_after_utf8,zf.after);same("workflow_inverse.before_text",zf.whole_before_utf8,raw("parent_workflow"));same("workflow_inverse.after_text",zf.whole_after_utf8,wf);
  C("temp38_writer",wf.includes('root/"original-guard38-ACTIVATE.json"'));C("temp38_reader",fn(ctl,"activation_guard").includes('"original-guard38-ACTIVATE.json"'));C("uppercase_stage_controller",fn(ctl,"activation_guard").includes('CONTROLLER.py'));
  C("workflow_exact_activation_push",wf.includes("paths:\n      - research/checkpoints/494839-original-guard38/ACTIVATE.json"));
  C("workflow_attempt_one",wf.includes("if: github.run_attempt == 1"));C("workflow_no_cancel",wf.includes("cancel-in-progress: false"));C("workflow_preserve_always",wf.includes("if: always()")&&wf.includes("if-no-files-found: error"));
  C("workflow_read_permissions",wf.includes("contents: read\n  actions: read")&&!wf.includes("contents: write"));C("bootstrap_whole_controller_pin",wf.includes(JSON.stringify(clean(I.refs.controller))));
  C("controller_manifest_pin",ctl.includes('MANIFEST_PIN='+JSON.stringify(clean(I.refs.manifest))));C("controller_authority_pin",ctl.includes('AUTHORITY_PIN='+JSON.stringify(clean(I.refs.authority))));
  C("disabled_controller",ctl.includes('PLAN_STATUS="DISABLED_UNTIL_ROOT_AUTHORITY"'));
 });
 run("data_inverses",()=>{
  for(const r of J("data_inverse").records){pin("data_inverse."+r.name+".before",r.whole_before_utf8,r.before);pin("data_inverse."+r.name+".after",r.whole_after_utf8,r.after);const role=r.name==="dependency_graph"?"current_dependency_bindings":r.name;same("data_inverse."+r.name+".current",r.whole_after_utf8,raw(role));}
  const z=J("copy77_inverse");pin("copy_inverse.before",z.whole_before_utf8,z.before);pin("copy_inverse.after",z.whole_after_utf8,z.after);same("copy_inverse.current",z.whole_after_utf8,helper);
 });

 run("scope_and_current_boundary",()=>{
  C("manifest_schema",m.schema==="P196_ORIGINAL_GUARD38_NATIVE_MANIFEST_V1");C("authority_schema",a.schema==="P196_ORIGINAL_GUARD_FRESH_CACHE_AUTHORITY_V1");C("authority_disabled",a.status==="DISABLED_UNTIL_ROOT_AUTHORITY"&&a.execution_authorized===false);
  same("authority_manifest",a.manifest,I.refs.manifest);same("authority_selection",a.selection,I.refs.selection);
  for(const k of JSON.parse(v.match(/shared=(\[[^\n]+\])/)[1]))same("shared_authority."+k,a[k],m[k]);
  for(const k of Object.keys(m).filter(k=>!["schema","selection"].includes(k)))same("selection_same."+k,s[k],m[k]);
  for(const k of JSON.parse(v.match(/inherited=(\[[^\n]+\])/)[1]))same("literal_old59_binding."+k,m[k],pm[k]);
  for(const [k,p] of Object.entries(d.parent_saved59.manifest_bindings)){same("descriptor_parent."+k,p,pm[k]);same("current_parent."+k,m[k],p);}
  C("ten_selected",m.build_order.length===10&&m.counts.new_guard_sources===10);same("source_type_vector",m.build_order.map(t=>t.public_type_count),[4,2,2,2,1,2,3,2,1,1]);same("audit_vector",m.build_order.map(t=>t.audits.length),[2,2,1,2,1,2,3,2,1,1]);
  same("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});same("literal_runtime",m.runtime,pm.runtime);
  C("provider_count",m.counts.restored_qualified_objects===77&&m.counts.native_qualified_objects===52&&m.counts.external_original_objects===25);
  C("provider_bytes",m.counts.restored_object_bytes===47937200&&m.counts.native_object_bytes===38043864&&m.counts.external_object_bytes===9893336&&m.counts.saved_git_payload_bytes===38637577);
  C("intake_totals",m.counts.source_bytes===86723&&m.counts.driver_bytes===36123&&m.counts.new_public_types===20&&m.counts.total_source_ordered_axioms===17);
  for(const k of ["dependency_cache_rebuild_authorized","automatic_retry_allowed","separate_official_object_checker"])C("disabled_permission."+k,a[k]===false);
  for(const k of ["new_external_archive_acquisitions","root361_new_full_public_type_credit","restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes"])C("zero_permission."+k,a[k]===0);
  same("authority_selected_sources",a.source_ids,m.build_order.map(x=>x.source.git_blob));same("authority_fresh_sources",a.new_guard_source_ids,a.source_ids);same("dependency_rebuild_ids_empty",a.dependency_cache_source_ids,[]);
  same("original37_manifest_pin",m.historical_original37_manifest,I.refs.historical_original37_manifest);
  same("current980_pin",m.current_consumption_context,I.refs.current_consumption_context);
  C("context_schema",cx.schema==="P196_CURRENT_CONSUMPTION_CONTEXT_AFTER_GUARD37_V1");C("context_status",cx.status==="CURRENT_AFTER_COMPLETE_ORIGINAL37_PARTITION");
  same("context_prior",cx.prior_context,I.refs.prior962);C("context_counts",cx.prior_count===962&&cx.count===980&&cx.entered_guard37_count===18&&cx.entered_guard37.length===18&&cx.guard37_uninvoked.length===0);
  same("context_actual_consumed",cx.entered_guard37,ad.consumed);same("context_exact_sorted_union",cx.excluded_source_ids,[...new Set([...oldcx.excluded_source_ids,...ad.consumed.map(x=>x.source.git_blob)])].sort());
  C("context_unique980",new Set(cx.excluded_source_ids).size===980);C("fresh_ten_not_consumed",m.build_order.every(t=>!cx.excluded_source_ids.includes(t.source.git_blob)));
  same("descriptor_current980",d.current_consumption_context,m.current_consumption_context);same("descriptor_actual77",d.current_actual77,I.refs.actual77);
  same("old35_snapshot_literal",m.guard35_pre_entry_snapshot,pm.guard35_pre_entry_snapshot);
  const zero=J("zero_entry35_closure");C("old35_has_no_partition",zero.source_result_partition_complete===false);C("old35_nineteen_unentered",zero.unentered_selected_sources.length===19);C("old35_no_admission_in_current_scope",m.guard35_pre_entry_snapshot.root_closure===undefined||eq(m.guard35_pre_entry_snapshot.root_closure,I.refs.zero_entry35_closure));
 });
 run("original37_authority",()=>{
  C("copy77_descriptor_schema",d.schema==="P196_GUARD38_ADOPTED_GUARD37_OBJECT_DESCRIPTOR_V1");C("copy77_descriptor_disabled",d.status==="DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS"&&d.adoption_bound===true);
  for(const [k,p] of Object.entries(d.authorities))same("descriptor_authority."+k,p,I.refs["actual37_"+k]);
  same("descriptor_complete_adoption",d.expected_original_adoption,ad);same("descriptor_complete_custody",d.expected_root_custody,cu);
  C("adoption_status",ad.schema==="P196_GUARD37_ROOT_ORIGINAL_PARTITION_ADOPTION_V1"&&ad.status==="VERIFIED_ORIGINAL_PARTITION_EIGHTEEN_SOURCE_AND_TYPE_ADMISSIONS");
  C("actual_observer_closed4294",ad.comparisons===4294&&ad.findings.length===0);
  C("actual_admission_partition",ad.source_and_type_admissions.length===18&&ad.consumed.length===18&&ad.rejected_sources.length===0&&ad.uninvoked.length===0);
  C("actual_provider_counts",ad.original_provider_count===59&&ad.provider_count_after_admission===77&&ad.new_original_object_bytes===9004424);
  C("actual_native_acquisitions_zero",ad.original_native_archive_acquisitions===0);C("historical_recovery_one_acquisition",ad.evidence_recovery_archive_acquisitions===1);
  C("authenticated_archive_custody",cu.schema==="P196_ROOT_ORIGINAL37_AUTHENTICATED_ARCHIVE_CUSTODY_V1"&&cu.status==="AUTHENTICATED_COMPLETE_ORIGINAL_BYTES");
  C("archive_no_log_no_replay",cu.original_log_acquired===false&&cu.artifact_download_requests===1&&cu.original_endpoint_reacquisitions===0&&cu.original_run_reexecutions===0&&cu.source_provider_type_reexecutions===0);
  same("custody_inventory",cu.inventory,I.refs.actual37_inventory);same("descriptor_archive",d.physical_evidence.archive,cu.archive);
  C("inventory_complete",inv.schema==="P196_ORIGINAL37_COMPLETE_ZIP_MEMBER_INVENTORY_V1"&&inv.status==="COMPLETE_EXACT_ORIGINAL_ARTIFACT_MEMBERS_PRESERVED");
  C("inventory_counts",inv.file_count===699&&inv.files.length===699&&inv.total_uncompressed_bytes===55270189&&inv.unique_blob_count===572&&inv.omissions.length===0);
  C("inventory_unique_safe_paths",new Set(inv.files.map(x=>x.path)).size===699&&inv.files.every(x=>!x.path.startsWith("/")&&!x.path.split("/").includes("..")));
  C("inventory_total_bytes",inv.files.reduce((n,x)=>n+x.pin.bytes,0)===55270189);C("inventory_unique_blobs",new Set(inv.files.map(x=>x.pin.git_blob)).size===572);
  same("descriptor_inventory",d.original_carrier_inventory,inv.files.find(x=>x.path==="CLOUD_CARRIER_INVENTORY.json").pin);same("descriptor_inventory_readback",d.original_carrier_inventory,I.refs.original37_carrier_inventory);same("descriptor_original_manifest",d.original_manifest,I.refs.historical_original37_manifest);same("descriptor_original_targets",d.original_targets,pm.build_order);
  C("original37_exact18processes",ba.source_compiler_invocations===18&&ba.new_guard_source_compiler_invocations===18&&ba.imported_type_audit_compiler_invocations===18&&ba.results.length===18&&ba.imported_type_audit_results.length===18&&ba.uninvoked.length===0);
  same("batch_cache59literal",ba.restored_original_cache,ca.restored_rows);C("old59count",ba.restored_original_cache.length===59&&ca.copied_dependency_count===59);
  C("old59objectbytes",ba.restored_original_cache.reduce((n,x)=>n+x.object.bytes,0)===38932776);
  for(const k of ["restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions","new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes"])C("original37_zero."+k,ba[k]===0&&ca[k]===0);
  same("batch_manifest",ba.manifest,I.refs.historical_original37_manifest);
  C("actual77count",pool.providers.length===77&&pool.counts.providers===77&&pool.counts.object_bytes===47937200);
  C("copy18_totals",d.providers.length===18&&d.counts.added_object_bytes===9004424&&d.counts.total_qualified_objects===77&&d.counts.total_object_bytes===47937200&&d.counts.original_full_public_types_retained===70&&d.counts.original_ordered_source_audits_retained===57&&d.counts.new_full_public_type_credit===0);
 });

 run("copy18_original_evidence",()=>{
  const members=new Map(inv.files.map(x=>[x.path,x.pin]));
  for(const k of ["batch","cache","runtime"]){const file={batch:"BATCH_RECEIPT.json",cache:"FRESH_CACHE_MANIFEST.json",runtime:"RUNTIME.json"}[k];same("original_member."+k,members.get("control_evidence/"+file),d.authorities[k]);}
  const rt=J("actual37_runtime");same("runtime_archive",rt.archive,m.runtime.archive);same("runtime_executable",rt.executable,m.runtime.executable);same("runtime_hydration",rt.hydration_receipt,m.runtime.hydration_pin);same("runtime_version",rt.version_from_original,m.runtime.version);C("runtime_no_probe",rt.version_probe_invocations===0);
  same("current37_snapshot",m.guard37_consumption_snapshot,d.authorities);
  for(const k of d.inherited_snapshot_fields){same("inherited_batch_snapshot."+k,ba[k],m[k]);same("inherited_cache_snapshot."+k,ca[k],m[k]);}
  same("retention_all18",m.adopted_guard37_retention,d.providers.map(p=>({path:p.retained_path,pin:p.object})));
  same("actual37_cache18",ca.verified_new_guard_objects,d.providers.map(p=>({module:p.module,fresh:{source:p.source,object:p.object,index:p.original_index,origin:"ORIGINAL_GUARD37_SOURCE_BUILD"}})));
  const ready=new Set(pool.providers.slice(0,59).map(p=>p.module));
  for(const [j,p] of d.providers.entries())run("restored37."+j,()=>{
    const n="restored37."+j+".",q=ad.source_and_type_admissions[j],t=pm.build_order[j];
    C(n+"indices",p.index===59+j&&p.original_index===j&&q.index===j);same(n+"module",p.module,t.module);same(n+"qualification_locator",p.qualification.path,["source_and_type_admissions",j]);same(n+"qualification_document",p.qualification.document,I.refs.actual37_adoption);
    pin(n+"whole_qualification_row_digest",canonical(q)+"\n",p.qualification.whole_row_digest);
    for(const k of ["module","source","object","driver"])same(n+"admission_"+k,q[k],p[k]);
    C(n+"actual_qualification",q.status===p.qualification.status&&q.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
    C(n+"scope_type_count",q.public_types===p.public_type_count&&p.public_type_count===t.public_type_count);
    same(n+"source_audit_order",q.ordered_source_audits,p.ordered_audits);same(n+"type_audit_order",q.ordered_type_audits,p.ordered_audits);same(n+"target_audit_order",t.audits,p.ordered_audits);
    same(n+"all_evidence_pins",q.evidence,p.evidence);same(n+"object_member",q.object_member,p.original_object_member);
    C(n+"copy_only_counters",p.qualification.new_public_type_credit===0&&p.archive_acquisitions===0);
    C(n+"exact_ordered_dependency_availability",!ready.has(p.module)&&p.imports.every(x=>["Std","Lean"].includes(x)||ready.has(x)));ready.add(p.module);
    for(const [k,ep] of Object.entries(p.evidence))same(n+"evidence_binding_"+k,ep,I.refs["restored37_"+j+"_"+k]);
    for(const e of p.original_members)same(n+"inventory_"+e.path,members.get(e.path),e.pin);
    C(n+"fourteen_original_members",p.original_members.length===14);
    const con=J("restored37_"+j+"_consumed"),st=J("restored37_"+j+"_started"),sr=J("restored37_"+j+"_source_receipt"),qr=J("restored37_"+j+"_qualified_receipt"),tr=J("restored37_"+j+"_type_receipt"),te=J("restored37_"+j+"_type_entry");
    same(n+"consumed_exact_target",con.target,t);C(n+"consumed_no_retry",con.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&con.reentry_allowed===false&&con.unknown_outcome_requires_preservation===true);
    same(n+"start_source",st.source,p.source);same(n+"start_module",st.module,p.module);C(n+"start_one",st.new_guard_source_compiler_invocations===1&&st.dependency_cache_compiler_invocations===0&&st.pid>0);
    same(n+"qualified_in_batch",qr,ba.results[j]);same(n+"qualified_original_receipt",qr.original,sr);same(n+"qualified_type_receipt",qr.imported_type_audit,tr);
    C(n+"qualified_pass",qr.status==="PASS"&&qr.usable_fresh_object===true);C(n+"source_pass",sr.schema==="P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"&&sr.status==="PASS"&&sr.exit_code===0&&sr.adoptable_object===true);
    same(n+"source_receipt_source",sr.source,p.source);same(n+"source_receipt_object",sr.candidate_object,p.object);same(n+"source_receipt_limits",sr.limits,m.limits);
    C(n+"original_once_no_provider_replay",sr.original_invocations===1&&sr.new_guard_source_compiler_invocations===1&&sr.dependency_cache_compiler_invocations===0&&sr.historical_object_reused===false);
    same(n+"type_receipt_batch",tr,ba.imported_type_audit_results[j]);same(n+"type_receipt_driver",tr.source,p.driver);C(n+"type_pass",tr.schema==="P196_ORIGINAL_GUARD_IMPORTED_PUBLIC_TYPE_AUDIT_V1"&&tr.status==="PASS"&&tr.exit_code===0&&tr.public_type_count===p.public_type_count&&tr.structure_field_count===0);
    same(n+"type_limits",tr.limits,m.limits);C(n+"type_no_reproof",tr.accepted_provider_source_invocations===0&&tr.original_subject_proof_recompilations===0&&tr.separate_official_object_checker===false);
    C(n+"type_entry_schema",te.schema==="P196_ORIGINAL_GUARD_IMPORT_TYPE_AUDIT_ENTRY_V1");same(n+"type_entry_driver",te.source,p.driver);same(n+"type_entry_command",te.command,tr.command);same(n+"type_entry_limits",te.limits,m.limits);C(n+"type_entry_no_retry",te.automatic_retry_allowed===false);
    const src=raw("restored37_source_"+j),drv=raw("restored37_driver_"+j);pin(n+"source_hash",src,p.source);pin(n+"driver_hash",drv,p.driver);same(n+"imports",imports(src),p.imports);same(n+"driver_import",imports(drv),[p.module]);same(n+"source_target",t.source,p.source);same(n+"driver_target",t.public_type_audit.source,p.driver);
    for(const [label,receipt] of [["source",sr],["type",tr]]){
      const o=raw("restored37_"+j+"_"+label+"_stdout"),e=raw("restored37_"+j+"_"+label+"_stderr"),op=textPin(o),ep=textPin(e);
      C(n+label+"_stdout_exact",op.bytes===receipt.stdout.bytes&&op.sha256===receipt.stdout.sha256&&(!receipt.stdout.git_blob||op.git_blob===receipt.stdout.git_blob));
      C(n+label+"_stderr_exact",ep.bytes===receipt.stderr.bytes&&ep.sha256===receipt.stderr.sha256&&(!receipt.stderr.git_blob||ep.git_blob===receipt.stderr.git_blob));
      same(n+label+"_reported_names",receipt.printed_axioms.map(x=>x.declaration),p.ordered_audits);
      const rr=Array.from((o+e).matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)).map(x=>({declaration:x[1],axioms:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));
      same(n+label+"_whole_ordered_axiom_output",rr,receipt.printed_axioms);C(n+label+"_only_accepted_axioms",rr.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
    }
    same(n+"retained_path",p.retained_path,"saved_guard37/"+p.module.split(".").pop()+".olean");
    same(n+"retention_row",m.adopted_guard37_retention[j],{path:p.retained_path,pin:p.object});C(n+"full_emission",p.cloud_bytes==="FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION");
  });
  C("copy18_sum",d.providers.reduce((n,p)=>n+p.object.bytes,0)===9004424);C("copy18_types70",d.providers.reduce((n,p)=>n+p.public_type_count,0)===70);C("copy18_audits57",d.providers.reduce((n,p)=>n+p.ordered_audits.length,0)===57);
  C("copy_helper_no_compiler_or_acquisition",!/(?:subprocess\.|Popen\(|os\.system\(|invoke_original_guard\(|import_type_audit\(|download\()/m.test(helper));
  C("copy_exclusive_readonly_full_check",helper.includes('with path.open("xb")')&&helper.includes('os.fsync(stream.fileno())')&&helper.includes('path.chmod(0o444);check(path.read_bytes(),p["object"]'));
  const emitted=helper.indexOf('emit_cloud_files(folder);emit_cloud_files(evidence);emit_cloud_files(retained.parent)'),readyMark=helper.indexOf('ready[p["module"]]={' );
  C("object_readiness_after_complete_emission",emitted>=0&&readyMark>emitted&&helper.slice(emitted,readyMark).includes('p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES'));
  C("copy_before_sdk_and_source",main.indexOf("restore_adopted_guard37(")>0&&main.indexOf("restore_adopted_guard37(")<main.indexOf("install_runtime(")&&main.indexOf("install_runtime(")<main.indexOf("invoke_original_guard("));
  C("copy_result_schema",helper.includes('"schema":"P196_GUARD38_ADOPTED_GUARD37_COPY_RESULT_V1"')&&helper.includes('save(OUT/"RESTORED_ADOPTED_GUARD37.json",result)'));
 });

 run("current_intake",()=>{
  const b=J("source_bundle"),tt=J("public_types"),g=J("current_dependency_bindings"),o=J("current_owner_qualification"),targets=m.build_order;
  C("bundle_schema",b.schema==="P196_ORIGINAL_GUARD38_COMPLETE_SOURCE_BUNDLE_V1");C("type_schema",tt.schema==="P196_ORIGINAL_GUARD38_20_COMPLETE_PUBLIC_TYPES_V1"&&tt.status==="TEN_FRESH_IDENTITIES_20_COMPLETE_TYPES");
  C("bundle_counts",b.rows.length===10&&b.source_bytes===86723&&b.driver_bytes===36123);same("type_counts",tt.counts,{sources:10,source_bytes:86723,driver_bytes:36123,public_types:20,ordered_audits:17});
  C("graph_counts",g.providers.length===77&&g.selected.length===10&&g.module_order.length===87&&o.current_owners.length===87);
  same("manifest_type_module_map",m.public_type_audits_by_module,Object.fromEntries(targets.map(t=>[t.module,t.public_type_audit])));
  const seen=new Set(["Std","Lean"]);
  for(const [j,p] of g.providers.entries()){
    const q=pool.providers[j],ow=o.current_owners[j],n="provider."+j+".";
    for(const k of ["module","source","object","imports"])same(n+k,p[k],q[k]);
    C(n+"topology",!seen.has(p.module)&&p.imports.every(x=>seen.has(x)));seen.add(p.module);
    for(const k of ["module","source","object","imports","kind"])same(n+"owner_"+k,ow[k],p[k]);
    C(n+"no_extra_credit",ow.status==="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY"&&ow.new_full_type_credit===0);
    same(n+"locator_document",ow.current_pool_locator.document,I.refs.actual77);same(n+"locator_path",ow.current_pool_locator.path,["providers",j]);
  }
  const mask=text=>{let out="",i=0,depth=0,quoted=false,escaped=false;while(i<text.length){const c=text[i],p=text.slice(i,i+2);if(depth){if(p==="/-"){depth++;out+="  ";i+=2;}else if(p==="-/"){depth--;out+="  ";i+=2;}else{out+=c==="\n"?"\n":" ";i++;}}else if(quoted){out+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;}else if(p==="--"){while(i<text.length&&text[i]!=="\n"){out+=" ";i++;}}else if(p==="/-"){depth=1;out+="  ";i+=2;}else{out+=c;i++;if(c==='"')quoted=true;}}return {text:out,depth};};
  for(const [i,t] of targets.entries())run("source."+i,()=>{
    const n="source."+i+".",src=raw("source_"+i),drv=raw("driver_"+i),br=b.rows[i],api=J("api_"+i),peer=J("peer_"+i),ta=J("type_api_"+i),dp=J("driver_peer_"+i),sb=t.source_authority_binding,db=t.driver_authority,driver=t.public_type_audit,ow=o.current_owners[77+i],gm=g.selected[i];
    C(n+"indices",t.index===i&&t.new_subject_index===i&&br.index===i);C(n+"roles",t.role==="new_guard_source"&&br.role===t.role&&t.status==="FRESH_NEW_SOURCE_UNCOMPILED"&&t.evidence_kind==="LEAN_THEOREM_AND_DEFINITION_SOURCE");
    same(n+"path",t.relative_source,t.module.replaceAll(".","/")+".lean");same(n+"bundle_module",br.module,t.module);same(n+"bundle_source_pin",br.source,t.source);same(n+"full_source",br.full_source,src);same(n+"full_driver",br.full_driver,drv);same(n+"bundle_driver_descriptor",br.driver,driver);
    pin(n+"source_pin",src,t.source);pin(n+"driver_pin",drv,driver.source);same(n+"imports",imports(src),t.imports);same(n+"driver_import",imports(drv),[t.module]);
    C(n+"topology",!seen.has(t.module)&&t.imports.every(x=>seen.has(x)));seen.add(t.module);
    same(n+"source_options",src.split("\n").filter(x=>x.startsWith("set_option ")),t.options);
    same(n+"source_literal_audits",audits(src),t.literal_ordered_audits);same(n+"driver_literal_audits",audits(drv),driver.literal_ordered_audits);
    C(n+"qualified_source_audits",t.audits.length===t.literal_ordered_audits.length&&t.audits.every((q,j)=>t.literal_ordered_audits[j]===q||t.literal_ordered_audits[j]===q.replace(t.audit_namespace+".","")));
    C(n+"qualified_driver_audits",driver.audits.length===driver.literal_ordered_audits.length&&driver.audits.every((q,j)=>driver.literal_ordered_audits[j]===q||driver.literal_ordered_audits[j]===q.replace(t.audit_namespace+".","")));
    same(n+"driver_audit_names",driver.audits,t.audits);C(n+"complete_example_count",Array.from(drv.matchAll(/^example\b/gm)).length===t.public_type_count&&driver.public_type_count===t.public_type_count);
    for(const [label,txt] of [["source",src],["driver",drv]]){const x=mask(txt);C(n+label+"_comments_closed",x.depth===0);C(n+label+"_no_bypass",!(/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(x.text)));}
    same(n+"source_API_owner",clean(at(api,sb.api_source_path)),t.source);same(n+"source_peer_owner",clean(at(peer,sb.peer_source_path)),t.source);same(n+"source_peer_status",peer.status,sb.peer_status);
    if(sb.prior_whole_peer){const hp=sb.prior_whole_peer,h=J("prior_peer_"+i);same(n+"prior_whole_status",h.status,hp.status);same(n+"prior_whole_source",clean(at(h,hp.source_path)),clean(at(peer,sb.delta_prior_source_path)));same(n+"prior_whole_driver",clean(at(h,hp.driver_path)),driver.source);}
    same(n+"driver_API_owner",clean(at(ta,db.api_driver_path)),driver.source);same(n+"driver_peer_owner",clean(at(dp,db.peer_driver_path)),driver.source);same(n+"driver_peer_status",dp.status,db.peer_status);if(db.api_driver_text_path!==null)same(n+"driver_API_whole_text",at(ta,db.api_driver_text_path),drv);
    same(n+"manifest_subject_peer",m.source_reviews.subjects[i],{module:t.module,source:t.source,author_api:t.author_api,independent_peer:t.independent_peer,source_authority_binding:sb,driver_authority:db});
    for(const k of ["module","source","imports"])same(n+"graph_"+k,gm[k],t[k]);
    for(const k of ["module","source","imports","author_api","independent_peer"])same(n+"owner_"+k,ow[k],t[k]);C(n+"owner_uncompiled",ow.object===null&&ow.status==="SELECTED_SOURCE_ONLY_UNCOMPILED"&&ow.new_native_credit===0);
    const all=at(api,t.type_authority.declarations_path),pred=t.type_authority.public_predicate;
    const decls=all.filter(x=>pred==="NOT_PRIVATE"?!x.private:pred==="VISIBILITY_PUBLIC_UPPERCASE"?x.visibility==="PUBLIC":x.visibility==="public");
    C(n+"known_public_schema",["NOT_PRIVATE","VISIBILITY_PUBLIC","VISIBILITY_PUBLIC_UPPERCASE"].includes(pred));
    const cs=tt.rows.filter(x=>x.source_index===i),tm=tt.modules[i];C(n+"public_types_complete",cs.length===decls.length&&cs.length===t.public_type_count&&tm.public_type_count===t.public_type_count);
    for(const [k,value] of Object.entries({source_index:i,module:t.module,namespace:t.audit_namespace,source:t.source,driver:driver.source,api:t.author_api,type_api:db.api,source_literal_audits:t.literal_ordered_audits,driver_literal_audits:driver.literal_ordered_audits,ordered_qualified_audits:t.audits}))same(n+"type_module_"+k,tm[k],value);
    for(const [j,c] of cs.entries())run(n+"type."+j,()=>{
      const z=n+"type."+j+".",decl=decls[j],typed=at(ta,c.type_contract_path),header=c.complete_source_header,ex=c.complete_imported_example;
      same(z+"declaration_owner",at(api,c.source_declaration_path),decl);same(z+"declaration_whole",decl[c.source_declaration_text_key],c.complete_source_declaration);same(z+"declaration_name",decl[c.source_declaration_name_key],c.source_declaration_name);
      C(z+"declaration_in_source",c.complete_source_declaration.startsWith(header)&&src.includes(c.complete_source_declaration));C(z+"type_index",c.type_index===j);
      for(const [k,value] of Object.entries({module:t.module,namespace:t.audit_namespace,source:t.source,driver:driver.source,api:t.author_api,type_api:db.api}))same(z+"owner_"+k,c[k],value);
      same(z+"full_header",typed[c.type_header_key],header);same(z+"full_type",typed.full_type??typed.complete_type??typed.complete_source_type,c.complete_source_type);same(z+"qualified_name",typed.qualified_name??typed.name,c.qualified_name);
      same(z+"source_header_extent",src.slice(c.source_header_start_utf16,c.source_header_end_utf16),header);same(z+"driver_example_extent",drv.slice(c.driver_example_start_utf16,c.driver_example_end_utf16),ex);
      C(z+"example_exact_name",ex.startsWith("example")&&(ex.includes(c.qualified_name)||(c.qualified_name===c.namespace+"."+c.source_declaration_name&&ex.includes(c.source_declaration_name))));
      pin(z+"header_identity",header,c.source_header_identity);pin(z+"example_identity",ex,c.imported_example_identity);
      const expected=typed.imported_example??typed.complete_imported_example??typed.full_example??typed.full_imported_example??("example :\n  ("+(typed.full_type??typed.complete_type??typed.complete_source_type).replaceAll("\n","\n   ")+") :=\n  @"+c.qualified_name);
      same(z+"whole_reviewed_example",ex,expected);
    });
  });
  C("source_bytes_sum",targets.reduce((n,t)=>n+t.source.bytes,0)===86723);C("driver_bytes_sum",targets.reduce((n,t)=>n+t.public_type_audit.source.bytes,0)===36123);
  same("exact_module_order",g.module_order,[...g.providers.map(x=>x.module),...targets.map(x=>x.module)]);
  const all=new Map([...g.providers,...g.selected].map(r=>[r.module,r])),reached=new Set();const visit=n=>{if(["Std","Lean"].includes(n)||reached.has(n))return;const r=all.get(n);if(!r)throw Error("Missing necessary import "+n);reached.add(n);for(const x of r.imports)visit(x);};for(const t of targets)visit(t.module);
  C("exact_necessary87_no_extra",reached.size===87&&[...all.keys()].every(n=>reached.has(n)));
  const pv=fn(pctl,"validate_inputs"),start='    for i,t in enumerate(targets):',end='    all_rows=';
  same("literal_full_source_type_gate",v.slice(v.indexOf(start),v.indexOf(end)),pv.slice(pv.indexOf(start),pv.indexOf(end)));
 });

 run("descriptor_graph_and_retention",()=>{
  const g=J("current_dependency_bindings"),project=(p,transport_kind)=>({...Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,p[k]])),transport_kind});
  let expected=J("saved_carrier_catalog").rows.map(p=>project(p,"SAVED_GIT_PROVIDER"));
  for(const n of [25,26,27,28])expected.push(project(J("adopted_guard"+n+"_descriptor").provider,"ADOPTED_GUARD"+n+"_RAW_GIT_PROVIDER"));
  expected.push(...J("saved_affine_descriptor").providers.map(p=>project(p,"SEPARATELY_ADMITTED_AFFINE_RAW_GIT_PROVIDER")));
  for(const n of [30,31,32,34,36])expected.push(...J("adopted_guard"+n+"_descriptor").providers.map(p=>project(p,"ADOPTED_GUARD"+n+"_RAW_GIT_PROVIDER")));
  expected.push(...d.providers.map(p=>project(p,"ADOPTED_GUARD37_RAW_GIT_PROVIDER")));
  for(const [j,p] of expected.entries())same("complete_provider_scope_transport."+j,g.providers[j],p);
  C("all77_descriptors_present",expected.length===77);
  const pc=J("original37_carrier_inventory"),catalog=J("saved_carrier_catalog");
  C("old38_omission_count",catalog.rows.length===38);same("old38_catalogue_pin_literal",m.saved_carrier_catalog,pm.saved_carrier_catalog);
  C("old38_omission_scope_literal",finalizer.includes('"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"')&&finalizer.includes('"new_source_type_object_payloads_omitted":0'));
  C("new18_finalizer_shape",finalizer.includes('adopted37={"objects":rows,"copy_result":result_pin,"complete":len(rows)==18')&&finalizer.includes('sum(r["pin"]["bytes"] for r in rows)==9004424'));
  C("new18_finalizer_requires_full_emission",finalizer.includes('all(r["retained"] and r["fully_emitted"] for r in rows) and result_pin is not None'));
  C("new18_finalizer_no_omission",finalizer.includes('spec["path"] not in PRIOR_CARRIER_ALLOWLIST and')&&finalizer.includes('"adopted_guard37_saved_objects":adopted37'));
  C("complete_inventory_requires_new18",finalizer.includes('adopted37 is not None and adopted37["complete"]'));
  C("current_final_inventory_schema",finalizer.includes('"schema":"P196_GUARD38_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1"'));
  for(const file of ["FRESH_CACHE_MANIFEST.json","BATCH_RECEIPT.json"])C("main_emits_"+file,main.includes(file));
  C("main_new37_copy_binding_both_outputs",(main.match(/"adopted_guard37_restore_result":adopted37/g)||[]).length===2);
  C("main_new37_snapshot_both_outputs",(main.match(/"guard37_consumption_snapshot":m\["guard37_consumption_snapshot"\]/g)||[]).length===2);
  C("main_fresh_source_failure_partition",main.includes('"status":"EXPLICIT_UNINVOKED"')&&main.includes('"IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()')&&main.includes("len(results)+len(uninvoked)==len(m[\"build_order\"])"));
 });
 run("freeze_and_delivery",()=>{
  const z=J("root_freeze"),fc=raw("frozen_controller"),fa=J("frozen_authority"),fw=raw("frozen_workflow"),ifc=J("interface"),api=J("API");
  same("freeze_interface",z.interface,I.refs.interface);C("exact_five_fields",z.five_fields.length===5);
  same("freeze_field_names",z.five_fields.map(x=>x.field),["authority.status","authority.execution_authorized","controller.PLAN_STATUS","controller.AUTHORITY_PIN","workflow.CONTROLLER_PIN"]);
  for(const k of ["controller","authority","workflow"]){same("freeze_disabled."+k,z.disabled[k],I.refs[k]);same("freeze_frozen."+k,z.frozen[k],I.refs["frozen_"+k]);same("freeze_before."+k,z.whole_before[k],raw(k));same("freeze_after."+k,z.whole_after[k],raw("frozen_"+k));pin("freeze_before_hash."+k,z.whole_before[k],z.disabled[k]);pin("freeze_after_hash."+k,z.whole_after[k],z.frozen[k]);}
  const oldA={...fa,status:a.status,execution_authorized:a.execution_authorized};same("authority_two_fields_only",oldA,a);C("frozen_authorized",fa.status==="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"&&fa.execution_authorized===true);
  let expected=ctl;for(const x of z.five_fields.filter(x=>x.field.startsWith("controller."))){C("freeze_unique_old."+x.field,expected.split(x.before).length===2);expected=expected.replace(x.before,x.after);}same("controller_two_fields_only",expected,fc);
  let reverse=fc;for(const x of [...z.five_fields].reverse().filter(x=>x.field.startsWith("controller.")))reverse=reverse.replace(x.after,x.before);same("controller_exact_reverse",reverse,ctl);
  const x=z.five_fields.find(x=>x.field==="workflow.CONTROLLER_PIN");same("workflow_one_field_only",wf.replace(x.before,x.after),fw);same("workflow_exact_reverse",fw.replace(x.after,x.before),wf);
  for(const [k,role] of Object.entries({manifest:"manifest",selection:"selection",owner:"current_owner_qualification",dependencies:"current_dependency_bindings",bundle:"source_bundle",types:"public_types",intake:"map_leaf_9"}))same("freeze_unchanged."+k,z.unchanged[k],I.refs[role]);
  const mapping={controller:"controller",authority:"authority",workflow:"workflow",manifest:"manifest",selection:"selection",graph:"current_dependency_bindings",owner:"current_owner_qualification",BUNDLE:"source_bundle",TYPES:"public_types",INTAKE:"map_leaf_9",validate:"map_leaf_12",main:"map_leaf_13",finalizer:"map_leaf_14",restore37:"copy77_helper",descriptor37:"copy77_descriptor",controller_inverse:"controller_inverse",workflow_inverse:"workflow_inverse",restore37_full_inverse:"copy77_inverse"};
  for(const [k,role] of Object.entries(mapping))same("interface_artifact."+k,ifc.artifacts[k],I.refs[role]);
  same("interface_counts",ifc.counts,m.counts);same("API_interface",api.interface,I.refs.interface);same("API_counts",api.counts,m.counts);same("API_original37",api.original37_adoption,I.refs.actual37_adoption);same("API_context980",api.current980,I.refs.current_consumption_context);
  const maps=[...J("MAP").rows,...J("APPEND").rows];C("map_unique_base_paths",new Set(J("MAP").rows.map(x=>x.path)).size===J("MAP").rows.length);
  for(const [j,r] of maps.entries()){C("map_safe_source_only_path."+j,r.path.startsWith("research/checkpoints/")||r.path.startsWith(".github/workflows/"));C("map_no_activation."+j,!r.path.endsWith("/ACTIVATE.json"));const text=I.texts[r.pin.git_blob];C("map_full_text_available."+j,typeof text==="string");if(typeof text==="string")pin("map_exact_readback."+j,text,r.pin);}
  const map=J("MAP").rows;C("uppercase_controller_mapped",map.some(r=>r.path.endsWith("/CONTROLLER.py")&&eq(r.pin,I.refs.controller)));same("lowercase_alias_metadata",J("MAP").lowercase_controller_alias_included,map.some(r=>r.path.endsWith("/controller.py")&&eq(r.pin,I.refs.controller)));
  C("freeze_no_entry",z.activation_performed===false&&z.source_or_type_or_helper_or_controller_invocations===0);
 });

return {schema:'P196_GUARD38_FRONTIER_STATIC_RESULT_V1',comparisons:rows.length,findings:rows.filter(x=>!x.pass),rows,executions:{controller:0,helper:0,Lean:0,source:0,type_driver:0,original_endpoint:0,archive:0,ref:0}};
}
export { reviewGuard38 };
