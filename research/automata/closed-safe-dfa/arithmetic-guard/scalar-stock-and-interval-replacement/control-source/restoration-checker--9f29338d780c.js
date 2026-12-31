function utf8(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return new Uint8Array(a);}
function padHash(b){const n=Math.ceil((b.length+9)/64)*64,a=new Uint8Array(n);a.set(b);a[b.length]=128;const dv=new DataView(a.buffer);dv.setUint32(n-8,Math.floor(b.length/536870912));dv.setUint32(n-4,(b.length*8)>>>0);return a;}
function hexHash(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(80),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0;let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+4*i);for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(b&c)|(~b&d);k=0x5a827999;}else if(i<40){f=b^c^d;k=0x6ed9eba1;}else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}else{f=b^c^d;k=0xca62c1d6;}const t=(rot(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rot(b,30);b=a;a=t;}h=[(h[0]+a)>>>0,(h[1]+b)>>>0,(h[2]+c)>>>0,(h[3]+d)>>>0,(h[4]+e)>>>0];}return hexHash(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],p=padHash(b),v=new DataView(p.buffer),w=new Uint32Array(64),r=(x,n)=>(x>>>n)|(x<<(32-n));let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let off=0;off<p.length;off+=64){for(let i=0;i<16;i++)w[i]=v.getUint32(off+i*4);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=r(x,7)^r(x,18)^(x>>>3),s1=r(y,17)^r(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const S1=r(e,6)^r(e,11)^r(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0,S0=r(a,2)^r(a,13)^r(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}H=[a,b,c,d,e,f,g,h].map((x,i)=>(x+H[i])>>>0);}return hexHash(H);}
function textPin(s){const b=utf8(s),h=utf8("blob "+b.length+"\0"),g=new Uint8Array(h.length+b.length);g.set(h);g.set(b,h.length);return{git_blob:sha1(g),bytes:b.length,sha256:sha256(b)};}

function equal(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>equal(v,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&equal(a[k],b[k]));}
function sha256Text(s){return sha256(utf8(s));}

function runGuard19RestorerPeer(rawBySha,refs){
 const checks=[],test=(name,p)=>checks.push({name,pass:p===true}),same=(n,a,b)=>test(n,equal(a,b)),p3=p=>p&&({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const raw=k=>rawBySha[refs[k]],j=k=>JSON.parse(raw(k));
 const pins={};for(const [k,sha] of Object.entries(refs)){pins[sha]=textPin(raw(k));same("whole input identity "+k,pins[sha].git_blob,sha);}
 const d=j("descriptor"),u=j("union"),b=j("batch"),c=j("cache"),iv=j("inventory"),ad=j("adoption"),rv=j("review"),ob=j("observer"),m=j("manifest"),act=j("activation"),fc=j("foundation"),s=raw("helper");
 const docs={[refs.cache]:c,[refs.adoption]:ad};
 const resolve=l=>{if(!l||!equal(l.document,pins[l.document.git_blob]))return null;let v=docs[l.document.git_blob];for(const k of l.path||[]){if(v==null)return null;v=v[k];}return v;};
 same("descriptor schema",d.schema,"P196_ORIGINAL_GUARD19_EXACT_GUARD18_SUBSET_V1");
 same("copy-only status",d.status,"EXACT_ORIGINAL_GUARD18_SUBSET_COPY_ONLY");
 same("original run",d.original_run,{run_id:53014964391,job_id:164153765985,head:"b3771e3eed5b1439923dc3f6cfc81d29bb1f6f9c",attempt:1});
 for(const k of ["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"])same("zero policy "+k,d[k],0);
 for(const k of ["actual_source_compilations_allowed","passed_type_replay_allowed","automatic_retry_allowed","separate_official_object_checker"])same("false policy "+k,d[k],false);
 for(const [dk,rk] of [["batch","batch"],["cache","cache"],["inventory","inventory"],["root_adoption","adoption"],["root_review","review"],["observer_qualification","observer"],["original_manifest","manifest"],["original_selection","selection"],["original_authority","authority"]])same("exact authority pin "+dk,d[dk],pins[refs[rk]]);
 same("inventory original run",[iv.run_id,iv.job_id,iv.head,iv.original_run_reexecutions],[53014964391,164153765985,d.original_run.head,0]);
 same("inventory count",[iv.file_count,iv.files.length],[1054,1054]);
 const members=new Map(iv.files.map(x=>[x.path,x.pin]));
 same("unique inventory paths",members.size,1054);same("inventory byte sum",iv.files.reduce((n,x)=>n+x.pin.bytes,0),iv.raw_bytes);
 for(const [k,item] of Object.entries(d.control_members)){same("control inventory "+k,members.get(item.path),item.pin);same("control whole identity "+k,pins[item.pin.git_blob],item.pin);}
 for(const [k,dk] of [["batch","batch"],["cache","cache"],["manifest","original_manifest"],["selection","original_selection"],["authority","original_authority"]])same("control authority "+k,d.control_members[k].pin,d[dk]);
 for(const k of ["controller","authority","manifest","selection"])same("activation "+k,act[k],d["original_"+k]);
 same("Root closed review",[rv.comparisons,rv.checks.length,rv.findings],[186,186,[]]);test("Root all checks PASS",rv.checks.every(x=>x.pass===true));same("corrected observer review",ob.corrected_review,d.root_review);
 for(const k of ["root_review","observer_qualification","inventory","batch","cache"])same("adoption "+k,ad[k],d[k]);same("adoption zero replay",ad.provider_or_source_replay,0);
 same("batch schema",b.schema,"P196_ORIGINAL_GUARD18_COMPLETE_BATCH_V1");same("batch pins",[b.manifest,b.selection],[d.original_manifest,d.original_selection]);same("batch origin",[b.run_id,b.head,b.attempt],[53014964391,d.original_run.head,1]);
 same("original indices",b.results.map(x=>x.index),[0,1,2,3,4]);same("original dispositions",b.results.map(x=>x.status),["REJECTED","PASS","PASS","REJECTED","PASS"]);same("original uninvoked",b.uninvoked,[]);
 same("original invocation counts",[b.source_compiler_invocations,b.new_guard_source_compiler_invocations,b.imported_type_audit_compiler_invocations],[5,5,3]);
 for(const k of ["dependency_cache_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions"])same("original zero "+k,b[k],0);
 same("original cache partition counts",[c.copied_dependency_count,c.restored_rows.length,c.native_restored_rows.length,c.root361_restored_rows.length],[83,83,62,21]);
 same("original cache partition",c.restored_rows,c.native_restored_rows.concat(c.root361_restored_rows));same("provider compiler rows",c.rows,[]);same("external zero new full types",c.root361_new_full_public_type_audits,0);
 same("original adopted/global counts",[ad.accepted.length,c.verified_new_guard_objects.length,ad.counts.native_qualified_pool_objects,ad.counts.combined_qualified_objects],[3,3,65,86]);
 same("58 exact indices",d.rows.map(x=>x.index),Array.from({length:58},(_,i)=>i));same("provider order",d.rows.map(x=>x.module),d.provider_order);same("58 unique",new Set(d.provider_order).size,58);
 same("object bytes",d.rows.reduce((n,x)=>n+x.object.bytes,0),44989448);same("descriptor counts",[d.counts.providers,d.counts.native,d.counts.external_original,d.counts.object_bytes,d.counts.new_full_public_type_credit],[58,37,21,44989448,0]);
 same("exact union order",d.provider_order,u.prior_rows.map(x=>x.module));same("union closed graph",[u.conflicts,u.missing,u.cycles],[[],[],[]]);
 const seen=new Set(),paths=new Set(),priorMap=new Map(u.prior_rows.map(x=>[x.module,x]));
 for(const row of d.rows){
  const n="provider "+row.index+" "+row.module,sp=resolve(row.snapshot_locator),qf=resolve(row.qualification_locator),prior=priorMap.get(row.module),t=row.transport;
  test(n+" safe unique name",/^P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(row.module)&&!seen.has(row.module));
  same(n+" union source",p3(row.source),p3(prior.source));same(n+" union imports",row.imports,prior.imports);
  test(n+" topological import order",row.imports.every(x=>seen.has(x)||x==="Std"||x==="Init"));
  same(n+" complete original row/no credit",[row.retain_complete_original_qualification_row,row.new_source_or_type_credit],[true,0]);test(n+" exact authority locators",sp!==null&&qf!==null);
  if(row.kind==="ORIGINAL_GUARD18_SOURCE_AND_TYPES_PASS"){
   const target=m.build_order.find(x=>x.module===row.module),q=b.results[target.index];
   test(n+" actual adopted full pass",ad.accepted.some(x=>equal(x,qf))&&qf.module===row.module&&qf.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");
   same(n+" original run",qf.original_run,d.original_run);same(n+" source qualification",[q.status,q.usable_fresh_object,q.original.status,q.original.exit_code,q.original.adoptable_object],["PASS",true,"PASS",0,true]);
   same(n+" actual object",[q.original.candidate_object,qf.object],[row.object,row.object]);same(n+" actual source",[p3(qf.source),p3(q.source)],[p3(row.source),p3(row.source)]);
   same(n+" actual type qualification",[q.imported_type_audit.status,q.imported_type_audit.exit_code,q.imported_type_audit.source,q.imported_type_audit.public_type_count],["PASS",0,target.public_type_audit.source,target.public_type_count]);
   same(n+" full fresh cache row",sp,{module:row.module,fresh:{index:target.index,source:target.source,object:row.object,origin:"ORIGINAL_GUARD18_SOURCE_BUILD"}});
  }else{
   same(n+" original complete qualification",sp,qf);same(n+" exact source",p3(sp.source),p3(row.source));same(n+" exact object",sp.object,row.object);same(n+" exact module",sp.module,row.module);
   if(row.kind==="ROOT361_ORIGINAL_NAMED_AUDITS"){
    test(n+" original external row",c.root361_restored_rows.some(x=>equal(x,sp)));same(n+" original external imports",sp.imports,row.imports);
    same(n+" narrower original scope",[sp.origin.no_compile,sp.origin.no_replay,sp.origin.full_public_type_audits_granted],[true,true,0]);
   }else{same(n+" original native kind",row.kind,"PRIOR_NATIVE_QUALIFICATION_COPIED_IN_GUARD18");test(n+" original native row",c.native_restored_rows.some(x=>equal(x,sp)));}
  }
  same(n+" transported object",t.object,row.object);test(n+" payload fits inherited reader",t.payload.bytes>0&&t.payload.bytes<8*1024*1024);test(n+" retained path unique",!paths.has(t.retained_path));paths.add(t.retained_path);
  if(t.kind==="EXACT_ZLIB_ORIGINAL_OBJECT"){
   same(n+" only Foundation",row.module,"P196.Foundations.LychrelDigitSums");same(n+" exact compressed descriptor",t.carrier_descriptor,pins[refs.foundation]);same(n+" compression schema/algorithm",[fc.schema,fc.algorithm,t.algorithm],["p196-exact-zlib-object-carrier-v1","zlib","zlib"]);same(n+" compressed payload",fc.compressed,t.payload);same(n+" decompressed identity",fc.object,row.object);same(n+" raw size",row.object.bytes,13922984);same(n+" retained compressed path",t.retained_path,"prior_object_carriers/"+row.module+".olean.zlib");
  }else{same(n+" raw kind",t.kind,"EXACT_RAW_GIT_OBJECT");same(n+" raw payload",t.payload,row.object);same(n+" retained raw path",t.retained_path,"prior_object_carriers/"+row.module+".olean");}
  if(t.guard18_member){same(n+" original emitted carrier",members.get(t.guard18_member.path),t.guard18_member.pin);same(n+" emitted carrier identity",t.guard18_member.pin,t.payload);}
  seen.add(row.module);
 }
 same("actual counts",[d.rows.filter(x=>x.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length,d.rows.filter(x=>x.kind==="ORIGINAL_GUARD18_SOURCE_AND_TYPES_PASS").length,d.rows.filter(x=>x.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length],[21,2,37]);
 same("actual byte partition",[d.rows.filter(x=>x.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").reduce((n,x)=>n+x.object.bytes,0),d.rows.filter(x=>x.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").reduce((n,x)=>n+x.object.bytes,0)],[36054776,8934672]);
 same("actual transport partition",[d.rows.filter(x=>x.transport.kind==="EXACT_ZLIB_ORIGINAL_OBJECT").length,d.rows.filter(x=>x.transport.kind==="EXACT_RAW_GIT_OBJECT").length],[1,57]);
 for(const req of d.required_full_type_admissions){const r=d.rows.find(x=>x.module===req.module),q=ad.accepted.find(x=>x.module===req.module);test("required parent included "+req.module,!!r);same("required parent exact "+req.module,[p3(r.source),r.object,q.public_types.count],[p3(req.source),req.object,req.public_types]);}
 test("unneeded pass omitted",!seen.has("P196.OriginalArithmeticGuard.GrowingCollarNineReturnObstruction"));same("failed consumed identities excluded",d.rows.filter(x=>["3a810d98b67a321cb7caa99a09a7e890981e3fb0","4a27615e3a2f72eadf3e99810e537db5b332772f"].includes(x.source.git_blob)).length,0);
 const guards=['imports.is_dir() and not any(imports.iterdir())','check((imports/(name.replace(".","/")+".olean")).read_bytes(),','decoder.decompress(payload, row["object"]["bytes"] + 1)','decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail','check(raw, row["object"], "Authenticated original object "+module)','with path.open("xb") as stream:','stream.write(data);stream.flush();os.fsync(stream.fileno())','path.chmod(0o444)','check(path.read_bytes(), pin, "Exact copied and retained bytes "+module)','"original_qualification":qualification,"retained_carrier":transport','"original_qualification_scope_unchanged":True,"new_full_public_type_credit":0','emit_cloud_files(carriers)','return ready, restored'];
 guards.forEach((x,i)=>test("reviewed copy/readiness boundary "+i,s.includes(x)));
 test("no compiler/process invocation",!/\b(?:invoke|imported_type_audit|subprocess|Popen|urlopen|download_artifact)\s*\(/.test(s));test("no endpoint in helper",!/\/actions\/|api\.github\.com|https?:\/\//.test(s));
 return {schema:"P196_GUARD19_RESTORER_INDEPENDENT_STATIC_CHECKS_V1",scope:"Immutable text/data comparisons only; no reviewed helper/source/provider execution or binary acquisition",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
