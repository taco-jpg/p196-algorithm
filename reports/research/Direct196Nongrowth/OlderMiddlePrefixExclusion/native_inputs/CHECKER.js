
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function buildFamily2Manifest(input) {
 const checks=[];const ck=(n,p)=>{checks.push({name:n,pass:!!p});if(!p)throw Error(n);};
 const pin=s=>({bytes:utf8(s).length,sha256:sha256(utf8(s)),git_blob:gitBlob(utf8(s))});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("strict25-whole-blob",pin(input.strict25_scope.text).git_blob===input.strict25_scope.git_blob&&input.strict25_scope.git_blob==="6ee47fc6b84f1a0c56f1e8ae58479d2b570e7ab3");
 ck("old31-whole-report",pin(input.accepted_old31_inventory.text).git_blob===input.accepted_old31_inventory.git_blob);
 const s=JSON.parse(input.strict25_scope.text),o=JSON.parse(input.accepted_old31_inventory.text),targets=input.source_targets;
 ck("scope25",s.counts.retained_parent_objects===25&&Object.keys(s.parent_context).length===60);
 ck("old31",o.status==="PASS_DATA_ONLY_REUSE_ROUTE"&&o.closure.project_modules===31&&o.closure.old_dependencies===30);
 const targetMap=new Map(targets.map(t=>[t.module,t])),oldModules=o.closure.topological,oldSet=new Set(oldModules);
 const targetInfo=targets.map((t,index)=>{
   const p=pin(t.source),a=pin(t.audit),m=t.metadata,imports=t.source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim());
   ck("source-pin:"+t.key,eq(p,m.source));
   ck("audit-pin:"+t.key,eq(a,m.audit));
   ck("imports:"+t.key,eq(imports,m.imports||m.literal_imports));
   const eps=m.endpoints.map(e=>({name:e.fully_qualified_name||t.module+"."+e.name,arguments:e.argument_names.length}));
   ck("endpoint-count:"+t.key,eps.length===m.full_endpoint_count&&eq(eps.map(e=>e.arguments),m.public_argument_counts));
   ck("literal-public-headers:"+t.key,m.endpoints.every(e=>t.source.includes(e.complete_public_header)));
   ck("full-audit-examples:"+t.key,(t.audit.match(/^example\b/gm)||[]).length===eps.length);
   const queried=[...t.audit.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
   ck("full-audit-axiom-queries:"+t.key,eq(queried,eps.map(e=>e.name)));
   ck("known-imports:"+t.key,imports.every(x=>oldSet.has(x)||targetMap.has(x)));
   ck("topological-new-target-order:"+t.key,imports.every(x=>!targetMap.has(x)||targets.findIndex(y=>y.module===x)<index));
   const ancestors=new Set();function visit(x){if(ancestors.has(x))return;ancestors.add(x);const row=targetMap.get(x);if(row)row.source.split("\n").filter(y=>y.startsWith("import ")).map(y=>y.slice(7).trim()).forEach(visit);else{const old=o.closure.table.find(y=>y.module===x);ck("dependency-provider:"+x,!!old);old.imports.filter(y=>y.startsWith("P196.")).forEach(visit);}}
   imports.forEach(visit);
   const oldDeps=[...ancestors].filter(x=>oldSet.has(x)),newDeps=[...ancestors].filter(x=>targetMap.has(x));
   return {order:index+1,module:t.module,status:"SOURCE_ONLY_NATIVE_PENDING",packet:t.packet,source:{relative_path:t.module.replaceAll(".","/")+".lean",...p},audit:{relative_path:"audits/"+t.key+"/ImportedAudit.lean",...a},literal_imports:imports,endpoints:eps,full_endpoint_count:eps.length,public_argument_counts:eps.map(e=>e.arguments),expected_stages:["strict_compile","same_object_official_replay","complete_imported_type_and_axiom_audit"],accepted_old_dependency_count:oldDeps.length,accepted_old_dependency_modules:oldDeps.sort(),new_prior_dependency_modules:newDeps.sort(),new_prior_object_pins:newDeps.map(x=>({module:x,object_pin:null,status:"BIND_TO_GENUINE_SUCCESSFUL_NEW_ORIGINAL_BEFORE_CONSUMER"})),independent_source_review:t.independent_source_review};
 });
 ck("expected3-4-59-9",targetInfo.length===3&&targetInfo.reduce((n,t)=>n+t.full_endpoint_count,0)===4&&targetInfo.reduce((n,t)=>n+t.public_argument_counts.reduce((a,b)=>a+b,0),0)===59&&targetInfo.reduce((n,t)=>n+t.expected_stages.length,0)===9);
 ck("leaf-dependencies",targetInfo[0].accepted_old_dependency_count===1&&targetInfo[1].accepted_old_dependency_count===1&&targetInfo[0].new_prior_dependency_modules.length===0&&targetInfo[1].new_prior_dependency_modules.length===0);
 ck("consumer-dependencies",targetInfo[2].accepted_old_dependency_count===31&&targetInfo[2].new_prior_dependency_modules.length===2);
 const oldFiles=o.closure.table.flatMap(r=>["source","object","trace"].filter(k=>r[k]).map(k=>({module:r.module,kind:k,relative_path:r[k].path.split("/actual-files/")[1],carrier_path:r[k].path,bytes:r[k].bytes,git_blob:r[k].git_blob,sha256:r[k].sha256})));
 const identical=[],absent=[],conflicts=[];
 for(const f of oldFiles){
   const current=s.parent_context[f.relative_path];
   if(!current)absent.push(f);else if(current.bytes===f.bytes&&current.sha256===f.sha256&&current.git_blob===f.git_blob)identical.push(f);else conflicts.push({module:f.module,relative_path:f.relative_path,required_old31:{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob,carrier_path:f.carrier_path},retained_strict25:current,classification:"SAME_SOURCE_DIFFERENT_ORIGINAL_OBJECT_NOT_INTERCHANGEABLE_BY_ASSUMPTION"});
 }
 const strictModules=Object.keys(s.parent_context).filter(p=>p.endsWith(".olean")).map(p=>p.slice(0,-6).replaceAll("/","."));
 const overlap=oldModules.filter(x=>strictModules.includes(x)),union=[...new Set([...strictModules,...oldModules])];
 ck("exact-overlap-counts",overlap.length===3&&identical.length===4&&absent.length===61&&conflicts.length===2&&union.length===53);
 ck("two-conflicting-names",eq(conflicts.map(x=>x.module).sort(),["P196.Agent104P620Witness.ActualPrefix","P196.Agent104P620Witness.PrefixInverse"]));
 for(const f of conflicts){const source=o.closure.table.find(x=>x.module===f.module).source;const current=s.parent_context[f.relative_path.replace(/\.olean$/,".lean")];ck("conflict-source-equal:"+f.module,current.sha256===source.sha256&&current.git_blob===source.git_blob&&current.bytes===source.bytes);}
 const foundation=o.closure.table.find(x=>x.module==="P196.Foundations.LychrelDigitSums");
 for(const k of ["source","object"]){const path=foundation[k].path.split("/actual-files/")[1],x=s.parent_context[path];ck("foundation-"+k,x.bytes===foundation[k].bytes&&x.sha256===foundation[k].sha256&&x.git_blob===foundation[k].git_blob);}
 const agreement={};
 for(const key of ["lean_sha256","checker_sha256","manifest_sha256","checker_commit"]){const a=o.runtime[key]||o.runtime.tool_receipt_pins[key],b=s.runtime[key];ck("runtime-"+key,a===b);agreement[key]=a;}
 const table=o.closure.table.map(x=>({module:x.module,imports:x.imports,source:x.source,object:x.object,trace:x.trace}));
 const pendingCopyBytes=absent.reduce((n,f)=>n+f.bytes,0)+conflicts.reduce((n,f)=>n+f.required_old31.bytes,0);
 ck("copy-volume",pendingCopyBytes===26735451&&absent.filter(x=>x.kind==="object").length===28&&absent.filter(x=>x.kind==="source").length===28&&absent.filter(x=>x.kind==="trace").length===5);
 return {schema:"family2-three-target-source-manifest-v1",status:"BOUND_SOURCE_INPUTS_FOR_SEPARATE_OLD31_CONTEXT_NO_EXECUTION_CONFIGURATION",
   scope:{new_targets:3,full_endpoints:4,explicit_arguments:59,future_native_stages:9,accepted_old_modules:31,total_required_project_modules:34,old_native_processes:0,new_native_processes_executed:0,controller_created:false,workflow_created:false,executor_owner:"179",frozen16_argument_queue_changed:false,selected6_module_queue_changed:false},
   inputs:{strict25_scope:{git_blob:input.strict25_scope.git_blob,...pin(input.strict25_scope.text)},old31_report:{git_blob:input.accepted_old31_inventory.git_blob,...pin(input.accepted_old31_inventory.text)},old31_packet:input.custody_inventory_packet},
   targets:targetInfo,
   staging:{policy:"SEPARATE_EXACT_OLD31_CONTEXT",strict25_unchanged:true,required_old31_carrier:o.carrier,accepted_old_module_topology:oldModules,accepted_old_files:oldFiles,accepted_old_module_graph:table.map(x=>({module:x.module,imports:x.imports})),isolated_context_total_source_object_trace_files:67,all_existing_accepted_objects_copy_only:true,do_not_recompile_or_replay_accepted_suppliers:true},
   strict25_comparison:{current_modules:25,current_context_files:60,shared_module_names:overlap,shared_byte_identical_files:identical.map(x=>x.relative_path),absent_paths:absent.map(x=>x.relative_path),object_path_conflicts:conflicts,additional_absent_files:61,additional_absent_modules:28,old31_object_variants_to_preserve_separately:2,byte_distinct_restoration_files:63,byte_distinct_restoration_total:pendingCopyBytes,union_old_module_names:53,union_old_object_identities:55,union_with_new_module_names:56,required_isolated_cohort_modules:34,interpretation:"The 53-name union is an inventory union only: two overlapping object paths have different identities. It is not a coherent merged native context. Use old31 plus the three new targets in a separate context."},
   foundation:{source:foundation.source,object:foundation.object,matching_strict25:true},
   runtime_agreement:agreement,
   qualifications:["Object compatibility is asserted only for exact Foundation bytes. Equal Lean sources do not authorize substitution of the two distinct historical objects.","No binary bytes were fetched or rehashed; the old31 report binds retained original receipts to Git tree metadata.","The actual-source consumer review is separately owned by Verifier; this manifest does not replace source review or native admission.","The current strict25 scope and its two unrelated targets are retained as comparison evidence only; neither target is added to this cohort.","This is a source-input manifest and DATA reproducer, with no native launcher, workflow, activation, new resource profile, or ref mutation."],
   validation:{check_count:checks.length,checks}
 };
}
if(typeof module!=="undefined")module.exports={buildFamily2Manifest};
