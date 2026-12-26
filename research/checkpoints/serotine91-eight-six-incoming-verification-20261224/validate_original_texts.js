
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}

function validateOriginalRepeatZeroTexts(f,material,pins,accepted,originalControl) {
 const checks=[];const check=(n,v)=>{if(!v)throw Error(n);checks.push(n);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=s=>{const b=utf8(s);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const identity=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 check("Exactly fifteen original text/approval members, object retained by immutable Root descriptor",Object.keys(material).length===15&&!Object.hasOwn(material,"object")&&Object.keys(pins).length===16);
 for(const [role,raw]of Object.entries(material))check("Exact original raw text "+role,equal(pin(raw),identity(pins[role])));
 const row=originalControl.modules[3],a=JSON.parse(material.root_acceptance),selected=a.accepted.five_four_five_repeat_zero2;
 check("Exact Root full-five approval",equal(pin(material.root_acceptance),f.original.acceptance)&&a.status==="PASS_EXACT_ORIGINAL_FULL5_EIGHT_ENDPOINTS"&&a.owned_groups_after===a.owned_groups_before+5);
 check("Root original candidate/run/job/custody",a.source_candidate===f.original.candidate&&String(a.workflow_run)===String(f.original.run)&&a.job===f.original.job&&a.attempt===1&&a.original_custody_commit===f.original.carrier);
 check("Root acceptance is an exact immutable blob authority",pins.root_acceptance.commit===null&&pins.root_acceptance.kind==="EXACT_IMMUTABLE_ROOT_APPROVAL_GIT_BLOB");
 check("Selected Root descriptor retained verbatim",equal(selected,accepted.original_accepted_import)&&equal(selected,f.original.selected));
 check("Selected object authority exact",equal(selected.object,identity(pins.object))&&selected.object.bytes===1785360&&selected.object.sha256==="be644010455589310e111534861f293489e3584df374855b45a3cc286ce1eddb");
 check("Complete original five-module vector",equal(originalControl.modules.map(r=>r.module),f.original.original_modules)&&equal(originalControl.modules.map(r=>r.endpoints.length),[1,1,2,2,2]));
 check("Complete original control raw pin",equal(pin(material.prepared_control),f.original.complete_control_pin));
 check("Original old Foundation context exact",equal(originalControl.dependencies,{[f.foundation]:f.foundation_identity})&&originalControl.dependency_compilations===0&&originalControl.dependency_replays===0);
 check("Selected full module row exact",equal(JSON.parse(material.module_control),row));
 const audit=row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join("");
 check("Both literal intended endpoint types exact",material.audit===audit&&row.endpoints.length===2&&equal(selected.full_types,row.type_examples)&&equal(selected.endpoints,row.endpoints));
 check("Selected source bytes and only Foundation import",equal(pin(material.source),selected.source)&&equal(material.source.split("\n").filter(x=>x.startsWith("import ")),["import "+f.foundation]));
 const reuse=JSON.parse(material.dependency_reuse);
 check("Whole original dependency receipt",equal(reuse.original_dependencies,originalControl.dependencies)&&equal(reuse.accepted_prior_targets,selected.prior_accepted_original_targets)&&reuse.accepted_prior_targets.length===3&&reuse.dependency_compilations===0&&reuse.dependency_replays===0);
 check("Original selected dependency receipt pin",equal(selected.original_dependency_reuse,pin(material.dependency_reuse)));
 const result=JSON.parse(material.module_result),root=JSON.parse(material.root_result);
 check("Selected full result raw pin",equal(pin(material.module_result),selected.result));
 check("Original full-five result and count",root.status==="FIVE_MODULES_EIGHT_ENDPOINTS_PASS"&&root.native_processes===15&&root.accepted_modules.length===5&&root.endpoints.length===8&&root.dependency_compilations===0&&root.dependency_replays===0);
 check("Original root result candidate/run",root.source_commit===f.original.candidate&&String(root.workflow_run)===String(f.original.run));
 const records=["compile","replay","audit_record"].map(k=>JSON.parse(material[k]));
 const work="/home/runner/work/_temp/r91-mirrored-generic-five-run/work";
 const rel=f.repeat_zero.replaceAll(".","/"),src=work+"/"+rel+".lean",obj=work+"/"+rel+".olean";
 const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean";
 const checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
 const commands=[[compiler,"-DwarningAsError=true","-j1","-o",obj,src],[checker,"-v",f.repeat_zero],[compiler,"-DwarningAsError=true","-j1","/home/runner/work/_temp/r91-mirrored-generic-five-run/modules/03-ElevenFiveFourFiveRepeatZero/ImportedAudit.lean"]];
 for(let i=0;i<3;i++){
  const stage=["compile","replay","audit"][i],record=records[i],log=material[["compile_log","replay_log","audit_log"][i]];
  check(stage+" original successful receipt",record.stage===stage&&record.status==="PASS"&&record.exit_code===0&&Number.isFinite(record.seconds)&&record.seconds>=0);
  check(stage+" original command/thread/cwd/limits",equal(record.command,commands[i])&&record.cwd===work&&record.LEAN_PATH===work&&record.LEAN_NUM_THREADS==="1"&&equal(record.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200}));
  check(stage+" exact original source/audit/object",record.source_sha256===selected.source.sha256&&record.audit_source_sha256===selected.audit.sha256&&record.object_sha256===selected.object.sha256&&record.object_bytes===selected.object.bytes);
  check(stage+" exact raw log and original dependency receipt",record.log_sha256===pin(log).sha256&&record.dependency_reuse_sha256===pin(material.dependency_reuse).sha256);
  check(stage+" fresh compile or same-object input",i===0?!Object.hasOwn(record,"input_object_sha256"):record.input_object_sha256===selected.object.sha256);
 }
 check("Result original complete three records",equal(result.records,records)&&equal(selected.records,records)&&result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.native_processes===3&&result.dependency_compilations===0&&result.dependency_replays===0);
 for(const [key,value]of Object.entries({module:f.repeat_zero,source_commit:f.original.candidate,source_sha256:selected.source.sha256,object_sha256:selected.object.sha256,object_bytes:selected.object.bytes,audit_sha256:selected.audit.sha256,control_sha256:f.original.complete_control_pin.sha256,driver_sha256:originalControl.files["mirrored_generic_five_gate.py"].sha256,full_type_examples:2}))
  check("Selected original result "+key,result[key]===value);
 check("Selected original full types/axioms",equal(result.explicit_type_examples,row.type_examples)&&equal(result.endpoints,row.endpoints)&&equal(result.axioms,selected.axioms));
 check("Selected original source/review authority",result.original_source_packet_blob==="07c30409b9e0c658643645cca7d9a8386204ba0a"&&result.independent_source_review_blob==="7b7cf96b0ccc96171cdf96831d0c1d976e5faabc");
 const printed=[...material.audit_log.matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)];
 const parsed=Object.fromEntries(printed.map(x=>[x[1],x[2].split(",").map(a=>a.trim()).filter(Boolean)]));
 check("Original exact full2 printed logical axioms",printed.length===2&&equal(parsed,result.axioms)&&!material.audit_log.replace(/'([^']+)' depends on axioms: \[([^\]]*)\]/g,"").trim()&&Object.values(parsed).flat().every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
 const entries=Object.values(a.accepted).sort((x,y)=>x.original_index-y.original_index);
 for(let i=0;i<5;i++){
  const e=entries[i],r=originalControl.modules[i],item=root.accepted_modules[i];
  check("Original Root module/index "+i,e.original_index===i&&e.module===r.module&&e.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT"&&e.native_reruns===0&&e.proof_reruns===0);
  check("Original Root source/full-types "+i,e.source.sha256===r.source_sha256&&e.source.bytes===r.source_bytes&&e.audit.sha256===r.audit_sha256&&e.audit.bytes===r.audit_bytes&&equal(e.endpoints,r.endpoints)&&equal(e.full_types,r.type_examples)&&equal(e.imports,r.imports));
  check("Original accepted result bindings "+i,item.module===e.module&&item.source_sha256===e.source.sha256&&item.object_sha256===e.object.sha256&&item.object_bytes===e.object.bytes&&item.audit_sha256===e.audit.sha256&&item.result_sha256===e.result.sha256&&equal(item.records,e.records)&&equal(item.explicit_type_examples,e.full_types)&&equal(item.axioms,e.axioms));
  const prefix=entries.slice(0,i).map(x=>({module:x.module,source_sha256:x.source.sha256,object_sha256:x.object.sha256,result_sha256:x.result.sha256}));
  check("Original accepted prefix "+i,equal(e.prior_accepted_original_targets,prefix));
 }
 const rt=JSON.parse(material.runtime_receipt);
 check("Original exact hydrated runtime",rt.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&rt.artifact_id===17786433755&&rt.manifest_sha256===originalControl.runtime.manifest_sha256&&rt.export_receipt_sha256===originalControl.runtime.export_receipt_sha256&&rt.native_processes_launched===0&&rt.runtime_builds===0&&rt.p196_compilations===0&&rt.p196_replays===0);
 check("Only two selected modules will be restored",equal(accepted.restoration_scope.restored_modules,[f.foundation,f.repeat_zero])&&accepted.restoration_scope.original_prefix_objects_restored===false);
 return {schema:"p196-zero-following-three-original-copy-binding-author-checks-v1",
  status:"PASS_EXACT_15_ORIGINAL_TEXT_BINDINGS_AND_ROOT_ACCEPTED_OBJECT_DESCRIPTOR",
  check_count:checks.length,checks,source:selected.source,object:selected.object,audit:selected.audit,
  selected_index:3,original_context_modules:f.original.original_modules,original_accepted_prefix:selected.prior_accepted_original_targets,
  restored_modules:[f.foundation,f.repeat_zero],source_candidate:f.original.candidate,carrier:f.original.carrier,
  original_text_readbacks:15,original_object_body_read_by_author:false,
  actual_object_bytes_checked_by_original_root_approval:true,
  runtime_adapter_requires_full_source_and_object_raw_pin_checks:true,
  native_executions:0,provider_archive_acquisitions:0,provider_log_acquisitions:0};
}
