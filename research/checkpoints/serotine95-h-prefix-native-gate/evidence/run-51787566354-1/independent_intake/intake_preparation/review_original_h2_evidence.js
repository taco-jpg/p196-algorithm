function makeEvidenceUtilities() {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const rot=(v,n)=>(v>>>n)|(v<<(32-n));
  function sha256(input){
    const n=input.length, size=Math.ceil((n+9)/64)*64, b=new Uint8Array(size);b.set(input);b[n]=128;
    const dv=new DataView(b.buffer);dv.setUint32(size-8,Math.floor(n/0x20000000),false);dv.setUint32(size-4,(n*8)>>>0,false);
    const h=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]),w=new Uint32Array(64);
    for(let off=0;off<size;off+=64){
      for(let i=0;i<16;i++)w[i]=dv.getUint32(off+i*4,false);
      for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rot(x,7)^rot(x,18)^(x>>>3))+w[i-7]+(rot(y,17)^rot(y,19)^(y>>>10)))>>>0;}
      let [a,c,d,e,f,g,j,k]=h;
      for(let i=0;i<64;i++){const t1=(k+(rot(f,6)^rot(f,11)^rot(f,25))+((f&g)^(~f&j))+K[i]+w[i])>>>0,t2=((rot(a,2)^rot(a,13)^rot(a,22))+((a&c)^(a&d)^(c&d)))>>>0;k=j;j=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
      const out=[a,c,d,e,f,g,j,k];for(let i=0;i<8;i++)h[i]=(h[i]+out[i])>>>0;
    }
    return Array.from(h,x=>x.toString(16).padStart(8,"0")).join("");
  }
  function utf8encode(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return Uint8Array.from(a);}
  function utf8decode(b){const parts=[];let buf=[];for(let i=0;i<b.length;){let n=b[i++];if(n>=128){let more,min;if(n>=194&&n<=223){more=1;min=128;n&=31;}else if(n>=224&&n<=239){more=2;min=2048;n&=15;}else if(n>=240&&n<=244){more=3;min=65536;n&=7;}else throw Error("Invalid UTF8 lead");if(i+more>b.length)throw Error("Truncated UTF8");for(let j=0;j<more;j++){const v=b[i++];if((v&192)!==128)throw Error("Invalid UTF8 continuation");n=(n<<6)|(v&63);}if(n<min||n>0x10ffff||(n>=0xd800&&n<=0xdfff))throw Error("Invalid UTF8 scalar");}if(n<=65535)buf.push(n);else{n-=65536;buf.push(0xd800+(n>>>10),0xdc00+(n&1023));}if(buf.length>=4096){parts.push(String.fromCharCode(...buf));buf=[];}}if(buf.length)parts.push(String.fromCharCode(...buf));return parts.join("");}
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",table=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
  function b64decode(raw){const s=raw.replace(/\s/g,"");if(s.length%4)throw Error("Invalid base64 length");const out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let p=0;for(let i=0;i<s.length;i+=4){const a=table[s.charCodeAt(i)],b=table[s.charCodeAt(i+1)],c=s[i+2]==="="?0:table[s.charCodeAt(i+2)],d=s[i+3]==="="?0:table[s.charCodeAt(i+3)];if(a<0||b<0||c<0||d<0)throw Error("Invalid base64 character");const v=(a<<18)|(b<<12)|(c<<6)|d;if(p<out.length)out[p++]=(v>>>16)&255;if(p<out.length)out[p++]=(v>>>8)&255;if(p<out.length)out[p++]=v&255;}return out;}
  const crcTable=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);crcTable[n]=c>>>0;}
  function crc32(b){let c=0xffffffff;for(let i=0;i<b.length;i++)c=crcTable[(c^b[i])&255]^(c>>>8);return(c^0xffffffff)>>>0;}
  function indexZip(bytes){
    const dv=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),u16=o=>dv.getUint16(o,true),u32=o=>dv.getUint32(o,true);
    const safe=p=>p&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>x===".."||x===".")&&!/^[A-Za-z]:/.test(p);
    let end=-1;for(let i=bytes.length-22;i>=Math.max(0,bytes.length-65557);i--)if(u32(i)===0x06054b50&&i+22+u16(i+20)===bytes.length){end=i;break;}
    if(end<0||u16(end+4)||u16(end+6)||u16(end+8)!==u16(end+10))throw Error("ZIP end/disk");
    const count=u16(end+10),size=u32(end+12),central=u32(end+16);if(count===65535||size===0xffffffff||central===0xffffffff||central+size!==end)throw Error("ZIP64/directory extent");
    const entries=[],seen=new Set();let at=central,total=0;
    for(let i=0;i<count;i++){
      if(u32(at)!==0x02014b50)throw Error("ZIP central signature");
      const flags=u16(at+8),method=u16(at+10),crc=u32(at+16),compressed=u32(at+20),length=u32(at+24),nl=u16(at+28),el=u16(at+30),cl=u16(at+32),disk=u16(at+34),attrs=u32(at+38),local=u32(at+42);
      const path=utf8decode(bytes.subarray(at+46,at+46+nl)),type=(attrs>>>16)&0o170000;
      if(flags&1||disk||![0,8].includes(method)||!safe(path)||seen.has(path)||![0,0o100000].includes(type)||path.endsWith("/"))throw Error("Unsafe/nonregular ZIP entry "+path);
      if(u32(local)!==0x04034b50||u16(local+6)!==flags||u16(local+8)!==method)throw Error("ZIP local header");
      const lnl=u16(local+26),lel=u16(local+28),data=local+30+lnl+lel;if(utf8decode(bytes.subarray(local+30,local+30+lnl))!==path||data+compressed>central)throw Error("ZIP local path/extent");
      entries.push({path,method,flags,crc32:crc.toString(16).padStart(8,"0"),bytes:length,compressed_bytes:compressed,local_offset:local,data_offset:data});
      seen.add(path);total+=length;at+=46+nl+el+cl;
    }
    if(at!==end)throw Error("ZIP count mismatch");const sorted=entries.slice().sort((a,b)=>a.local_offset-b.local_offset);for(let i=1;i<sorted.length;i++)if(sorted[i].local_offset<sorted[i-1].data_offset+sorted[i-1].compressed_bytes)throw Error("ZIP overlap");
    return{format:"ORIGINAL_GITHUB_ZIP",bytes:bytes.length,count,uncompressed_bytes:total,central_offset:central,entries};
  }
  return{sha256,utf8encode,utf8decode,b64decode,crc32,indexZip};
}

function verifyMemberBatch(zip,index,originalMap,inflateRaw,utilities,paths) {
  const results=[],texts={};
  for(const path of paths){
    const e=index.entries.find(e=>e.path===path),pin=originalMap.members[path];
    if(!e||!pin)throw Error("Missing ZIP member "+path);
    const payload=zip.subarray(e.data_offset,e.data_offset+e.compressed_bytes),body=e.method===0?payload:inflateRaw(payload);
    const digest=utilities.sha256(body),crc=utilities.crc32(body).toString(16).padStart(8,"0");
    if(body.length!==e.bytes||crc!==e.crc32||digest!==pin.sha256)throw Error("Original payload mismatch "+path);
    results.push({path,bytes:body.length,sha256:digest,crc32:crc,git_blob:pin.git_blob,carrier_path:pin.carrier_path,verified:true});
    if(body.length<=300000&&/\.(?:json|log|py|txt|lean|md|yml)$/.test(path))texts[path]=utilities.utf8decode(body);
  }
  return{results,texts};
}

function reviewH2Native(records,texts){
const checks=[],M=Object.fromEntries(records.map(r=>[r.path,r]));
const C=(n,b,d=null)=>{checks.push({name:n,pass:!!b,detail:d});if(!b)throw Error("Original native evidence: "+n);};
const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const P=p=>{C("verified bytes "+p,!!M[p]?.verified);return{bytes:M[p].bytes,sha256:M[p].sha256};};
const J=p=>{P(p);C("original text "+p,typeof texts[p]==="string");return JSON.parse(texts[p]);};
const head="62a4d58607a1311879f64b13ce9e104aea99827f",base="e30a519311b01818534a4b282f066c1c1f1cee84",sh="688140f24f84c1651af3fa6658baedcebdbf31a1fa6b37015af051beada6e860";
const origins={"P196.Direct196Overflow.HPrefixFourteenRoom":"f2d840611069e5a7ec16ba927a4bd6b4783549ff"};
// No execution outcome, object pin, axiom set, or context receipt is predicted here.
// This acceptance validator requires the actual original verified archive members.
const scope=J("controls/scope.json"),identity=J("actual-run-identity.json"),context=J("dependency-context.json"),closure=J("controls/minimal-dependency-closure.json"),inventory=J("actual-context-inventory.json"),manifest=J("artifact-bindings.json");
const ch=P("dependency-context.json").sha256;
C("original head/base",manifest.head===head&&manifest.base===base);
C("frozen exact scope",P("controls/scope.json").sha256===sh&&scope.status==="FROZEN"&&scope.activation_base===base&&!Object.hasOwn(scope,"source_commit")&&eq(scope.source_commits,origins));
C("fixed original engine",eq(P("controls/prepare_h_prefix_native_gate.py"),{bytes:78819,sha256:"6a9ac9ee29a711c116c957dc738d6d05c25aa020bf59b069927add0e4024a447"}));
C("actual run/attempt/head",identity.source_commit===head&&identity.github_run_id==="51787566354"&&identity.github_run_attempt==="1"&&identity.github_job==="standalone");
C("standalone no canonical ledger",identity.mode==="standalone"&&!identity.canonical_verifier_invoked&&!identity.canonical_ledger_written&&identity.full_cohort_acceptance_present===true);
C("no failure-phase member",!records.some(r=>/^phase-.*-failure\.json$/.test(r.path)));
const targets=[
  {
    "module": "P196.Direct196Overflow.HPrefixFourteenRoom",
    "source_commit": "f2d840611069e5a7ec16ba927a4bd6b4783549ff",
    "source_bytes": 4477,
    "source_sha256": "bdb7db35b70c361146a53f41d9d0c06cf09d9de4d9edcd33404f36541255b9cc",
    "source_git_blob": "df67a7363518ed5d1a48a43c77b2f44965382b95",
    "audit_bytes": 1120,
    "audit_sha256": "9922166c99bc5585ff0dd319bd7202a56a713577df9992a529630778d7262e10",
    "audit_git_blob": "718385602c3dc57002b58e8963261875ebf9cdc2",
    "imports": [
      "P196.Agent107FoldedTransducer.Agent107TransducerDefs"
    ],
    "endpoints": [
      "Direct196Overflow.HPrefixFourteenRoom.actual_state_fourteen_prefix_room",
      "Direct196Overflow.HPrefixFourteenRoom.earlier_a_fourteen_prefix_room"
    ]
  }
];
C("exact one-module two-endpoint count",scope.targets.length===1&&scope.new_module_count===1&&scope.new_endpoint_count===2);
targets.forEach((t,i)=>{for(const[k,v]of Object.entries(t))C("target"+i+" frozen "+k,eq(scope.targets[i][k],v));});


C("actual accepted old context",P("dependency-context.json").sha256===ch&&context.head===head&&context.scope_sha256===sh&&context.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT");
C("zero old native/context synthesis",context.old_module_count===5&&Object.keys(context.dependencies).length===5&&context.old_builds===0&&context.old_replays===0&&context.new_tool_builds===0&&context.source_object_files===10&&context.lake_trace_synthesized===false&&context.ledger_written===false&&inventory.original_dependency_native_calls===0);
C("original closure identity",context.closure_sha256===P("controls/minimal-dependency-closure.json").sha256&&context.closure_sha256==="1ac7303e58c52d9992801e05e57f22d060b84a331a983b1f5714b9b07130fe00");
C("original intake identity",context.intake_sha256===P("controls/INTAKE.json").sha256&&context.intake_sha256==="37d0fc794b36079782ac4bd4d0d277dd13a6d207c026d5934c96a7f8171ec9a9");
for(const k of["lean","checker"])C("original executable hash "+k,context.toolchain[k].sha256===closure.toolchain[k].sha256);
C("original checker source",context.checker_source_commit===closure.runtime.checker_commit&&context.checker_source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
C("exact standard imports",eq(context.standard_imports.map(x=>x.module).sort(),closure.standard_imports.map(x=>x.module).sort()));
for(const p of closure.standard_imports)C("standard import "+p.module,context.standard_imports.find(x=>x.module===p.module)?.sha256===p.sha256);
C("original project closure",eq(closure.modules.map(x=>x.module),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Agent119EightFamilies.TemporalResidues","P196.Actual196NongrowthAdjacency.OuterElevenNineHundredControls","P196.Agent107FoldedTransducer.Agent107TransducerDefs"])&&eq(scope.selected_old_modules,closure.modules.map(x=>x.module)));
for(const p of closure.modules){const a=context.dependencies[p.module];C("original source/object pins "+p.module,a.source.bytes===p.source_bytes&&a.source.sha256===p.source_sha256&&a.object.bytes===p.object_bytes&&a.object.sha256===p.object_sha256);for(const k of["source","object"])C("old context unchanged "+p.module+" "+k,eq(inventory.files[a[k+"_relative_path"]],a[k]));}
C("authentic original92 archive",eq(P("original-inputs/original92-actual-evidence.tar.gz"),{bytes:5577941,sha256:"2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8"}));
const objects={},stages=[],accepted=[],names=targets.map(t=>t.module).sort(),flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
for(let i=0;i<1;i++){
const t=targets[i],prefix=String(i+1).padStart(2,"0"),rel=t.module.replace(/\./g,"/");
for(const p of["original-target-inputs/"+t.module+"/source.lean.txt","actual-target-files/"+rel+".lean"])C("exact original source "+p,eq(P(p),{bytes:t.source_bytes,sha256:t.source_sha256}));
C("exact source Git blob "+t.module,M["actual-target-files/"+rel+".lean"].git_blob===t.source_git_blob);
for(const p of["original-target-inputs/"+t.module+"/audit.lean.txt","actual-imported-audits/ImportedAudit"+(i+1)+".lean.txt","ImportedAudit"+(i+1)+".lean.txt"])C("exact full audit "+p,eq(P(p),{bytes:t.audit_bytes,sha256:t.audit_sha256}));
for(const kind of["compile","replay","audit"]){
const name=prefix+"-"+kind,r=J("stages/"+name+".json");
C(name+" kind/module/status",r.kind===kind&&r.module===t.module&&r.status==="PASS");
C(name+" successful process",r.returncode===0&&r.timed_out===false&&r.interrupted===false&&r.failure===null&&r.warning_seen===false);
C(name+" context identity",r.dependency_context_sha256===ch);
C(name+" exact direct import set",eq(Object.keys(r.direct_dependency_bindings).sort(),t.imports.slice().sort()));
for(const dep of t.imports)C(name+" exact original import "+dep,eq(r.direct_dependency_bindings[dep],context.dependencies[dep].object));
C(name+" bound executable",r.command[0]===context.toolchain[kind==="replay"?"checker":"lean"].path);
if(kind==="replay")C(name+" official same-object command",eq(r.command,[context.toolchain.checker.path,"-v",t.module]));
else{C(name+" strict flags",eq(r.command.slice(1,5),flags));C(name+" exact source/audit command",eq(r.command.slice(5),kind==="compile"?["-o",rel+".olean",rel+".lean"]:["ImportedAudit"+(i+1)+".lean"]));}


C(name+" one CPU memory/time caps",Array.isArray(r.cpu_affinity)&&r.cpu_affinity.length===1&&r.address_space_limit_bytes===8589934592&&r.aggregate_wall_seconds<=1200);
C(name+" exact Lean context environment",r.environment.LEAN_PATH===r.cwd&&r.environment.LEAN_NUM_THREADS==="1"&&r.environment.KERNEL_REPLAY_JOBS==="1"&&r.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&context.toolchain.lean.path===r.environment.LEAN_SYSROOT+"/bin/lean"&&r.environment.PATH===r.environment.LEAN_SYSROOT+"/bin:/bin:/usr/bin");
for(const k of["source_hashes_before","source_hashes_after","object_hashes_before","object_hashes_after"])C(name+" exact target map "+k,eq(Object.keys(r[k]).sort(),names));
C(name+" original source bytes unchanged",eq(r.source_hashes_before,r.source_hashes_after)&&targets.every(e=>r.source_hashes_before[e.module]===e.source_sha256));
for(const m of names)if(kind!=="compile"||m!==t.module)C(name+" preserved object "+m,eq(r.object_hashes_before[m],r.object_hashes_after[m]));
if(kind==="compile"){C(name+" absent fresh target before compile",r.object_hashes_before[t.module]===null);objects[t.module]=r.object_hashes_after[t.module];}
else C(name+" exact compiled object replay/audit",eq(r.object_hashes_before[t.module],objects[t.module])&&eq(r.object_hashes_after[t.module],objects[t.module]));
C(name+" exact raw log",P("logs/"+name+".log").sha256===r.log_sha256);
stages.push({name,path:"stages/"+name+".json",receipt:r});
}
const a=J("accepted-modules/"+t.module+".json");
C(t.module+" authentic module acceptance",a.status==="STANDALONE_ACCEPTED_MODULE"&&a.module===t.module&&a.source_commit===head&&a.original_source_packet_commit===scope.source_commits[t.module]&&a.original_source_packet_commit===t.source_commit&&a.source_bytes===t.source_bytes&&a.source_sha256===t.source_sha256);
C(t.module+" exact endpoint/type count",eq(a.endpoints,t.endpoints)&&a.explicit_imported_types===t.endpoints.length);
C(t.module+" original produced object bytes",eq(P("actual-target-files/"+rel+".olean"),a.object)&&eq(a.object,objects[t.module]));
C(t.module+" original checker/context",eq(a.checker,context.toolchain.checker)&&a.dependency_context_sha256===ch);
C(t.module+" original null trace/key",a.trace===null&&a.canonical_replay_key===null&&a.canonical_verifier_invoked===false&&a.ledger_written===false);
C(t.module+" zero original rebuild/replay/credit",a.old_module_builds===0&&a.old_module_replays===0&&a.old_mathematical_credit===0);
C(t.module+" exact stage order",eq(a.stage_receipts.map(x=>x.name),["compile","replay","audit"].map(k=>prefix+"-"+k)));
for(const q of a.stage_receipts)C(t.module+" exact raw receipt "+q.name,q.status==="PASS"&&P("stages/"+q.name+".json").sha256===q.sha256);
C(t.module+" exact axiom endpoint set",eq(Object.keys(a.observed_axioms).sort(),t.endpoints.slice().sort()));
for(const kind of["compile","audit"]){
const log=texts["logs/"+prefix+"-"+kind+".log"],parsed={};
for(const m of log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)){C("unique "+kind+" axiom query "+m[1],!Object.hasOwn(parsed,m[1]));parsed[m[1]]=m[2].split(",").map(s=>s.trim()).filter(Boolean).sort();}
for(const m of log.matchAll(/'([^']+)' does not depend on any axioms/g)){C("unique "+kind+" empty axiom query "+m[1],!Object.hasOwn(parsed,m[1]));parsed[m[1]]=[];}
C(t.module+" "+kind+" exact actual axioms",eq(Object.keys(parsed).sort(),t.endpoints.slice().sort())&&t.endpoints.every(e=>eq(parsed[e],a.observed_axioms[e])&&parsed[e].every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
C(t.module+" "+kind+" no failed/unsafe diagnostic",!/\bsorryAx\b|\badmit\b|\bwarning:|\berror:/.test(log));
}
accepted.push(a);
}
const full=J("accepted-targets.json"),attempt=J("native-attempt-result.json");
C("full original cohort identity",full.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&full.source_commit===head&&!Object.hasOwn(full,"original_source_packet_commit")&&eq(full.original_source_packet_commits,origins)&&eq(Object.keys(full.original_source_packet_commits).sort(),Object.keys(full.modules).sort())&&full.scope_sha256===sh&&full.dependency_context_sha256===ch);
C("exact full one/two counts",Object.keys(full.modules).length===1&&full.endpoint_count===2&&full.explicit_imported_types===2&&full.strict_compilations===1&&full.official_same_object_replays===1&&full.native_processes===3);
for(const a of accepted)C("whole receipt matches module "+a.module,eq(full.modules[a.module],a));
C("whole original context preservation",full.old_source_object_files_unchanged===10&&full.old_module_builds===0&&full.old_module_replays===0&&full.old_mathematical_credit===0);
C("honest standalone cache provenance",full.canonical_verifier_invoked===false&&full.canonical_replay_ledger_used===false&&full.new_trace_files===0&&full.new_ledger_entries===0&&full.new_tool_builds===0);
C("overall native time cap",full.aggregate_wall_seconds<=1200&&attempt.aggregate_wall_seconds<=1200);
C("exact original completion objects",attempt.status==="STANDALONE_ACCEPTED_ALL_TARGETS"&&attempt.native_stage_count===3&&eq(attempt.completed_modules,targets.map(t=>t.module))&&eq(attempt.produced_objects,objects));
C("exact attempt receipt sequence",eq(attempt.receipts,accepted.flatMap(a=>a.stage_receipts)));
return{status:"ORIGINAL_STANDALONE_H2_ONE_TWO_ACCEPTANCE_BOUND",checks,source_commit:head,activation_base:base,run_id:51787566354,job_id:160101142417,run_attempt:1,scope_sha256:sh,context_sha256:ch,accepted_modules:accepted,native_stages:stages,scope,context,acceptance:full,attempt,old_proof_credit:0,new_native_commands:0};
}

function verifyOriginalStartedStages(result,texts){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 for(const s of result.native_stages){
  const start=JSON.parse(texts["stages/"+s.name+".started.json"]);
  for(const k of["command","cwd","environment","module","kind","source_hashes_before","object_hashes_before","direct_dependency_bindings"]){
   const pass=JSON.stringify(canon(start[k]))===JSON.stringify(canon(s.receipt[k]));
   result.checks.push({name:s.name+" original started binding "+k,pass});if(!pass)throw Error("Original started mismatch "+s.name+" "+k);
  }
  const t=result.scope.targets.find(t=>t.module===s.receipt.module),pass=start.source_sha256===t.source_sha256&&start.timeout_seconds>0&&start.timeout_seconds<=1200;
  result.checks.push({name:s.name+" original started source/timeout",pass,detail:{timeout_seconds:start.timeout_seconds,source_sha256:start.source_sha256}});if(!pass)throw Error("Original started source/timeout");
 }
 return result;
}


function verifyH2SpecificBindings(result, records, texts, expected, originalAPIs, rootOriginal) {
  const M = Object.fromEntries(records.map(r=>[r.path,r]));
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const C=(name,pass,detail=null)=>{result.checks.push({name,pass:!!pass,detail});if(!pass)throw Error("H2 binding: "+name);};
  const J=p=>{C("verified original JSON "+p,!!M[p]?.verified&&typeof texts[p]==="string");return JSON.parse(texts[p]);};
  const pin=p=>({bytes:M[p].bytes,sha256:M[p].sha256,git_blob:M[p].git_blob});
  const source=texts[expected.actual_source_path],audit=texts[expected.actual_imported_audit_path],accepted=result.accepted_modules[0];
  const {run,job,artifact}=originalAPIs;
  C("original native API run success",run.id===expected.original.run_id&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success");
  C("original native API branch/head",run.head_branch===expected.original_native_branch&&run.head_sha===expected.native_source_commit);
  C("original native API job",job.id===expected.original.job_id&&job.run_id===run.id&&job.head_sha===run.head_sha&&job.status==="completed"&&job.conclusion==="success");
  C("original native API completed steps",job.steps.every(s=>s.status==="completed"&&s.conclusion==="success"));
  C("original direct evidence API artifact",artifact.id===expected.original.artifact_id&&artifact.size_in_bytes===expected.original.artifact_bytes&&artifact.digest==="sha256:"+expected.original.artifact_sha256);
  C("artifact belongs to same original native run",artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.workflow_run.head_branch===run.head_branch);
  C("root original acceptance scope",eq(rootOriginal.frozen_scope,result.scope)&&rootOriginal.checks_failed===0&&rootOriginal.checks_passed===21);
  C("root original source/audit preserved",rootOriginal.source.content===source&&rootOriginal.audit.content===audit);
  C("expected recorded target object",eq(accepted.object,expected.object));
  C("expected context and checker",result.context_sha256===expected.dependency_context_sha256&&eq(accepted.checker,expected.checker));
  C("expected exact axiom sets",eq(accepted.observed_axioms,expected.observed_axioms));
  C("expected exact original stage receipt pins",eq(accepted.stage_receipts,expected.stage_receipts));
  C("expected exact imported endpoint set",eq(accepted.endpoints,expected.endpoints));
  const sourceImports=[...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
  C("one actual project direct import",eq(sourceImports,expected.source_origin.imports));
  C("actual and retained context distinction",eq(result.scope.actual_project_dependency_closure,expected.actual_project_dependencies)&&eq(result.scope.unused_retained_context,expected.unused_retained_context));
  C("exact target audit Git identity",pin(expected.actual_imported_audit_path).git_blob===expected.source_origin.audit_git_blob);
  const examples=[...audit.matchAll(/example([\s\S]*?) := by\s*\n\s*exact ([^\s]+)([^\n]*)/g)];
  C("exact two full imported examples",examples.length===2);
  for (let i=0;i<expected.endpoints.length;i++) {
    const endpoint=expected.endpoints[i],short=endpoint.split(".").pop(),declaration=expected.full_expanded_types[short];
    const start=source.indexOf("theorem "+short+"\n"),end=source.indexOf(" := by",start);
    C("exact complete original public type "+short,start>=0&&end>start&&source.slice(start,end)===declaration);
    C("full imported example type "+short,examples[i][1]===declaration.slice(("theorem "+short).length));
    C("full imported application "+short,examples[i][2]===endpoint&&examples[i][3].trim()===(i===0?"q W m j hzero hnines hfourteen":"q LD m j hzero hnines hfourteen"));
  }
  for (const [name,body] of [["source",source],["audit",audit]]) {
    const queries=[...body.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]);
    C("exact original "+name+" axiom-query inventory",eq(queries,expected.endpoints));
  }
  for (const stage of result.native_stages) {
    const copied=rootOriginal.original_receipts.find(r=>r.name===stage.name);
    C(stage.name+" identical original root-log receipt",!!copied&&eq(Object.fromEntries(Object.entries(copied).filter(([k])=>k!=="name")),stage.receipt));
  }
  const copiedModule=rootOriginal.original_receipts.find(r=>r.name==="R95_DEEPER_CONTROLS4_MODULE_ACCEPTED");
  C("identical original emitted module receipt",!!copiedModule&&eq(Object.fromEntries(Object.entries(copiedModule).filter(([k])=>k!=="name")),accepted));
  C("no target trace synthesized",!records.some(r=>r.path.startsWith("actual-target-files/P196/Direct196Overflow/HPrefixFourteenRoom.")&&r.path.endsWith(".trace")));
  const imp=J("original-defs-import.json"),custody=J("original-defs-custody/original-defs-custody-binding.json"),prior=J("original-defs-custody/original-defs-independent-intake.json");
  const module="P196.Agent107FoldedTransducer.Agent107TransducerDefs",dep=result.context.dependencies[module];
  C("Defs restoration status",imp.status==="REUSED_ORIGINAL_FULL92_ACCEPTANCE_WITH_CACHED_GLOBAL2_BYTES"&&imp.module===module);
  C("Defs no new native credit",imp.new_compilations===0&&imp.new_replays===0&&imp.new_mathematical_credit===0&&imp.ledger_written===false&&imp.global2_fresh_acceptance===false);
  C("original Global2 cached/unselected status",imp.global2_original_module_record.current_gate_kernel_acceptance===false&&imp.global2_original_module_record.selected_by_report===false&&imp.global2_original_module_record.fresh_replay_status==="not_claimed"&&imp.global2_original_module_record.verification_status==="present_unselected_cache_object");
  C("original Defs custody intentionally not fresh acceptance",custody.global2_fresh_acceptance===false&&custody.fresh_native_execution===0&&custody.mathematical_acceptance===null);
  C("completed original Defs intake reused",prior.checks_passed===986&&prior.checks_failed===0&&prior.global2_fresh_acceptance_claimed===false&&M["original-defs-custody/original-defs-independent-intake.json"].sha256==="21412b7d4cbe51a614c5790aee89692eabc36f4a0ac0076e211d5b6de9bf2244");
  C("exact original full92 report bytes",eq(pin("original-defs-custody/full92-verification.original.json"),{bytes:4009636,sha256:"8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d",git_blob:"fe957dc781a172e73ced728f21e2f10a62d5a337"}));
  C("separate full92 accepted source/key",imp.original_full92_source_commit==="92af573a93dc23479019fd189ca711318fb086a1"&&imp.original_accepted_key==="b9d2a77fc72041cae63204ffe9067debb8e524045e0b64fe9a8f3775ae783686"&&custody.separate_prior_full92_recorded_acceptance.accepted_module_key===imp.original_accepted_key&&custody.computed_original_byte_key===imp.original_accepted_key);
  for (const kind of ["source","object"]) {
    const ext=kind==="source"?"lean":"olean",p="original-defs-members/lean/P196/Agent107FoldedTransducer/Agent107TransducerDefs."+ext;
    C("same original Defs "+kind+" in H2 context",M[p].bytes===dep[kind].bytes&&M[p].sha256===dep[kind].sha256);
  }
  C("historical Defs trace preserved only as evidence",imp.original_trace_kept_as_evidence_only===true&&M["original-import-traces/P196.Agent107FoldedTransducer.Agent107TransducerDefs.trace"].sha256===imp.original_trace_sha256&&imp.original_trace_sha256==="77f85669fa3f085a1596aacc26a95d79d56eb40e29a4d2382697f1755b866db1");
  C("H2 target trace/key genuinely null",accepted.trace===null&&accepted.canonical_replay_key===null);
  C("retained context still has zero original native calls",result.context.old_builds===0&&result.context.old_replays===0&&result.context.new_tool_builds===0);
  return result;
}
function reviewOriginalH2Evidence(records,texts,expected,originalAPIs,rootOriginal) {
  const result=reviewH2Native(records,texts);
  verifyOriginalStartedStages(result,texts);
  return verifyH2SpecificBindings(result,records,texts,expected,originalAPIs,rootOriginal);
}
