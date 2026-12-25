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

function reviewRaw3PartialNative(records,texts){
const checks=[],M=Object.fromEntries(records.map(r=>[r.path,r]));
const C=(n,b,d=null)=>{checks.push({name:n,pass:!!b,detail:d});if(!b)throw Error("Original native evidence: "+n);};
const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const P=p=>{C("verified bytes "+p,!!M[p]?.verified);return{bytes:M[p].bytes,sha256:M[p].sha256};};
const J=p=>{P(p);C("original text "+p,typeof texts[p]==="string");return JSON.parse(texts[p]);};
const head="0578db3144b3f2e985ebad0a0054e2cff1067f94",base="3d15f272610a7b0fc0d7c06a064b0abc7420b466",sh="4e13abda622bb32442ef3b6eb2247aa78c0e8458cd5b1da9b522f91701993182";
const origins={"P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveFutureArithmetic":"4f94429712ba7b515d68425668f1192da5dd9a31","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveIncomingArithmetic":"3e159d8612e34c43342d9feaa538176fc107a525","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSixArithmetic":"1d66f38ef8b50035fe75f76347f97f1a52080dba","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic":"d450983856f7a337c736129833c13693c1afc52d"};
// No execution outcome, object pin, axiom set, or context receipt is predicted here.
// This acceptance validator requires the actual original verified archive members.
const scope=J("controls/scope.json"),identity=J("actual-run-identity.json"),context=J("dependency-context.json"),closure=J("controls/minimal-dependency-closure.json"),inventory=J("actual-context-inventory.json"),manifest=J("artifact-bindings.json");
const ch=P("dependency-context.json").sha256;
C("original head/base",manifest.head===head&&manifest.base===base);
C("frozen exact scope",P("controls/scope.json").sha256===sh&&scope.status==="FROZEN"&&scope.activation_base===base&&!Object.hasOwn(scope,"source_commit")&&eq(scope.source_commits,origins));
C("fixed original engine",eq(P("controls/prepare_fifth_tuple_cover_arithmetic4_gate.py"),{bytes:61410,sha256:"d3490b77b12630cd655221520fbaa8e5a09a7b04765eed1a56035be2cbe0a71b"}));
C("actual run/attempt/head",identity.source_commit===head&&identity.github_run_id==="51778166002"&&identity.github_run_attempt==="1"&&identity.github_job==="standalone");
C("standalone no canonical ledger",identity.mode==="standalone"&&!identity.canonical_verifier_invoked&&!identity.canonical_ledger_written&&identity.full_cohort_acceptance_present===false);
C("only original execute failure phase",eq(records.filter(r=>/^phase-.*-failure\.json$/.test(r.path)).map(r=>r.path),["phase-execute-failure.json"])&&!M["accepted-targets.json"]);
const targets=[
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveFutureArithmetic",
    "source_commit": "4f94429712ba7b515d68425668f1192da5dd9a31",
    "source_bytes": 3905,
    "source_sha256": "1d9d78242e55a612d0e922b17185d2584352a68360c2144381986a90ed9134cb",
    "source_git_blob": "c25a5c5039fdaad5637eddf0d98e2dce97e0a61f",
    "audit_bytes": 1021,
    "audit_sha256": "ebf1ee914f94f67fee5b623f421b8b056bcf83c3c6fabd09d8103e018387e62f",
    "audit_git_blob": "504ed287610946c88bdfea9da3a0d4dd703d4c8c",
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveFutureArithmetic.fourth_five_future_fifth_support"
    ]
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveIncomingArithmetic",
    "source_commit": "3e159d8612e34c43342d9feaa538176fc107a525",
    "source_bytes": 15036,
    "source_sha256": "bad6894f8486df26a465f8a2c70a268c4cf08c5763caa94d38b6aaf806389187",
    "source_git_blob": "8f778862536eb9c81befcb4cd287f4829b45fb26",
    "audit_bytes": 2597,
    "audit_sha256": "79cbbde16d3b5daddd37ecc759df5287dfe06b3b9b96b26e9ea08816d74ab259",
    "audit_git_blob": "66c6fd8e1762d059ce37ed4f6e34f812ca48bdec",
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveIncomingArithmetic.fourth_five_two_six_incoming_profile",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveIncomingArithmetic.fourth_five_nine_incoming_profile"
    ]
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSixArithmetic",
    "source_commit": "1d66f38ef8b50035fe75f76347f97f1a52080dba",
    "source_bytes": 4807,
    "source_sha256": "18c80e4a2d4f07cfa35d565bfa5aaffbe8bfe280077b74af23f6761a7f35f37f",
    "source_git_blob": "30dd5e01fe3df152b536ef5d62a0b00a19f37ed2",
    "audit_bytes": 1260,
    "audit_sha256": "692780532bb38422f96bf67216f1ae64ea9543cf3cbd17f8def25c7a0dd1a4d8",
    "audit_git_blob": "b3ba14fd094b7795634b4bcba57d2f6863564c9f",
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSixArithmetic.fourth_six_fifth_joint_support"
    ]
  }
];
C("exact original four-module ten-endpoint scope",scope.targets.length===4&&scope.new_module_count===4&&scope.new_endpoint_count===10&&scope.native_stage_count===12);
targets.forEach((t,i)=>{for(const[k,v]of Object.entries(t))C("target"+i+" frozen "+k,eq(scope.targets[i][k],v));});


C("actual accepted old context",P("dependency-context.json").sha256===ch&&context.head===head&&context.scope_sha256===sh&&context.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT");
C("zero old native/context synthesis",context.old_module_count===4&&Object.keys(context.dependencies).length===4&&context.old_builds===0&&context.old_replays===0&&context.new_tool_builds===0&&context.source_object_files===8&&context.lake_trace_synthesized===false&&context.ledger_written===false&&inventory.original_dependency_native_calls===0);
C("original closure identity",context.closure_sha256===P("controls/minimal-dependency-closure.json").sha256&&context.closure_sha256==="2f2fa1726265bbcb789ebdf44207c999ae2693f0d157222b783d818dedfcdb15");
C("original intake identity",context.intake_sha256===P("controls/INTAKE.json").sha256&&context.intake_sha256==="c0dc4be1ade556f09019c0c24454cf715fcdb32eeab0ef46dd72cba53ca97921");
for(const k of["lean","checker"])C("original executable hash "+k,context.toolchain[k].sha256===closure.toolchain[k].sha256);
C("original checker source",context.checker_source_commit===closure.runtime.checker_commit&&context.checker_source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
C("exact standard imports",eq(context.standard_imports.map(x=>x.module).sort(),closure.standard_imports.map(x=>x.module).sort()));
for(const p of closure.standard_imports)C("standard import "+p.module,context.standard_imports.find(x=>x.module===p.module)?.sha256===p.sha256);
C("original project closure",eq(closure.modules.map(x=>x.module),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Agent119EightFamilies.TemporalResidues","P196.Actual196NongrowthAdjacency.OuterElevenNineHundredControls"])&&eq(scope.selected_old_modules,closure.modules.map(x=>x.module)));
for(const p of closure.modules){const a=context.dependencies[p.module];C("original source/object pins "+p.module,a.source.bytes===p.source_bytes&&a.source.sha256===p.source_sha256&&a.object.bytes===p.object_bytes&&a.object.sha256===p.object_sha256);for(const k of["source","object"])C("old context unchanged "+p.module+" "+k,eq(inventory.files[a[k+"_relative_path"]],a[k]));}
C("authentic original92 archive",eq(P("original-inputs/original92-actual-evidence.tar.gz"),{bytes:5577941,sha256:"2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8"}));
const objects={},stages=[],accepted=[],names=scope.targets.map(t=>t.module).sort(),flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
for(let i=0;i<3;i++){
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
C(name+" original source bytes unchanged",eq(r.source_hashes_before,r.source_hashes_after)&&scope.targets.every(e=>r.source_hashes_before[e.module]===e.source_sha256));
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
const failedTarget={"module":"P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic","source_commit":"d450983856f7a337c736129833c13693c1afc52d","source_bytes":28858,"source_sha256":"dbb67cc7897d7bf4c2b65db3a44783f42f551218574eb7d52520176d8c3331c0","source_git_blob":"cce94bca09c2649cd2d5cc563054e36d947d5884","audit_bytes":8386,"audit_sha256":"2c172ca7b5d0ce3d9b0282a5114830d9e3330a45f4c03e05a6a0bb4af3b5f221","audit_git_blob":"958f71789305f6178834ca1b0e2116f1b9f77289","imports":["P196.Foundations.LychrelDigitSums"],"endpoints":["P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.future_fifth_support","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_two_fifth_tuple_cover","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_six_fifth_tuple_cover","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_four_fifth_tuple_cover","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_eight_fifth_tuple_cover","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleNineArithmetic.initial_nine_fifth_tuple_cover"]};
for(const[k,v]of Object.entries(failedTarget))C("failed original Q9 frozen "+k,eq(scope.targets[3][k],v));
const bad=failedTarget.module,badrel=bad.replace(/\./g,"/"),failure=J("phase-execute-failure.json"),failed=J("stages/04-compile.json"),attempt=J("native-attempt-result.json");
C("genuine failed execution phase",failure.status==="FAILED"&&failure.phase==="execute"&&failure.source_commit===head&&failure.canonical_verifier_invoked===false&&failure.message==="04-compile failed; actual evidence retained");
C("original Q9 failed compile status",failed.status==="FAILED"&&failed.module===bad&&failed.kind==="compile"&&failed.returncode===1&&failed.failure==="integrity: AssertionError: "&&failed.timed_out===false&&failed.interrupted===false&&failed.warning_seen===false);
C("failed compile original receipt pin",P("stages/04-compile.json").sha256==="d12d060f05f210b1e3eeb3e3c4f00a8ab0217119dec6c1ab38ecf6783dfce746");
C("failed compile original context",failed.dependency_context_sha256===ch);
C("failed compile exact original direct imports",eq(Object.keys(failed.direct_dependency_bindings).sort(),failedTarget.imports.slice().sort())&&failedTarget.imports.every(d=>eq(failed.direct_dependency_bindings[d],context.dependencies[d].object)));
C("failed compile exact original command",eq(failed.command,[context.toolchain.lean.path,...flags,"-o",badrel+".olean",badrel+".lean"]));
C("failed compile unchanged resource bounds",Array.isArray(failed.cpu_affinity)&&failed.cpu_affinity.length===1&&failed.address_space_limit_bytes===8589934592&&failed.elapsed_seconds>=0&&failed.elapsed_seconds<=1200&&failed.aggregate_wall_seconds<=1200);
C("failed compile exact environment",failed.environment.LEAN_PATH===failed.cwd&&failed.environment.LEAN_NUM_THREADS==="1"&&failed.environment.KERNEL_REPLAY_JOBS==="1"&&failed.environment.KERNEL_REPLAY_BATCH_SIZE==="1"&&context.toolchain.lean.path===failed.environment.LEAN_SYSROOT+"/bin/lean"&&failed.environment.PATH===failed.environment.LEAN_SYSROOT+"/bin:/bin:/usr/bin");
for(const k of["source_hashes_before","source_hashes_after","object_hashes_before","object_hashes_after"])C("failed compile exact target map "+k,eq(Object.keys(failed[k]).sort(),names));
C("all original sources unchanged through failure",eq(failed.source_hashes_before,failed.source_hashes_after)&&scope.targets.every(t=>failed.source_hashes_before[t.module]===t.source_sha256));
C("accepted objects unchanged through failed Q9",targets.every(t=>eq(failed.object_hashes_before[t.module],objects[t.module])&&eq(failed.object_hashes_after[t.module],objects[t.module])));
C("original Q9 object absent",failed.object_hashes_before[bad]===null&&failed.object_hashes_after[bad]===null&&!M["actual-target-files/"+badrel+".olean"]);
for(const p of["original-target-inputs/"+bad+"/source.lean.txt","actual-target-files/"+badrel+".lean"])C("exact failed original source "+p,eq(P(p),{bytes:failedTarget.source_bytes,sha256:failedTarget.source_sha256})&&M[p].git_blob===failedTarget.source_git_blob);
for(const p of["original-target-inputs/"+bad+"/audit.lean.txt","actual-imported-audits/ImportedAudit4.lean.txt","ImportedAudit4.lean.txt"])C("exact failed original prepared audit "+p,eq(P(p),{bytes:failedTarget.audit_bytes,sha256:failedTarget.audit_sha256})&&M[p].git_blob===failedTarget.audit_git_blob);
C("failed Q9 has no accepted-module receipt",!M["accepted-modules/"+bad+".json"]);
for(const kind of["replay","audit"])for(const p of["stages/04-"+kind+".json","stages/04-"+kind+".started.json","logs/04-"+kind+".log"])C("original Q9 never started "+p,!M[p]);
C("failed Q9 original log identity",P("logs/04-compile.log").sha256===failed.log_sha256&&failed.log_sha256==="77b899c4b58f691fcce67f9100072b20bc06da67eb97fcac2249fcb0b1359077");
C("failed Q9 original errors preserved",texts["logs/04-compile.log"].includes(".lean:98:16: error: omega")&&texts["logs/04-compile.log"].includes(".lean:104:2: error: omega"));
C("no whole-cohort success synthesized",!M["accepted-targets.json"]&&identity.full_cohort_acceptance_present===false);
C("three modules four endpoints accepted only",accepted.length===3&&accepted.reduce((n,a)=>n+a.endpoints.length,0)===4);
C("original failed attempt exact completion",attempt.status==="FAILED"&&attempt.native_stage_count===10&&eq(attempt.completed_modules,targets.map(t=>t.module))&&eq(attempt.produced_objects,objects));
const receipts=accepted.flatMap(a=>a.stage_receipts);
C("original nine passed plus one failed receipts",eq(attempt.receipts,[...receipts,{name:"04-compile",sha256:P("stages/04-compile.json").sha256,status:"FAILED"}]));
C("overall original native time bound",attempt.aggregate_wall_seconds>=failed.aggregate_wall_seconds&&attempt.aggregate_wall_seconds<=1200);
stages.push({name:"04-compile",path:"stages/04-compile.json",receipt:failed});
return{status:"ORIGINAL_PARTIAL_RAW3_THREE_FOUR_ACCEPTANCE_BOUND",checks,source_commit:head,activation_base:base,run_id:51778166002,job_id:160071124546,run_attempt:1,scope_sha256:sh,context_sha256:ch,accepted_modules:accepted,native_stages:stages,scope,context,acceptance:null,cohort_receipt:null,attempt,failed_original:{module:bad,source:failedTarget,receipt:failed,log:texts["logs/04-compile.log"],object:null,accepted:false,replay_started:false,audit_started:false},old_proof_credit:0,new_native_commands:0};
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


function raw3BinderNames(header) {
  const names=[];let at=0;
  while(at<header.length) {
    while(/\s/.test(header[at]||""))at++;
    if(header[at]!== "(")break;
    let level=1,end=at+1;for(;end<header.length&&level;end++){if(header[end]==="(")level++;if(header[end]===")")level--;}
    if(level)throw Error("Unclosed original binder");
    const body=header.slice(at+1,end-1),colon=body.indexOf(":");
    if(colon<0)throw Error("Original binder has no type");
    const group=body.slice(0,colon).trim().split(/\s+/);
    if(!group.every(x=>/^[A-Za-z_][A-Za-z0-9_']*$/.test(x)))throw Error("Unexpected original binder name");
    names.push(...group);at=end;
  }
  while(/\s/.test(header[at]||""))at++;
  if(header[at]!==":")throw Error("Original public result boundary");
  return names;
}
function verifyRaw3SpecificBindings(result,records,texts,expected,originalAPIs,rootOriginal) {
  const M=Object.fromEntries(records.map(r=>[r.path,r]));
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const C=(name,pass,detail=null)=>{result.checks.push({name,pass:!!pass,detail});if(!pass)throw Error("Original raw3 binding: "+name);};
  const {run,job,artifact}=originalAPIs;
  C("original partial native API run",run.id===expected.original.run_id&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure"&&run.head_sha===expected.original.head_sha);
  C("original partial native branch",run.head_branch==="research/serotine95-mixed-prefix-20261224"&&run.head_branch===result.scope.activation_branch);
  C("original partial native API job",job.id===expected.original.job_id&&job.run_id===run.id&&job.status==="completed"&&job.conclusion==="failure"&&job.head_sha===run.head_sha);
  C("original direct evidence artifact",artifact.id===expected.original.artifact_id&&artifact.size_in_bytes===expected.original.artifact_bytes&&artifact.digest==="sha256:"+expected.original.artifact_sha256);
  C("artifact original head and run",artifact.workflow_run.id===run.id&&artifact.workflow_run.head_sha===run.head_sha&&artifact.workflow_run.head_branch===run.head_branch);
  C("authentic root original partition",rootOriginal.status==="THREE_ORIGINAL_MODULES_ACCEPTED_FOURTH_ORIGINAL_COMPILE_FAILED"&&rootOriginal.failed_module===expected.failed_original_Q9.module&&rootOriginal.failed_module_accepted===false);
  C("authentic root original 35 checks",rootOriginal.root_binding_checks.length===35&&rootOriginal.root_binding_checks.every(x=>x.pass===true));
  C("exact original root frozen scope",eq(rootOriginal.source_scope,result.scope));
  C("only expected original accepted subset",expected.accepted_module_count===3&&expected.accepted_endpoint_count===4&&expected.passed_stage_count===9&&expected.cohort_receipt===null);
  const allTypes=[];
  for(let i=0;i<expected.modules.length;i++) {
    const spec=expected.modules[i],a=result.accepted_modules[i],source=texts[spec.expected_source_member],audit=texts[spec.expected_imported_audit_member];
    C("original target index "+spec.module,spec.index===i+1);
    C("exact accepted original module "+spec.module,eq(a,spec.original_module_receipt)&&eq(a,rootOriginal.accepted_modules[i]));
    C("exact original accepted object "+spec.module,eq(a.object,spec.object));
    C("expected source and audit Git "+spec.module,M[spec.expected_source_member].git_blob===spec.original_source.source_git_blob&&M[spec.expected_imported_audit_member].git_blob===spec.original_source.audit_git_blob);
    C("exact original direct imports "+spec.module,eq([...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),spec.original_source.imports));
    C("direct imported target module "+spec.module,eq([...audit.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),[spec.module]));
    const examples=[...audit.matchAll(/^example\b([\s\S]*?) :=\s*\n\s+([A-Za-z0-9_.]+)([\s\S]*?)(?=\n\n(?:example|#)|$)/gm)];
    C("complete imported example count "+spec.module,examples.length===a.endpoints.length);
    const localTypes=[];
    for(let j=0;j<a.endpoints.length;j++) {
      const endpoint=a.endpoints[j],short=endpoint.split(".").pop(),start=source.indexOf("theorem "+short),end=source.indexOf(" := by",start);
      C("original public declaration exists "+endpoint,start>=0&&end>start);
      const declaration=source.slice(start,end),header=declaration.slice(("theorem "+short).length),example=examples[j];
      C("exact full imported header "+endpoint,example[1]===header&&example[2]===endpoint);
      const args=example[3].trim().split(/\s+/),binders=raw3BinderNames(header);
      C("exact full application argument order "+endpoint,eq(args,binders),{arguments:args.length});
      localTypes.push({endpoint,full_public_declaration:declaration,full_imported_type:example[1],original_application:example[2]+example[3],argument_count:args.length});
    }
    C("exact audit axiom queries "+spec.module,eq([...audit.matchAll(/^#print axioms ([^\n]+)$/gm)].map(m=>m[1]),a.endpoints));
    C("exact audit type queries "+spec.module,eq([...audit.matchAll(/^#check ([^\n]+)$/gm)].map(m=>m[1]),a.endpoints));
    C("original null target trace/key "+spec.module,a.trace===null&&a.canonical_replay_key===null&&!M[spec.expected_object_member.replace(/\.olean$/,".trace")]);
    allTypes.push({module:spec.module,types:localTypes});
  }
  for(const stage of result.native_stages) {
    const copied=rootOriginal.original_records.find(x=>x.record.name===stage.name);
    C("original root-log stage "+stage.name,!!copied&&eq(Object.fromEntries(Object.entries(copied.record).filter(([k])=>k!=="name")),stage.receipt));
  }
  const failed=expected.failed_original_Q9,originalFailure=Object.fromEntries(Object.entries(failed.compile_receipt).filter(([k])=>k!=="name"));
  C("exact original failed Q9 receipt",eq(originalFailure,result.failed_original.receipt));
  C("failed original Q9 remains unaccepted",failed.accepted===false&&failed.object===null&&failed.replay_started===false&&failed.audit_started===false&&failed.repair_source_included===false);
  C("original failed Q9 source never replaced",failed.source.source_commit==="d450983856f7a337c736129833c13693c1afc52d"&&failed.source.source_sha256==="dbb67cc7897d7bf4c2b65db3a44783f42f551218574eb7d52520176d8c3331c0"&&result.failed_original.source.source_commit===failed.source.source_commit);
  C("no successful whole-cohort record",result.acceptance===null&&result.cohort_receipt===null&&result.attempt.status==="FAILED"&&!M["accepted-targets.json"]);
  C("actual four old modules without new execution",result.context.old_module_count===4&&result.context.source_object_files===8&&result.context.old_builds===0&&result.context.old_replays===0&&result.context.new_tool_builds===0);
  result.full_expanded_types=allTypes;
  return result;
}
function reviewOriginalRaw3PartialEvidence(records,texts,expected,originalAPIs,rootOriginal) {
  const result=reviewRaw3PartialNative(records,texts);
  verifyOriginalStartedStages(result,texts);
  return verifyRaw3SpecificBindings(result,records,texts,expected,originalAPIs,rootOriginal);
}
