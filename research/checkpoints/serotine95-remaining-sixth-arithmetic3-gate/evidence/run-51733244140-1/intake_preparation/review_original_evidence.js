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

function reviewRemainingThreePartialNative(records,texts){
const checks=[],M=Object.fromEntries(records.map(r=>[r.path,r]));
const C=(n,b,d=null)=>{checks.push({name:n,pass:!!b,detail:d});if(!b)throw Error("Original native evidence: "+n);};
const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const P=p=>{C("verified bytes "+p,!!M[p]?.verified);return{bytes:M[p].bytes,sha256:M[p].sha256};};
const J=p=>{P(p);C("original text "+p,typeof texts[p]==="string");return JSON.parse(texts[p]);};
const head="5bf86e79eb305284351fb6a43a2e4cc77376e587",base="76e7bd24477b75a122a507827e239474efa1d49f",sh="61f96792197fa8e74c84d99dc212b8fa5bd8a14b6e23ed9e7f82d978fe01a703";
const origins={"P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineNineArithmetic":"a9adcc3e973cc5126be86e9be8afd7f102002950","P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineFourSixArithmetic":"fe99e94c84ee9b617b888f352452752db7e3bb3d","P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightArithmetic":"27f4841e2a4b7aa45379864816b60e7f0daab5b7"};
// Actual log/API observations constrain this original partial run; they are not raw receipts.
// This validator requires the complete actual original verified archive members and preserves failure.
const scope=J("controls/scope.json"),identity=J("actual-run-identity.json"),context=J("dependency-context.json"),closure=J("controls/minimal-dependency-closure.json"),inventory=J("actual-context-inventory.json"),manifest=J("artifact-bindings.json");
const ch=P("dependency-context.json").sha256;
C("original head/base",manifest.head===head&&manifest.base===base);
C("frozen exact scope",P("controls/scope.json").sha256===sh&&scope.status==="FROZEN"&&scope.activation_base===base&&!Object.hasOwn(scope,"source_commit")&&eq(scope.source_commits,origins));
C("fixed original engine",eq(P("controls/prepare_remaining_sixth_arithmetic3_gate.py"),{bytes:59947,sha256:"5a0db77643e65fdb4126c311c78fbcf0316d3582bf5415811e64b9be011bf22a"}));
C("actual run/attempt/head",identity.source_commit===head&&identity.github_run_id==="51733244140"&&identity.github_run_attempt==="1"&&identity.github_job==="standalone");
C("standalone no canonical ledger; no whole-cohort acceptance",identity.mode==="standalone"&&!identity.canonical_verifier_invoked&&!identity.canonical_ledger_written&&identity.full_cohort_acceptance_present===false);
C("only actual execute-failure phase",eq(records.filter(r=>/^phase-.*-failure\.json$/.test(r.path)).map(r=>r.path),["phase-execute-failure.json"]));
C("no synthetic whole-cohort receipt",!Object.hasOwn(M,"accepted-targets.json"));
const targets=[
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineNineArithmetic",
    "source_commit": "a9adcc3e973cc5126be86e9be8afd7f102002950",
    "source_bytes": 5647,
    "source_sha256": "4e0be8eab3c0009129f55773e316c08dfeba561b0911e3d3c0002a1866ad3b92",
    "source_git_blob": "380dd6f1bf7741bcdaf80fd79bb95fabd02833b6",
    "audit_bytes": 1783,
    "audit_sha256": "e3faa05bb697404238fd465dafaaa06a545ee42dab1fbc65614900774c44d9fd",
    "audit_git_blob": "858ec1e6fe6344e8b36d2a6f80e3ea0317bac72c",
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineNineArithmetic.nine_nine_sixth_equations_force_fifth_ne_seven"
    ]
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineFourSixArithmetic",
    "source_commit": "fe99e94c84ee9b617b888f352452752db7e3bb3d",
    "source_bytes": 5786,
    "source_sha256": "76b1c4676c4b99783510bef5eca3af9ff1857fc8e06d2aaed91d40fe320e832a",
    "source_git_blob": "c01d469a6a6a3c130650c9f7081cb53732e992c1",
    "audit_bytes": 1567,
    "audit_sha256": "763285fd711961a968d3ccc235ce53086cf8db0ebcd4666a864836320ef0b008",
    "audit_git_blob": "8913b449cd7534bf1237fb39c9940838cd074f20",
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineFourSixArithmetic.nine_four_six_equations_impossible"
    ]
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightArithmetic",
    "source_commit": "27f4841e2a4b7aa45379864816b60e7f0daab5b7",
    "source_bytes": 8932,
    "source_sha256": "4c23a4bef17c443481b8e45587819ef06bccd7272c81495a4af5154d93f5043a",
    "source_git_blob": "1d690decb5119195d3fac645869e509f552ecfc4",
    "audit_bytes": 1848,
    "audit_sha256": "f2586a2f13d09118a915bb3e3e289e8378940d62a273d6851bbc162511d4f4b4",
    "audit_git_blob": "7b7a4d5492c755c89fcb49c97a63f84bd3c21bf5",
    "imports": [
      "P196.Foundations.LychrelDigitSums"
    ],
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnFourEightArithmetic.four_eight_nine_fifth_not_six_seven_thirteen"
    ]
  }
];
C("exact original three-module three-endpoint intended count",scope.targets.length===3&&scope.new_module_count===3&&scope.new_endpoint_count===3&&scope.native_stage_count===9);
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
const objects={},stages=[],accepted=[],names=targets.map(t=>t.module).sort(),flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
for(let i=0;i<2;i++){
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
const acceptedTargets=targets.slice(0,2),failed=targets[2],badrel=failed.module.replace(/\./g,"/");
const observations=[
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineNineArithmetic",
    "object": {
      "bytes": 550528,
      "sha256": "1823af7a8ea456531c81df8d60aa3bfbe0f7a89f75a7a17eea9fd30b633b6c28"
    },
    "observed_axioms": {
      "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineNineArithmetic.nine_nine_sixth_equations_force_fifth_ne_seven": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ]
    },
    "stage_receipts": [
      {
        "name": "01-compile",
        "sha256": "4e99aa4dc595d232f8096188cd4ea31313e2333002bbb40cd0f6b675b629f898",
        "status": "PASS"
      },
      {
        "name": "01-replay",
        "sha256": "404e519de19e82eec07a4076c7682d286fd4b44d90574dbf41c8cced17a236db",
        "status": "PASS"
      },
      {
        "name": "01-audit",
        "sha256": "6fc4ca66fbd2a957b63ad6dd940ff91b389c6772180dcb607b2a4ebc900b5291",
        "status": "PASS"
      }
    ],
    "dependency_context_sha256": "73bbf27d5ab9c7b8c115b08225c1cb7ce2d49aad3b5c8d4f6bb75e2c53a2455a"
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineFourSixArithmetic",
    "object": {
      "bytes": 814000,
      "sha256": "d1a125a7a7fa267da009562f8591140b9ab004d5413ddad83f9a20e2de00186e"
    },
    "observed_axioms": {
      "P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineFourSixArithmetic.nine_four_six_equations_impossible": [
        "Classical.choice",
        "Quot.sound",
        "propext"
      ]
    },
    "stage_receipts": [
      {
        "name": "02-compile",
        "sha256": "800071ce51010f3d7e8c15b4652c515d6c9a75f4dadfa49cbb99c9e8bf10cc17",
        "status": "PASS"
      },
      {
        "name": "02-replay",
        "sha256": "e455e264bb531b36b6e7562732809f2ee189567544efcabe00eea62cb491a1c5",
        "status": "PASS"
      },
      {
        "name": "02-audit",
        "sha256": "3ae7201744fba8746085e191f5b7b7af252b9ce4bf066b80de5c701eddc65602",
        "status": "PASS"
      }
    ],
    "dependency_context_sha256": "73bbf27d5ab9c7b8c115b08225c1cb7ce2d49aad3b5c8d4f6bb75e2c53a2455a"
  }
];
for(let i=0;i<acceptedTargets.length;i++){
const t=acceptedTargets[i],o=observations[i];
C("actual accepted module observation "+t.module,o.module===t.module&&eq(objects[t.module],o.object));
C("actual accepted axioms observation "+t.module,eq(accepted[i].observed_axioms,o.observed_axioms));
C("actual accepted original receipt hashes from log "+t.module,eq(accepted[i].stage_receipts,o.stage_receipts));
C("actual original context observation "+t.module,accepted[i].dependency_context_sha256===o.dependency_context_sha256&&ch===o.dependency_context_sha256);
}
for(const p of["original-target-inputs/"+failed.module+"/source.lean.txt","actual-target-files/"+badrel+".lean"])C("exact failed original source "+p,eq(P(p),{bytes:failed.source_bytes,sha256:failed.source_sha256}));
C("failed source original Git blob",M["actual-target-files/"+badrel+".lean"].git_blob===failed.source_git_blob);
for(const p of["original-target-inputs/"+failed.module+"/audit.lean.txt","actual-imported-audits/ImportedAudit3.lean.txt","ImportedAudit3.lean.txt"])C("preserved unexecuted failed-module audit "+p,eq(P(p),{bytes:failed.audit_bytes,sha256:failed.audit_sha256}));
const fr=J("stages/03-compile.json"),fl=texts["logs/03-compile.log"];
C("actual failed third compile status",fr.module===failed.module&&fr.kind==="compile"&&fr.status==="FAILED"&&fr.returncode===1&&fr.timed_out===false&&fr.interrupted===false&&fr.warning_seen===false&&fr.failure==="integrity: AssertionError: ");
C("failed compile exact native command",eq(fr.command,[context.toolchain.lean.path,...flags,"-o",badrel+".olean",badrel+".lean"]));
C("failed compile same original context",fr.dependency_context_sha256===ch);
C("failed compile exact direct imports",eq(Object.keys(fr.direct_dependency_bindings).sort(),failed.imports.slice().sort())&&failed.imports.every(m=>eq(fr.direct_dependency_bindings[m],context.dependencies[m].object)));
C("failed compile same resource caps",Array.isArray(fr.cpu_affinity)&&fr.cpu_affinity.length===1&&fr.address_space_limit_bytes===8589934592&&fr.aggregate_wall_seconds<=1200);
C("failed compile same original environment",eq(fr.environment,stages[0].receipt.environment)&&fr.cwd===stages[0].receipt.cwd);
for(const k of["source_hashes_before","source_hashes_after","object_hashes_before","object_hashes_after"])C("failed compile exact target map "+k,eq(Object.keys(fr[k]).sort(),names));
C("failed compile all three sources unchanged",eq(fr.source_hashes_before,fr.source_hashes_after)&&targets.every(t=>fr.source_hashes_before[t.module]===t.source_sha256));
for(const t of acceptedTargets)C("accepted original object unchanged across third failure "+t.module,eq(fr.object_hashes_before[t.module],objects[t.module])&&eq(fr.object_hashes_after[t.module],objects[t.module]));
C("failed third object always absent",fr.object_hashes_before[failed.module]===null&&fr.object_hashes_after[failed.module]===null&&!Object.hasOwn(M,"actual-target-files/"+badrel+".olean")&&!Object.hasOwn(inventory.files,badrel+".olean"));
C("actual failed raw log",P("logs/03-compile.log").sha256===fr.log_sha256&&fr.log_sha256==="cf6e327209e0b84b54d21e7f94dee3b0dbcb5dc178deaef11d95b6585d4c47e5");
C("actual sole original OOM diagnostic preserved",typeof fl==="string"&&fl.trim()==="INTERNAL PANIC: out of memory");
stages.push({name:"03-compile",path:"stages/03-compile.json",receipt:fr});
C("no failed module acceptance or later stages",!Object.hasOwn(M,"accepted-modules/"+failed.module+".json")&&!Object.hasOwn(M,"stages/03-replay.json")&&!Object.hasOwn(M,"stages/03-audit.json")&&!Object.hasOwn(M,"stages/03-replay.started.json")&&!Object.hasOwn(M,"stages/03-audit.started.json"));
for(let i=3;i<targets.length;i++){
const t=targets[i],prefix=String(i+1).padStart(2,"0"),rel=t.module.replace(/\./g,"/");
for(const p of["original-target-inputs/"+t.module+"/source.lean.txt","actual-target-files/"+rel+".lean"])C("exact unstarted original source "+p,eq(P(p),{bytes:t.source_bytes,sha256:t.source_sha256}));
C("unstarted source original Git blob "+t.module,M["actual-target-files/"+rel+".lean"].git_blob===t.source_git_blob);
for(const p of["original-target-inputs/"+t.module+"/audit.lean.txt","actual-imported-audits/ImportedAudit"+(i+1)+".lean.txt","ImportedAudit"+(i+1)+".lean.txt"])C("preserved unexecuted original audit "+p,eq(P(p),{bytes:t.audit_bytes,sha256:t.audit_sha256}));
C("unstarted target has no acceptance or object "+t.module,!Object.hasOwn(M,"accepted-modules/"+t.module+".json")&&!Object.hasOwn(M,"actual-target-files/"+rel+".olean")&&!Object.hasOwn(inventory.files,rel+".olean"));
for(const stage of stages)C(stage.name+" unstarted object always absent "+t.module,stage.receipt.object_hashes_before[t.module]===null&&stage.receipt.object_hashes_after[t.module]===null);
for(const kind of["compile","replay","audit"])C("unstarted stage never executed "+prefix+"-"+kind,!Object.hasOwn(M,"stages/"+prefix+"-"+kind+".json")&&!Object.hasOwn(M,"stages/"+prefix+"-"+kind+".started.json")&&!Object.hasOwn(M,"logs/"+prefix+"-"+kind+".log"));
}
C("exact seven original native stage receipts",eq(records.filter(r=>/^stages\/[^/]+\.json$/.test(r.path)&&!r.path.endsWith(".started.json")).map(r=>r.path).sort(),stages.map(x=>x.path).sort()));
C("exact seven original started receipts",eq(records.filter(r=>/^stages\/[^/]+\.started\.json$/.test(r.path)).map(r=>r.path).sort(),stages.map(x=>"stages/"+x.name+".started.json").sort()));
C("exact seven raw native logs",eq(records.filter(r=>/^logs\/[^/]+\.log$/.test(r.path)).map(r=>r.path).sort(),stages.map(x=>"logs/"+x.name+".log").sort()));
C("only two original accepted-module receipts",eq(records.filter(r=>r.path.startsWith("accepted-modules/")).map(r=>r.path).sort(),acceptedTargets.map(t=>"accepted-modules/"+t.module+".json").sort()));
const attempt=J("native-attempt-result.json"),failure=J("phase-execute-failure.json"),started=J("native-attempt-started.json");
C("original partial attempt never whole success",attempt.status==="FAILED"&&attempt.mode==="standalone"&&attempt.native_stage_count===7&&eq(attempt.completed_modules,acceptedTargets.map(t=>t.module))&&eq(attempt.produced_objects,objects));
C("exact original attempt receipt order",eq(attempt.receipts,stages.map(x=>({name:x.name,sha256:P(x.path).sha256,status:x.receipt.status}))));
C("actual execute failure identity",failure.status==="FAILED"&&failure.phase==="execute"&&failure.type==="AssertionError"&&failure.message==="03-compile failed; actual evidence retained"&&failure.source_commit===head&&failure.canonical_verifier_invoked===false);
C("original native-attempt start identity",started.head===head&&started.scope_sha256===sh&&started.mode==="standalone");
C("actual total time bound",Number.isFinite(attempt.aggregate_wall_seconds)&&attempt.aggregate_wall_seconds<=1200);
C("original stage ordering and same context",stages.every((x,i)=>x.receipt.cwd===stages[0].receipt.cwd&&x.receipt.aggregate_wall_seconds<=(i+1<stages.length?stages[i+1].receipt.aggregate_wall_seconds:attempt.aggregate_wall_seconds)));
for(let i=0;i<targets.length;i++){const t=targets[i],rel=t.module.replace(/\./g,"/");C("complete actual context source "+t.module,eq(inventory.files[rel+".lean"],{bytes:t.source_bytes,sha256:t.source_sha256}));C("complete actual context audit "+t.module,eq(inventory.files["ImportedAudit"+(i+1)+".lean"],{bytes:t.audit_bytes,sha256:t.audit_sha256}));}
for(const t of acceptedTargets)C("actual context retained accepted object "+t.module,eq(inventory.files[t.module.replace(/\./g,"/")+".olean"],objects[t.module]));
C("no target trace or ledger synthetic acceptance",!records.some(r=>/^actual-target-files\/.+\.trace$/.test(r.path))&&!Object.keys(inventory.files).some(p=>p.endsWith(".trace")||p.includes("kernel-replay-ok")));
C("complete original manifest member set",eq(Object.keys(manifest.files).sort(),records.filter(r=>r.path!=="artifact-bindings.json").map(r=>r.path).sort()));
for(const [path,pin] of Object.entries(manifest.files))C("original manifest pin "+path,eq(P(path),pin));
return{status:"ORIGINAL_PARTIAL_STANDALONE_TWO_MODULES_ACCEPTED_THIRD_FAILED",checks,source_commit:head,activation_base:base,run_id:51733244140,job_id:159926905153,run_attempt:1,scope_sha256:sh,context_sha256:ch,accepted_modules:accepted,native_stages:stages,scope,context,acceptance:null,full_cohort_acceptance_present:false,attempt,failure,failed_modules:[failed.module],unstarted_modules:targets.slice(3).map(t=>t.module),old_proof_credit:0,new_native_commands:0};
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
