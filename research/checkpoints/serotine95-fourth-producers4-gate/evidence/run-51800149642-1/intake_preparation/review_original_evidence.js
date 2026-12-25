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

function defsSha1(input) {
  const n=input.length,size=Math.ceil((n+9)/64)*64,b=new Uint8Array(size);b.set(input);b[n]=128;
  const dv=new DataView(b.buffer);dv.setUint32(size-8,Math.floor(n/0x20000000),false);dv.setUint32(size-4,(n*8)>>>0,false);
  const H=new Uint32Array([0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]),W=new Uint32Array(80),rol=(x,k)=>((x<<k)|(x>>>(32-k)))>>>0;
  for(let off=0;off<size;off+=64){
    for(let j=0;j<16;j++)W[j]=dv.getUint32(off+4*j,false);
    for(let j=16;j<80;j++)W[j]=rol(W[j-3]^W[j-8]^W[j-14]^W[j-16],1);
    let [a,c,d,e,f]=H;
    for(let j=0;j<80;j++){
      let fn,k;if(j<20){fn=(c&d)|((~c)&e);k=0x5a827999;}else if(j<40){fn=c^d^e;k=0x6ed9eba1;}else if(j<60){fn=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{fn=c^d^e;k=0xca62c1d6;}
      const t=(rol(a,5)+fn+f+k+W[j])>>>0;f=e;e=d;d=rol(c,30);c=a;a=t;
    }
    H[0]=(H[0]+a)>>>0;H[1]=(H[1]+c)>>>0;H[2]=(H[2]+d)>>>0;H[3]=(H[3]+e)>>>0;H[4]=(H[4]+f)>>>0;
  }
  return [...H].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function defsGitBlob(bytes,U) {
  const header=U.utf8encode("blob "+bytes.length+"\0"),whole=new Uint8Array(header.length+bytes.length);
  whole.set(header);whole.set(bytes,header.length);return defsSha1(whole);
}


function verifyMemberBatch(zip,index,originalMap,inflateRaw,utilities,paths) {
  const results=[],texts={};
  for(const path of paths){
    const e=index.entries.find(e=>e.path===path),pin=originalMap.members[path];
    if(!e||!pin)throw Error("Missing ZIP member "+path);
    const payload=zip.subarray(e.data_offset,e.data_offset+e.compressed_bytes),body=e.method===0?payload:inflateRaw(payload);
    const digest=utilities.sha256(body),crc=utilities.crc32(body).toString(16).padStart(8,"0"),actualGit=defsGitBlob(body,utilities);
    if(body.length!==e.bytes||body.length!==pin.bytes||crc!==e.crc32||digest!==pin.sha256||actualGit!==pin.git_blob)throw Error("Original payload mismatch "+path);
    results.push({path,bytes:body.length,sha256:digest,crc32:crc,git_blob:actualGit,carrier_path:pin.carrier_path,verified:true});
    if(body.length<=300000&&/\.(?:json|log|py|txt|lean|md|yml)$/.test(path))texts[path]=utilities.utf8decode(body);
  }
  return{results,texts};
}

function reviewClassifierPartialNative(records,texts){
const checks=[],M=Object.fromEntries(records.map(r=>[r.path,r]));
const C=(n,b,d=null)=>{checks.push({name:n,pass:!!b,detail:d});if(!b)throw Error("Original native evidence: "+n);};
const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const P=p=>{C("verified bytes "+p,!!M[p]?.verified);return{bytes:M[p].bytes,sha256:M[p].sha256};};
const J=p=>{P(p);C("original text "+p,typeof texts[p]==="string");return JSON.parse(texts[p]);};
const head="738ac8f704dc5c5f45a91f923ffa65089fc9e73d",base="9cf98b17ad7150832e302111f7a5aaf348d9dbc0",sh="82d4db504cb772d392cea36cccd48337df0a3c5c9ba97cbd5b5a8e08a3658d58";
const snapshot="2a109f92de6b861ea19cf0088536d4d0affd924d",authorOrigins={"P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier":"e7cd65d78f3feeafc754684fa38f3b55f65b0977","P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical":"4a1a737a9caba76aab9c6059c25109a07aa658a8","P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical":"373a43367a5a4d83c29005379eac711b90b0c721","P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairRefinedPhysical":"fbea774dd91bb99df117d417d6eff76d63752db5"};
// Actual log/API observations constrain this original partial run; they are not raw receipts.
// This validator requires the complete actual original verified archive members and preserves failure.
const scope=J("controls/scope.json"),identity=J("actual-run-identity.json"),context=J("dependency-context.json"),closure=J("controls/original-two-dependency-closure.json"),inventory=J("actual-context-inventory.json"),manifest=J("artifact-bindings.json"),fullClosure=J("controls/DEPENDENCY_CLOSURE.json"),alignment=J("controls/ALIGNMENT_INTAKE.json"),additional=J("controls/ADDITIONAL_INTAKES.json");
const ch=P("dependency-context.json").sha256;
C("exact observed original context digest",ch==="d56d624678b2a5e383ef902f9e6488bfc2472b41cdda97b2d1681cb9866c8431");
C("original head/base",manifest.head===head&&manifest.base===base);
C("frozen exact scope",P("controls/scope.json").sha256===sh&&scope.status==="FROZEN"&&scope.activation_base===base&&scope.source_commit===snapshot&&scope.source_snapshot_commit===snapshot&&!Object.hasOwn(scope,"source_commits")&&eq(Object.fromEntries(scope.targets.map(t=>[t.module,t.source_origin_commit])),authorOrigins));
C("fixed original engine",eq(P("controls/prepare_fourth_producers4_gate.py"),{bytes:76284,sha256:"220c47ee4afd23035e5b70c853a640e5ef98c1aef75b024d67264a1e3b55ced9"}));
C("actual run/attempt/head",identity.source_commit===head&&identity.github_run_id==="51800149642"&&identity.github_run_attempt==="1"&&identity.github_job==="standalone");
C("standalone no canonical ledger; no whole-cohort acceptance",identity.mode==="standalone"&&!identity.canonical_verifier_invoked&&!identity.canonical_ledger_written&&identity.full_cohort_acceptance_present===false);
C("only actual execute-failure phase",eq(records.filter(r=>/^phase-.*-failure\.json$/.test(r.path)).map(r=>r.path),["phase-execute-failure.json"]));
C("no synthetic whole-cohort receipt",!Object.hasOwn(M,"accepted-targets.json"));
const targets=[
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier",
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier.candidate_support"
    ],
    "source_origin_commit": "e7cd65d78f3feeafc754684fa38f3b55f65b0977",
    "source_origin_path": "research/checkpoints/serotine95-candidate-runs-definitional-repair/sources/OuterElevenNineFourthColumnClassifier.lean.txt",
    "source_path": "research/checkpoints/serotine95-fourth-producers4-gate/sources/OuterElevenNineFourthColumnClassifier.lean.txt",
    "audit_origin_commit": "e7cd65d78f3feeafc754684fa38f3b55f65b0977",
    "audit_origin_path": "research/checkpoints/serotine95-candidate-runs-definitional-repair/sources/ImportedAudit.lean.txt",
    "audit_path": "research/checkpoints/serotine95-fourth-producers4-gate/sources/ClassifierImportedAudit.lean.txt",
    "source_imports": [
      "Std",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport"
    ],
    "imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport"
    ],
    "source_axiom_commands": [
      "candidate_support"
    ],
    "review": {
      "commit": "a0218fba2e32859ab1a1fa37de1941e63876bbbc",
      "path": "research/checkpoints/serotine126-candidate-runs-definitional-independent-review/COMBINED_REVIEW.json",
      "local_file": "reviews/Classifier.COMBINED_REVIEW.json",
      "git_blob": "7662b6ce39ef9858d14c22d831723312edc9e4d5",
      "bytes": 9092,
      "sha256": "976c135c8c3ebc09dbe44b334fb24dc7f0843221983bb94e12171e1fa9ea0990",
      "status": "SOURCE_API_PASS_NATIVE_PENDING",
      "audit_field": "audit",
      "format": "expanded-reviewed-commit"
    },
    "source_bytes": 111100,
    "source_sha256": "b10a7bd1b2bcbb263f1f870afaa63ef17652705fc75b191d9024c10bf9814918",
    "source_git_blob": "3161e64e215eddd67feac7f784a953690a58a91f",
    "audit_bytes": 639,
    "audit_sha256": "a1ca9af6a946741cb2235cbd8b2e799fdfbdc48c1c4c1be8a6a5a108e91cb0cc",
    "audit_git_blob": "67fc343c43cbe7a074062fa330e27af5f0d950eb",
    "public_source_type": "theorem candidate_support\n    (x : Fin 19) (code : Fin 512) (u : Nat)\n    (h : candidate x.val code.val = some u) :\n    (x.val = 2 ∨ x.val = 4 ∨ x.val = 6 ∨ x.val = 8 ∨ x.val = 9) ∧\n    (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9)"
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical",
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical.nine_step_fourth_column_support"
    ],
    "source_origin_commit": "4a1a737a9caba76aab9c6059c25109a07aa658a8",
    "source_origin_path": "research/checkpoints/serotine126-010a-fourth-column-physical-20261224/sources/OuterElevenNineFourthColumnPhysical.lean.txt",
    "source_path": "research/checkpoints/serotine95-fourth-producers4-gate/sources/OuterElevenNineFourthColumnPhysical.lean.txt",
    "audit_origin_commit": "4a1a737a9caba76aab9c6059c25109a07aa658a8",
    "audit_origin_path": "research/checkpoints/serotine126-010a-fourth-column-physical-20261224/sources/ImportedAudit.lean.txt",
    "audit_path": "research/checkpoints/serotine95-fourth-producers4-gate/sources/PhysicalUnionImportedAudit.lean.txt",
    "source_imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier"
    ],
    "imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier"
    ],
    "source_axiom_commands": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical.nine_step_fourth_column_support"
    ],
    "review": {
      "commit": "b8d173d804ccc9ad23ee5c2ddf1d6645fe41c83d",
      "path": "research/checkpoints/serotine95-fourth-pair-three-gate/physical-source-api-review.json",
      "local_file": "reviews/PhysicalUnion.COMBINED_REVIEW.json",
      "git_blob": "06c5191bc2e958f01cc6731800c04bffe30132ee",
      "bytes": 10753,
      "sha256": "076c47c4fbb4cf03813c0aa87e9a442e83a94b377ef87a40601cc2bb0f0839bd",
      "status": "SOURCE_API_REVIEW_PASS_NATIVE_PENDING",
      "audit_field": "expanded_audit",
      "format": "legacy-source-endpoint"
    },
    "source_bytes": 12362,
    "source_sha256": "89232dea329d945fd58ee1845a8299a265361b256781742f715fe630c26dc706",
    "source_git_blob": "81b0d8c20e552818dc3d87355b365f2edfe1377d",
    "audit_bytes": 1407,
    "audit_sha256": "9e63de605178b6be075852c5093974a70da3d7ca05c526cc1f17b24baa6afed5",
    "audit_git_blob": "c97a0d85f35191214fe8e24a1782482da076e39a",
    "public_source_type": "theorem nine_step_fourth_column_support\n    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)\n    (hclock : ∀ k : Fin 9,\n      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =\n        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)\n    (hheads : ∀ k : Fin 7,\n      (iterPairs s L k.val).2 0 =\n        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧\n      (iterPairs s L k.val).2 1 =\n        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)\n    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)\n    (hterminal : ∀ i, i < (iterPairs s L 9).1 →\n      (iterPairs s L 9).2 i ≤ 9) :\n    (s 3 = 2 ∨ s 3 = 4 ∨ s 3 = 6 ∨ s 3 = 8 ∨ s 3 = 9) ∧\n    ((iterPairs s L 6).2 3 = 4 ∨ (iterPairs s L 6).2 3 = 5 ∨\n      (iterPairs s L 6).2 3 = 6 ∨ (iterPairs s L 6).2 3 = 7 ∨\n      (iterPairs s L 6).2 3 = 9)"
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical",
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical.nine_step_fourth_pair_support"
    ],
    "source_origin_commit": "373a43367a5a4d83c29005379eac711b90b0c721",
    "source_origin_path": "research/checkpoints/serotine95-fourth-pair-physical/sources/OuterElevenNineFourthPairPhysical.lean.txt",
    "source_path": "research/checkpoints/serotine95-fourth-producers4-gate/sources/OuterElevenNineFourthPairPhysical.lean.txt",
    "audit_origin_commit": "373a43367a5a4d83c29005379eac711b90b0c721",
    "audit_origin_path": "research/checkpoints/serotine95-fourth-pair-physical/sources/ImportedAudit.lean.txt",
    "audit_path": "research/checkpoints/serotine95-fourth-producers4-gate/sources/Physical13ImportedAudit.lean.txt",
    "source_imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic"
    ],
    "imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic"
    ],
    "source_axiom_commands": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical.nine_step_fourth_pair_support"
    ],
    "review": {
      "commit": "bebdba0c20172d1476a6231c3800f5048b355974",
      "path": "research/checkpoints/serotine95-fourth-pair-physical-source-review/COMBINED_REVIEW.json",
      "local_file": "reviews/Physical13.COMBINED_REVIEW.json",
      "git_blob": "1504f7d4f3a856a5e54625805524340f80d2a668",
      "bytes": 12708,
      "sha256": "430c30f42840beb8d73b7cbff475922e28405b0a6e0d836564ab41bd439ce9fe",
      "status": "SOURCE_API_TYPE_REVIEW_PASS_NATIVE_PENDING",
      "audit_field": "expanded_imported_audit",
      "format": "legacy-source-endpoint"
    },
    "source_bytes": 10244,
    "source_sha256": "9592444b8986d9d4d40b9ddd0ec57777bdc30efbcca8795851acb9f9bae6169b",
    "source_git_blob": "bb4cf330cc130a4caf3393c8b91abf2894fbda25",
    "audit_bytes": 1551,
    "audit_sha256": "6563a4706489339486645912aaa041cb0676b6e3db21e72a04a299297d53da53",
    "audit_git_blob": "82ed07b1874fe5c58a5fe79f2da5750c593a818a",
    "public_source_type": "theorem nine_step_fourth_pair_support\n    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)\n    (hclock : ∀ k : Fin 9,\n      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =\n        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)\n    (hheads : ∀ k : Fin 7,\n      (iterPairs s L k.val).2 0 =\n        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧\n      (iterPairs s L k.val).2 1 =\n        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)\n    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)\n    (hterminal : ∀ i, i < (iterPairs s L 9).1 →\n      (iterPairs s L 9).2 i ≤ 9) :\n    ((s 3 = 2 ∨ s 3 = 6) ∧\n      ((iterPairs s L 6).2 3 = 4 ∨ (iterPairs s L 6).2 3 = 5 ∨\n        (iterPairs s L 6).2 3 = 9)) ∨\n    ((s 3 = 4 ∨ s 3 = 8) ∧ (iterPairs s L 6).2 3 = 9) ∨\n    (s 3 = 9 ∧\n      ((iterPairs s L 6).2 3 = 4 ∨ (iterPairs s L 6).2 3 = 5 ∨\n        (iterPairs s L 6).2 3 = 6 ∨ (iterPairs s L 6).2 3 = 7 ∨\n        (iterPairs s L 6).2 3 = 9))"
  },
  {
    "module": "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairRefinedPhysical",
    "endpoints": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairRefinedPhysical.nine_step_fourth_pair_eleven_support"
    ],
    "source_origin_commit": "fbea774dd91bb99df117d417d6eff76d63752db5",
    "source_origin_path": "research/checkpoints/serotine95-fourth-pair-eleven-physical/sources/OuterElevenNineFourthPairRefinedPhysical.lean.txt",
    "source_path": "research/checkpoints/serotine95-fourth-producers4-gate/sources/OuterElevenNineFourthPairRefinedPhysical.lean.txt",
    "audit_origin_commit": "fbea774dd91bb99df117d417d6eff76d63752db5",
    "audit_origin_path": "research/checkpoints/serotine95-fourth-pair-eleven-physical/sources/ImportedAudit.lean.txt",
    "audit_path": "research/checkpoints/serotine95-fourth-producers4-gate/sources/Physical11ImportedAudit.lean.txt",
    "source_imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic"
    ],
    "imports": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairPhysical",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical",
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic"
    ],
    "source_axiom_commands": [
      "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairRefinedPhysical.nine_step_fourth_pair_eleven_support"
    ],
    "review": {
      "commit": "e30e96b5e115a3ae82b67a748c85afd0a9e9c532",
      "path": "research/checkpoints/serotine95-fourth-pair-eleven-physical/independent_review/COMBINED_REVIEW.json",
      "local_file": "reviews/Physical11.COMBINED_REVIEW.json",
      "git_blob": "95670e483097cc6f3398f83d1c10f144c45c0892",
      "bytes": 10165,
      "sha256": "e626d0b1c99ebf77dc0faa2e8183c916cb57d0eb069d214e0cb2b6c4ae13d67b",
      "status": "SOURCE_API_PASS_NATIVE_PENDING",
      "audit_field": "audit",
      "format": "expanded-type-digest-reviewed-commit"
    },
    "source_bytes": 20351,
    "source_sha256": "b65c0755f6b1d6cdae95b9840fbea1d719778ff65abaa0d27deb4a04f89418a3",
    "source_git_blob": "a3799a3bb046b04c24e1b05c391c4b3444911589",
    "audit_bytes": 1532,
    "audit_sha256": "92d1b2cf91b3046d75dbb1cd99ecacfbcf343a04093ef96c884aa2c9bd5f815f",
    "audit_git_blob": "e9d05b215f6c97c4ba3836c88c01c45e7264e7bf",
    "public_source_type": "theorem nine_step_fourth_pair_eleven_support\n    (s : Nat → Nat) (L : Nat) (ha : Admissible L s) (hL : 3 ≤ L)\n    (hclock : ∀ k : Fin 9,\n      carry (iterPairs s L k.val).2 (iterPairs s L k.val).1 =\n        ([0, 1, 0, 1, 0, 0, 1, 0, 0] : List Nat).getD k.val 0)\n    (hheads : ∀ k : Fin 7,\n      (iterPairs s L k.val).2 0 =\n        ([7, 14, 5, 11, 2, 5, 11] : List Nat).getD k.val 0 ∧\n      (iterPairs s L k.val).2 1 =\n        ([4, 8, 13, 7, 9, 9, 9] : List Nat).getD k.val 0)\n    (hthird : s 2 = 9 ∨ s 2 = 17 ∨ s 2 = 18)\n    (hterminal : ∀ i, i < (iterPairs s L 9).1 →\n      (iterPairs s L 9).2 i ≤ 9) :\n    ((s 3 = 2 ∨ s 3 = 6) ∧\n      ((iterPairs s L 6).2 3 = 4 ∨ (iterPairs s L 6).2 3 = 5 ∨\n        (iterPairs s L 6).2 3 = 9)) ∨\n    ((s 3 = 4 ∨ s 3 = 8) ∧ (iterPairs s L 6).2 3 = 9) ∨\n    (s 3 = 9 ∧\n      ((iterPairs s L 6).2 3 = 5 ∨ (iterPairs s L 6).2 3 = 6 ∨\n        (iterPairs s L 6).2 3 = 9))"
  }
];
C("exact original four-module four-endpoint intended count",scope.targets.length===4&&scope.new_module_count===4&&scope.new_endpoint_count===4&&scope.new_native_stage_count===12&&scope.old_module_count===7);
targets.forEach((t,i)=>{for(const[k,v]of Object.entries(t))C("target"+i+" frozen "+k,eq(scope.targets[i][k],v));});


C("actual accepted old context",P("dependency-context.json").sha256===ch&&context.head===head&&context.scope_sha256===sh&&context.status==="RESTORED_ORIGINAL_ACCEPTED_CONTEXT");
C("zero old native/context synthesis",context.old_module_count===7&&Object.keys(context.dependencies).length===7&&context.old_builds===0&&context.old_replays===0&&context.new_tool_builds===0&&context.source_object_files===14&&context.lake_trace_synthesized===false&&context.ledger_written===false&&inventory.original_dependency_native_calls===0);
C("original closure identity",context.closure_sha256===P("controls/original-two-dependency-closure.json").sha256&&context.closure_sha256==="08e2f3d77a4fb47d1d8921d49a6177fa533dd9903f5176ab27db196c4187552a");
C("original intake identity",context.intake_sha256===P("controls/ORIGINAL_TWO_INTAKE.json").sha256&&context.intake_sha256==="4ce7b644c15c1712718c1cf087b91752cbc35c5cabfa1a7060e18aeb4765b434");
for(const k of["lean","checker"])C("original executable hash "+k,context.toolchain[k].sha256===closure.toolchain[k].sha256);
C("original checker source",context.checker_source_commit===closure.runtime.checker_commit&&context.checker_source_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f");
C("exact standard imports",eq(context.standard_imports.map(x=>x.module).sort(),closure.standard_imports.map(x=>x.module).sort()));
for(const p of closure.standard_imports)C("standard import "+p.module,context.standard_imports.find(x=>x.module===p.module)?.sha256===p.sha256);
const expectedOld={
  "P196.Foundations.LychrelDigitSums": {
    "source": {
      "bytes": 218799,
      "sha256": "ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"
    },
    "object": {
      "bytes": 13922984,
      "sha256": "a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"
    }
  },
  "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction": {
    "source": {
      "bytes": 11637,
      "sha256": "16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da"
    },
    "object": {
      "bytes": 967728,
      "sha256": "d9d0de75de2312341174a403f67b2deedf7396f688b79fc5636dae7a69484e92"
    }
  },
  "P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment": {
    "source": {
      "bytes": 15750,
      "sha256": "9835eb35d033088129c7b0aee2a9352149a744573b21f6427b4fca40462b980a"
    },
    "object": {
      "bytes": 1236624,
      "sha256": "5dbabf426f444a503681de14309414b16ae8022c72312deb7dde4fff6f200e6a"
    }
  },
  "P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport": {
    "source": {
      "bytes": 7167,
      "sha256": "969abd89d1d9d95eb80d8c64718c64bf682147bac37ae19884083e75c8c23332"
    },
    "object": {
      "bytes": 1737784,
      "sha256": "83eb24441f2e25037906de5f54c1a68ee2c1c61d8c1400557af1f9622a28cfbe"
    }
  },
  "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic": {
    "source": {
      "bytes": 8645,
      "sha256": "773f7b5db4259bb52ba0ad81dda9fde848956529fe8509541213d1d312d47039"
    },
    "object": {
      "bytes": 1714536,
      "sha256": "c615178752762206b2ff4e80ac42257ee8627aa2bef4a178f6c59b81f5f9701d"
    }
  },
  "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic": {
    "source": {
      "bytes": 7786,
      "sha256": "030ed891c2d62828c98878b034858d429dbe2cd7d2c8ec9688e00e7c00f51a1f"
    },
    "object": {
      "bytes": 2392896,
      "sha256": "08234dfced2ef262460cc3bd25f5ac178f22a076c6b7ffe85ef6e8fe0e63cebb"
    }
  },
  "P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical": {
    "source": {
      "bytes": 4487,
      "sha256": "83db2a8734751e4cbfa7865cd32871ba38c7a7aa6e5ddb5f980d795a0fcfd85f"
    },
    "object": {
      "bytes": 596824,
      "sha256": "133604c0b61f89df72ad4d21f206b8c5f7c15fdc327b85a87b03878f5747b428"
    }
  }
};
C("exact original two-module base closure",eq(closure.modules.map(x=>x.module),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
C("exact complete original seven-module closure",eq(fullClosure.old_modules,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment","P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport","P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical"])&&eq(scope.selected_old_modules,fullClosure.old_modules)&&eq(Object.keys(context.dependencies).sort(),fullClosure.old_modules.slice().sort())&&fullClosure.old_module_count===7);
C("original full closure identity",context.full_closure_sha256===P("controls/DEPENDENCY_CLOSURE.json").sha256&&context.full_closure_sha256==="e735e0dcdce6b2a1c4c012c82e2eac41871b9550c27483f998673dea9b394c8b");
C("original alignment intake identity",context.alignment_intake_sha256===P("controls/ALIGNMENT_INTAKE.json").sha256&&context.alignment_intake_sha256==="f884b44cec0985d2e8607ac0fd5c31b99d8ec8a7df78c348b4766abd87c00860");
C("original additional intake identity",context.additional_intakes_sha256===P("controls/ADDITIONAL_INTAKES.json").sha256&&context.additional_intakes_sha256==="d6c7f069a478dfbcf448085662019a1f14fae704db670c791f18a2f9b9fe9189");
C("authentic selected previous module descriptors",alignment.expected.module==="P196.Actual196NongrowthAdjacency.OuterElevenNine010aThirdAlignment"&&eq(additional.modules.map(x=>x.expected.module),["P196.Actual196NongrowthAdjacency.OuterElevenNineSixRecurrenceSupport","P196.Actual196NongrowthAdjacency.OuterElevenNineFourthPairArithmetic","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic","P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnPhysical"]));
for(const p of closure.modules){const e=expectedOld[p.module];C("bound original base source/object "+p.module,eq(e.source,{bytes:p.source_bytes,sha256:p.source_sha256})&&eq(e.object,{bytes:p.object_bytes,sha256:p.object_sha256}));}
for(const spec of[alignment,...additional.modules]){const e=expectedOld[spec.expected.module];C("bound previous original module source/object "+spec.expected.module,eq(e.source,{bytes:spec.source_member.bytes,sha256:spec.source_member.sha256})&&eq(e.object,{bytes:spec.object.bytes,sha256:spec.object.sha256})&&spec.trace===null&&spec.canonical_replay_key===null);}
for(const [module,p] of Object.entries(expectedOld)){const d=context.dependencies[module];C("exact original source/object pins "+module,eq(d.source,p.source)&&eq(d.object,p.object));for(const k of["source","object"])C("old context unchanged "+module+" "+k,eq(inventory.files[d[k+"_relative_path"]],d[k]));}
for(const spec of[alignment,...additional.modules])C("preserved original accepted-input archive "+spec.expected.module,eq(P("original-inputs/"+spec.archive.local_file),{bytes:spec.archive.bytes,sha256:spec.archive.sha256}));
C("authentic original92 archive",eq(P("original-inputs/original92-actual-evidence.tar.gz"),{bytes:5577941,sha256:"2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8"}));
const objects={},stages=[],accepted=[],names=targets.map(t=>t.module).sort(),flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
for(let i=0;i<1;i++){
const t=targets[i],prefix=String(i+1).padStart(2,"0"),rel=t.module.replace(/\./g,"/");
for(const p of["original-target-inputs/"+t.module+"/source.lean.txt","actual-target-files/"+rel+".lean"])C("exact original source "+p,eq(P(p),{bytes:t.source_bytes,sha256:t.source_sha256}));
C("exact source Git blob "+t.module,M["actual-target-files/"+rel+".lean"].git_blob===t.source_git_blob);
C("accepted exact public source type",typeof texts["actual-target-files/"+rel+".lean"]==="string"&&texts["actual-target-files/"+rel+".lean"].split(/^theorem candidate_support\b/m).length===2);
const sourceText=texts["actual-target-files/"+rel+".lean"],typeStart=sourceText.indexOf("theorem candidate_support"),typeEnd=sourceText.indexOf(":=",typeStart);
C("accepted complete public header bound",typeStart>=0&&typeEnd>typeStart&&sourceText.slice(typeStart,typeEnd).trim()===t.public_source_type);
C("accepted complete original imported audit",texts["actual-imported-audits/ImportedAudit1.lean.txt"]==="import P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 16000000\n\nopen P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier\n\nexample (x : Fin 19) (code : Fin 512) (u : Nat)\n    (h : candidate x.val code.val = some u) :\n    (x.val = 2 ∨ x.val = 4 ∨ x.val = 6 ∨ x.val = 8 ∨ x.val = 9) ∧\n    (u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 9) :=\n  candidate_support x code u h\n\n#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier.candidate_support\n");
const publicArgs=t.public_source_type.slice(t.public_source_type.indexOf("(")).trim(),auditText=texts["actual-imported-audits/ImportedAudit1.lean.txt"],auditStart=auditText.indexOf("example ")+8,auditEnd=auditText.indexOf(":=",auditStart);
C("accepted entire audit matches public type",auditStart>=8&&auditEnd>auditStart&&auditText.slice(auditStart,auditEnd).trim()===publicArgs);
C("accepted exact source imports",eq([...sourceText.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]),t.source_imports));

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
C(t.module+" authentic module acceptance",a.status==="STANDALONE_ACCEPTED_MODULE"&&a.module===t.module&&a.source_commit===head&&a.original_source_packet_commit===scope.source_commit&&a.original_source_packet_commit===snapshot&&t.source_origin_commit===authorOrigins[t.module]&&a.source_bytes===t.source_bytes&&a.source_sha256===t.source_sha256);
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
const first=targets[0],failed=targets[1],badrel=failed.module.replace(/\./g,"/");
C("actual first object observation",eq(objects[first.module],{"bytes":2556392,"sha256":"c6bbc60256eb5bf73ecfac8b7a03e2d5491327a26f0d891de1c3ddb7688097bd"}));
C("actual first axioms observation",eq(accepted[0].observed_axioms[first.endpoints[0]],["Quot.sound","propext"]));
C("actual first original receipt hashes from log",eq(accepted[0].stage_receipts,[{"name":"01-compile","sha256":"15758c5c5a44a3d3c26b3f0b51a3c1f713ebad2ae06488704a92b9d0c128602d","status":"PASS"},{"name":"01-replay","sha256":"c796f5dfa91d2772c0dab430a8874af313da269e925c479e8388b9039e792e60","status":"PASS"},{"name":"01-audit","sha256":"4829f5527025229be9075fb116f26a74e94db5a5b8f309ba1cf909aa045aa2ba","status":"PASS"}]));
for(const p of["original-target-inputs/"+failed.module+"/source.lean.txt","actual-target-files/"+badrel+".lean"])C("exact failed original source "+p,eq(P(p),{bytes:failed.source_bytes,sha256:failed.source_sha256}));
C("failed source original Git blob",M["actual-target-files/"+badrel+".lean"].git_blob===failed.source_git_blob);
for(const p of["original-target-inputs/"+failed.module+"/audit.lean.txt","actual-imported-audits/ImportedAudit2.lean.txt","ImportedAudit2.lean.txt"])C("preserved unexecuted failed-module audit "+p,eq(P(p),{bytes:failed.audit_bytes,sha256:failed.audit_sha256}));
const fr=J("stages/02-compile.json"),fl=texts["logs/02-compile.log"];
C("actual failed second compile status",fr.module===failed.module&&fr.kind==="compile"&&fr.status==="FAILED"&&fr.returncode===1&&fr.timed_out===false&&fr.interrupted===false&&fr.warning_seen===false&&fr.failure==="integrity: AssertionError: ");
C("failed compile exact native command",eq(fr.command,[context.toolchain.lean.path,...flags,"-o",badrel+".olean",badrel+".lean"]));
C("failed compile same original context",fr.dependency_context_sha256===ch);
C("failed compile exact direct imports",eq(Object.keys(fr.direct_dependency_bindings).sort(),failed.imports.slice().sort())&&failed.imports.every(m=>eq(fr.direct_dependency_bindings[m],Object.hasOwn(context.dependencies,m)?context.dependencies[m].object:objects[m])));
C("failed compile same resource caps",Array.isArray(fr.cpu_affinity)&&fr.cpu_affinity.length===1&&fr.address_space_limit_bytes===8589934592&&fr.aggregate_wall_seconds<=1200);
C("failed compile same original environment",eq(fr.environment,stages[0].receipt.environment)&&fr.cwd===stages[0].receipt.cwd);
for(const k of["source_hashes_before","source_hashes_after","object_hashes_before","object_hashes_after"])C("failed compile exact target map "+k,eq(Object.keys(fr[k]).sort(),names));
C("failed compile all four sources unchanged",eq(fr.source_hashes_before,fr.source_hashes_after)&&targets.every(t=>fr.source_hashes_before[t.module]===t.source_sha256));
C("accepted first object unchanged across second failure",eq(fr.object_hashes_before[first.module],objects[first.module])&&eq(fr.object_hashes_after[first.module],objects[first.module]));
C("failed second object always absent",fr.object_hashes_before[failed.module]===null&&fr.object_hashes_after[failed.module]===null&&!Object.hasOwn(M,"actual-target-files/"+badrel+".olean")&&!Object.hasOwn(inventory.files,badrel+".olean"));
C("actual failed raw log",P("logs/02-compile.log").sha256===fr.log_sha256&&fr.log_sha256==="3c201aa585d87655036246205505d03f58e6ceaffd5c1fdde503fb730d30d323");
C("actual five physical Lean diagnostics preserved",typeof fl==="string"&&["P196/Actual196NongrowthAdjacency/OuterElevenNineFourthColumnPhysical.lean:81:2: error: unsolved goals","P196/Actual196NongrowthAdjacency/OuterElevenNineFourthColumnPhysical.lean:91:2: error: unsolved goals","P196/Actual196NongrowthAdjacency/OuterElevenNineFourthColumnPhysical.lean:273:11: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (4000000) has been reached","P196/Actual196NongrowthAdjacency/OuterElevenNineFourthColumnPhysical.lean:184:36: error: (deterministic) timeout at `whnf`, maximum number of heartbeats (4000000) has been reached","P196/Actual196NongrowthAdjacency/OuterElevenNineFourthColumnPhysical.lean:289:14: error: unknown constant 'P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical.nine_step_fourth_column_support'"].every(line=>fl.includes(line))&&fl.split("\n").filter(line=>/\berror:/.test(line)).length===5);
C("actual failed stage receipt framing",P("stages/02-compile.json").sha256==="c01f8384bf50ff467544e8cb1516c29a44020368be126e33b118fd2d158cfd28");
stages.push({name:"02-compile",path:"stages/02-compile.json",receipt:fr});
C("no failed module acceptance or later stages",!Object.hasOwn(M,"accepted-modules/"+failed.module+".json")&&!Object.hasOwn(M,"stages/02-replay.json")&&!Object.hasOwn(M,"stages/02-audit.json")&&!Object.hasOwn(M,"stages/02-replay.started.json")&&!Object.hasOwn(M,"stages/02-audit.started.json"));
for(let i=2;i<targets.length;i++){
const t=targets[i],prefix=String(i+1).padStart(2,"0"),rel=t.module.replace(/\./g,"/");
for(const p of["original-target-inputs/"+t.module+"/source.lean.txt","actual-target-files/"+rel+".lean"])C("exact unstarted original source "+p,eq(P(p),{bytes:t.source_bytes,sha256:t.source_sha256}));
C("unstarted source original Git blob "+t.module,M["actual-target-files/"+rel+".lean"].git_blob===t.source_git_blob);
for(const p of["original-target-inputs/"+t.module+"/audit.lean.txt","actual-imported-audits/ImportedAudit"+(i+1)+".lean.txt","ImportedAudit"+(i+1)+".lean.txt"])C("preserved unexecuted original audit "+p,eq(P(p),{bytes:t.audit_bytes,sha256:t.audit_sha256}));
C("unstarted target has no acceptance or object "+t.module,!Object.hasOwn(M,"accepted-modules/"+t.module+".json")&&!Object.hasOwn(M,"actual-target-files/"+rel+".olean")&&!Object.hasOwn(inventory.files,rel+".olean"));
for(const stage of stages)C(stage.name+" unstarted object always absent "+t.module,stage.receipt.object_hashes_before[t.module]===null&&stage.receipt.object_hashes_after[t.module]===null);
for(const kind of["compile","replay","audit"])C("unstarted stage never executed "+prefix+"-"+kind,!Object.hasOwn(M,"stages/"+prefix+"-"+kind+".json")&&!Object.hasOwn(M,"stages/"+prefix+"-"+kind+".started.json")&&!Object.hasOwn(M,"logs/"+prefix+"-"+kind+".log"));
}
C("exact four original native stage receipts",eq(records.filter(r=>/^stages\/[^/]+\.json$/.test(r.path)&&!r.path.endsWith(".started.json")).map(r=>r.path).sort(),stages.map(x=>x.path).sort()));
C("exact four original started receipts",eq(records.filter(r=>/^stages\/[^/]+\.started\.json$/.test(r.path)).map(r=>r.path).sort(),stages.map(x=>"stages/"+x.name+".started.json").sort()));
C("exact four raw native logs",eq(records.filter(r=>/^logs\/[^/]+\.log$/.test(r.path)).map(r=>r.path).sort(),stages.map(x=>"logs/"+x.name+".log").sort()));
C("only original accepted first-module receipt",eq(records.filter(r=>r.path.startsWith("accepted-modules/")).map(r=>r.path),["accepted-modules/"+first.module+".json"]));
const attempt=J("native-attempt-result.json"),failure=J("phase-execute-failure.json"),started=J("native-attempt-started.json");
C("original partial attempt never whole success",attempt.status==="FAILED"&&attempt.mode==="standalone"&&attempt.native_stage_count===4&&eq(attempt.completed_modules,[first.module])&&eq(attempt.produced_objects,objects));
C("exact original attempt receipt order",eq(attempt.receipts,stages.map(x=>({name:x.name,sha256:P(x.path).sha256,status:x.receipt.status}))));
C("actual execute failure identity",failure.status==="FAILED"&&failure.phase==="execute"&&failure.type==="AssertionError"&&failure.message==="02-compile failed; actual evidence retained"&&failure.source_commit===head&&failure.canonical_verifier_invoked===false);
C("original native-attempt start identity",started.head===head&&started.scope_sha256===sh&&started.mode==="standalone");
C("actual total time bound",Number.isFinite(attempt.aggregate_wall_seconds)&&attempt.aggregate_wall_seconds<=1200);
C("original stage ordering and same context",stages.every((x,i)=>x.receipt.cwd===stages[0].receipt.cwd&&x.receipt.aggregate_wall_seconds<=(i+1<stages.length?stages[i+1].receipt.aggregate_wall_seconds:attempt.aggregate_wall_seconds)));
for(let i=0;i<targets.length;i++){const t=targets[i],rel=t.module.replace(/\./g,"/");C("complete actual context source "+t.module,eq(inventory.files[rel+".lean"],{bytes:t.source_bytes,sha256:t.source_sha256}));C("complete actual context audit "+t.module,eq(inventory.files["ImportedAudit"+(i+1)+".lean"],{bytes:t.audit_bytes,sha256:t.audit_sha256}));}
C("actual context retained first object",eq(inventory.files[first.module.replace(/\./g,"/")+".olean"],objects[first.module]));
C("no target trace or ledger synthetic acceptance",!records.some(r=>/^actual-target-files\/.+\.trace$/.test(r.path))&&!Object.keys(inventory.files).some(p=>p.endsWith(".trace")||p.includes("kernel-replay-ok")));
C("complete original manifest member set",eq(Object.keys(manifest.files).sort(),records.filter(r=>r.path!=="artifact-bindings.json").map(r=>r.path).sort()));
for(const [path,pin] of Object.entries(manifest.files))C("original manifest pin "+path,eq(P(path),pin));
return{status:"ORIGINAL_PARTIAL_STANDALONE_FIRST_MODULE_ACCEPTANCE_BOUND_SECOND_FAILED_TWO_UNSTARTED",checks,source_commit:head,activation_base:base,run_id:51800149642,job_id:160141239906,run_attempt:1,scope_sha256:sh,context_sha256:ch,accepted_modules:accepted,native_stages:stages,scope,context,acceptance:null,full_cohort_acceptance_present:false,attempt,failure,failed_modules:[failed.module],unstarted_modules:targets.slice(2).map(t=>t.module),old_proof_credit:0,new_native_commands:0};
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
