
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

function compact(s){return s.replace(/\s+/g,'');}

function verify(I){
 const records=[],findings=[];
 function ck(label,condition,detail={}){records.push({label,pass:!!condition,detail});if(!condition){const e=Error(label);e.review={status:"FAIL",records,checks:records.length};throw e;}}
 function hash(label,item){const b=utf8(item.raw);ck(label+" bytes",b.length===item.pin.bytes);ck(label+" git",gitBlob(b)===item.pin.git_blob);ck(label+" SHA256",sha256(b)===item.pin.sha256);}
 for(const[k,v]of Object.entries(I.evidence))hash(k,v);
 hash("failed source",I.failedSource);hash("repaired source",I.repairedSource);hash("unchanged audit",I.audit);
 const compile=JSON.parse(I.evidence.compile.raw),oldRepair=JSON.parse(I.evidence.ownerRepair.raw),control=JSON.parse(I.evidence.control.raw),job=JSON.parse(I.evidence.jobResult.raw),module=JSON.parse(I.evidence.moduleResult.raw),reuse=JSON.parse(I.evidence.dependencyReuse.raw);
 ck("failed exact source SHA",compile.source_sha256===I.failedSource.pin.sha256);
 ck("old repair same compiled source",oldRepair.source_sha256===compile.source_sha256&&oldRepair.source_bytes===I.failedSource.pin.bytes);
 ck("old repair scope exactly predicates",oldRepair.replacement.old===".all knownRankLe 0 = true"&&oldRepair.replacement.new===".all (knownRankLe 0) = true"&&oldRepair.replacement.count===3);
 ck("old repair declared pre-native",oldRepair.new_native_executions===0&&oldRepair.reason.includes("pre-native"));
 ck("first failure primary",I.evidence.log.raw.includes("ElevenGrandparentGrowth.lean:26:51: error: failed to synthesize\n  Decidable"));
 ck("log matches receipt",I.evidence.log.pin.sha256===compile.log_sha256);
 ck("failed command strict compiler",compile.command[0]==="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"&&compile.command.includes("-DwarningAsError=true")&&compile.command.includes("-j1"));
 ck("failed exact target input",compile.command.at(-1).endsWith("/P196/Direct196Nongrowth/ElevenGrandparentGrowth.lean"));
 ck("attempt charged exact elapsed",compile.exit_code===1&&compile.status==="FAIL"&&compile.seconds===11.601137983999998);
 ck("original limits preserved",compile.limits.memory_bytes===8589934592&&compile.limits.cpu_seconds===1200&&compile.limits.wall_seconds===1200);
 ck("job records exactly one failed native",job.status==="FAILED"&&job.native_processes===1&&job.accepted_modules.length===0&&job.source_commit==="0a916424b61e841bed175b3e4366cdf4c8590da6");
 ck("module has no completed records",module.status==="FAILED"&&module.completed_records.length===0&&module.native_processes_total===1);
 ck("actual saved source identity",I.actualTree.tree.find(x=>x.path==="ElevenGrandparentGrowth.lean").sha===I.failedSource.pin.git_blob);
 ck("actual saved target object absent",!I.actualTree.tree.some(x=>x.path==="ElevenGrandparentGrowth.olean"));
 ck("dependencies originally reused",reuse.dependency_compilations===0&&reuse.dependency_replays===0&&reuse.accepted_prior_targets.length===0);
 ck("audit bound to original control",I.audit.pin.bytes===control.audit_bytes&&I.audit.pin.sha256===control.audit_sha256&&compile.audit_source_sha256===I.audit.pin.sha256);
 const old=I.failedSource.raw,now=I.repairedSource.raw;
 ck("exact one insertion",now.split(I.insert).length===2);
 ck("all original bytes exact inverse",now.replace(I.insert,"")===old);
 ck("insertion before original knownRankLe",now.includes(I.insert+"def knownRankLe (bound : Nat) (w : Word) : Bool := decide\n"));
 ck("addition262 UTF8 bytes",utf8(I.insert).length===262&&I.repairedSource.pin.bytes-I.failedSource.pin.bytes===262);
 ck("one private instance only",(I.insert.match(/^private instance /gm)||[]).length===1&&!/\b(?:theorem|axiom|sorry|admit|noncomputable|Classical)\b/.test(I.insert));
 ck("constructive instance exact type",compact(I.insert.slice(0,I.insert.indexOf(":= by")))==="privateinstancerankLookupDecidable(bound:Nat)(entry:OptionNat):Decidable(matchentrywith|none=>False|somer=>r≤bound)");
 ck("exhaustive Option split",I.insert.includes("cases entry with")&&I.insert.includes("| none =>")&&I.insert.includes("| some r =>"));
 ck("none proof is constructive False refutation",I.insert.includes("| none => exact isFalse (fun h => h)"));
 ck("some proof uses existing Nat decidability",I.insert.includes("| some r => exact Nat.decLe r bound")&&I.evidence.log.raw.includes("'Nat.decLe'"));
 ck("no domain or rank-table change",now.slice(now.indexOf("def knownRankLe"))===old.slice(old.indexOf("def knownRankLe")));
 const definitions=["middleRoots","directCuts","freshCuts","cutRoots","growthTargets","retainedTargets","retainedPairs"];
 for(const name of definitions){const line=old.split("\n").find(x=>x.startsWith("def "+name+" "));ck("literal table "+name,!!line&&now.includes(line));}
 const rows=[...old.matchAll(/private theorem row_(\d{3})\s*:/g)].map(x=>x[1]);
 ck("33 row declarations retained",rows.length===33);
 for(const name of rows){const marker="private theorem row_"+name,at=old.indexOf(marker),end=old.indexOf("\nprivate theorem ",at+marker.length),body=end<0?old.slice(at):old.slice(at,end);ck("row body literal "+name,now.includes(body));}
 ck("public4 list unchanged",control.endpoints.length===4);
 for(const endpoint of control.endpoints){const name=endpoint.split(".").at(-1),marker="theorem "+name,at=old.indexOf(marker);ck("old public declaration present "+name,at>=0);const rest=old.slice(at),cut=rest.slice(marker.length).search(/\n(?:theorem |private theorem |#print axioms |end )/),text=cut<0?rest:rest.slice(0,marker.length+cut);ck("public proof/type literal "+name,now.includes(text));ck("same fully applied audit "+name,I.audit.raw.includes(endpoint));}
 ck("no axiom or warning suppression introduced",!I.insert.includes("set_option")&&!I.insert.includes("sorry")&&!I.insert.includes("admit"));
 ck("saved constructor is separate",I.buildInput.genuine_create===true&&I.builder.genuine_create===true);
 ck("no later-acceptance claim",I.qualification.includes("No row/certificate/ancestor/native replay")&&I.qualification.includes("no later global acceptance"));
 findings.push(
 "Saved job51756536259_1 failed strict compile at source7f89, exit1,11.601137983999998seconds; no target object, replay or audit is recorded.",
 "The first recorded defect is missing Decidable synthesis for the Option Nat match predicate inside knownRankLe; downstream decide diagnostics do not establish false mathematical rows.",
 "The saved3c808 parentheses repair preceded this attempt: its exact byte/SHA pin is the compiled source. It is not a repair of the recorded Decidable failure.",
 "The proposed262-byte insertion provides the two constructive Option cases: False is refuted, and some r uses Nat.decLe r bound.",
 "knownRankLe itself and every byte after it remain literal; all33 historical row proof bodies, rank tables, four public declarations and audit are unchanged.",
 "This check evaluates no Lean declaration, row predicate, predecessor enumeration or accepted certificate.",
 "The first repair source is uncompiled and receives no native acceptance through this report.365 retains the later-binding inquiry and sole native route."
 );
 return {schema:"p196-grandparent-growth-repair-author-report-v1",status:"PASS_STATIC_DELTA_AND_SAVED_EVIDENCE",author:386,owner:370,checks:records.length,findings:findings.length,records,findingsText:findings,source:I.repairedSource.pin,audit:I.audit.pin,failedSource:I.failedSource.pin,diagnosis:I.diagnosis,comparisons:1,sourceBuilds:1,newNative:0,oldCertificateReplays:0,qualification:I.qualification};
}
