function sha256(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}const n=a.length,hi=Math.floor(n/536870912),lo=(n*8)>>>0;a.push(128);while(a.length%64!==56)a.push(0);for(let i=3;i>=0;i--)a.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)a.push((lo>>>(8*i))&255);const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));for(let p=0;p<a.length;p+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[p+4*j]<<24)|(a[p+4*j+1]<<16)|(a[p+4*j+2]<<8)|a[p+4*j+3];for(let j=16;j<64;j++){const u=w[j-15],v=w[j-2];w[j]=((r(u,7)^r(u,18)^(u>>>3))+w[j-16]+(r(v,17)^r(v,19)^(v>>>10))+w[j-7])>>>0;}let [b,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&h))+k[j]+w[j])>>>0,t2=((r(b,2)^r(b,13)^r(b,22))+((b&c)^(b&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=b;b=(t1+t2)>>>0;}const v=[b,c,d,e,f,g,h,i];for(let j=0;j<8;j++)H[j]=(H[j]+v[j])>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}

function qualify(I){
 const checks=[],add=(name,ok,evidence=null)=>checks.push({name,ok:!!ok,evidence}),flat=s=>s.replace(/\s+/g,""),len=s=>Array.from(s).reduce((a,c)=>a+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:c.codePointAt(0)<65536?3:4),0),A=I.acceptance;
 add("original exact acceptance status",A.status==="COMPILE_REPLAY_AUDIT_PASS"&&I.result.accepted===true&&I.result.status==="COMPILE_REPLAY_AUDIT_PASS");
 for(const[k,s]of [["source",I.source],["audit",I.audit]])add("whole "+k+" original binding",len(s)===A[k].bytes&&sha256(s)===A[k].sha256);
 add("six full imported public types",A.endpoints.length===6&&A.full_imported_types_literal&&A.endpoints.every(name=>flat(I.audit).includes(flat("example"+A.raw_public_types[name]+" := by"))&&I.audit.includes(A.calls[name])));
 add("public width guards retained",A.raw_public_types[A.endpoints[5]].includes("(hW : 6 ≤ W)")&&A.endpoints.slice(0,5).every(x=>A.raw_public_types[x].includes("(hW : 5 ≤ W)")));
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 for(const kind of ["compile","replay","audit"]){
   const s=I.stages[kind],a=A.stages.find(x=>x.kind===kind);
   add(kind+" exact original stage",JSON.stringify(s)===JSON.stringify(a)&&s.status==="PASS"&&s.returncode===0&&!s.timed_out);
   add(kind+" source and audit frozen",s.source_before.source.git_blob===A.source.git_blob&&s.source_before.audit.git_blob===A.audit.git_blob&&JSON.stringify(s.source_before)===JSON.stringify(s.source_after));
   add(kind+" original object binding",JSON.stringify(s.object_after)===JSON.stringify({bytes:A.object.bytes,sha256:A.object.sha256,git_blob:A.object.git_blob})&&(kind==="compile"?s.object_before===null:JSON.stringify(s.object_before)===JSON.stringify(s.object_after)));
   add(kind+" exact original stdout",sha256(I.logs[kind])===s.stdout.sha256&&len(I.logs[kind])===s.stdout.bytes);
   add(kind+" pinned single worker and memory bound",s.environment.LEAN_NUM_THREADS==="1"&&s.address_space_limit_bytes===8589934592&&s.providers_unchanged);
   if(kind!=="replay"){
     const parsed=Object.fromEntries([...I.logs[kind].matchAll(/'([^']+)' depends on axioms: \[([^\]]*)\]/g)].map(x=>[x[1],x[2].split(",").map(y=>y.trim()).filter(Boolean)]));
     add(kind+" six standard-axiom lists observed",A.endpoints.every(x=>parsed[x]?.length===3&&parsed[x].every(y=>allowed.has(y))));
     add(kind+" strict compiler flags",["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"].every(x=>s.command.includes(x)));
   }else add("official replay targets exact original module",s.command[0].includes("lean4checker-e11f65c651edd58d68ba260015d2bfde5102cd7f")&&s.command.at(-1)===A.module);
 }
 const old=I.baseline.providers;
 const closure=I.original_input.providers.providers;
 add("five original closure modules",closure.length===5);
 for(const row of closure){
   const body=I.provider_sources[row.module],imps=[...body.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim());
   add("original source/imports "+row.module,len(body)===row.source.bytes&&sha256(body)===row.source.sha256&&JSON.stringify(imps)===JSON.stringify(row.imports));
   if(old[row.module])add("shared original object exact "+row.module,old[row.module].source.sha256===row.source.sha256&&old[row.module].object.sha256===row.object.sha256&&old[row.module].object.bytes===row.object.bytes);
 }
 add("foundation null historical Git pin is resolved by original receipt",I.original_input.providers.received.some(x=>x.module==="P196.Foundations.LychrelDigitSums"&&x.role==="object"&&x.git_blob===old["P196.Foundations.LychrelDigitSums"].object.git_blob&&x.sha256===old["P196.Foundations.LychrelDigitSums"].object.sha256));
 add("new target imports only its exact accepted M202 parent",JSON.stringify([...I.source.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1].trim()))===JSON.stringify(["P196.Actual196NongrowthAdjacency.TwelveNineStrictReturn"]));
 return{schema:"p196.M203.existing-supplier-qualification.v1",status:checks.every(x=>x.ok)?"EXISTING_ORIGINAL_RECEIPTS_QUALIFIED":"QUALIFICATION_FAILED",checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,original_stage_count:3,original_full_public_types:6,new_proof_actions:0,object_acquisitions:0,accepted_rebuilds:0,accepted_replays:0,qualification:"Original three stages and six complete imported types are reused. No fourth gate is fabricated. The exact object is held remotely at its original Git blob; no binary download or new local custody is claimed. Four historical imported-provider authorities remain as recorded, not re-proved."};
}
