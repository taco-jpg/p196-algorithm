import {execFileSync} from "node:child_process";
function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}



function checkTask41(source,audit,api,donor30,donor39,donor39api,bindings,specs,profiles,H){
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
const mod="P196.Actual196NongrowthAdjacency.TenThirteenSevenNineReturnObstruction";
ck("source.pin",pin(source,api.source_pin));ck("audit.pin",pin(audit,api.audit_pin));ck("module",api.module===mod&&source.includes("namespace "+mod)&&source.includes("end "+mod));
ck("source.only",api.source_status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false);
ck("strict.options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&!/set_option\s+linter.*false/.test(source));
ck("no.unverified.proof.tokens",! /\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|opaque)\s/m.test(source+"\n"+audit));
const pub=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)([\s\S]*?):= by/gm)],priv=[...source.matchAll(/^private (?:def|theorem) ([A-Za-z0-9_]+)/gm)];
ck("two.public.endpoints",pub.length===2&&api.endpoints.length===2&&api.explicit_imported_types===2);
ck("twentyfour.private.declarations",priv.length===24);
ck("four.exact.imports",eq([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction","P196.Actual196NongrowthAdjacency.TenFourSeventeenOneReturnFrontier"]));
const expectedArgs=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
for(const p of pub){const name=mod+"."+p[1],raw=p[2],header=raw.slice(0,raw.indexOf(" :\n")),args=[...header.matchAll(/\(([^():]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
ck("public.raw."+p[1],api.raw_public_types[name]===raw);
ck("public.trimmed."+p[1],api.full_public_types[name]===raw.trim());
ck("imported.raw."+p[1],api.raw_expanded_types[name]===raw&&audit.includes("example"+raw+":= by\n  exact "+name+" "+expectedArgs.join(" ")));
ck("imported.trimmed."+p[1],api.full_expanded_types[name]===raw.trim());
ck("caller.arguments."+p[1],eq(args,expectedArgs)&&eq(api.argument_order[name],expectedArgs)&&api.explicit_argument_counts[name]===9);
ck("raw.pin."+p[1],pin(raw,api.raw_public_type_pins[name]));
}
ck("source.axiom.commands",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.endpoints));
ck("audit.axiom.commands",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.endpoints));
const blocks=s=>{const m=[...s.matchAll(/^(?:private )?(?:def|theorem) (\w+)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.indexOf("\nend ",x.index))]));};
const current=blocks(source),old=blocks(donor30);
ck("seventeen.literal.donors",bindings.length===17);
for(const b of bindings){ck("donor.literal."+b.name,current[b.name]===old[b.name]);ck("donor.pin."+b.name,pin(current[b.name],b.block_pin));}
const parent="P196.Actual196NongrowthAdjacency.TenFourSeventeenOneReturnFrontier.actual196_ten_four_seventeen_one_four_step_frontier",raw=api.raw_public_types[mod+".actual196_ten_four_seventeen_one_low_second_frontier"];
ck("whole.parent.payload.inverse",raw.replace(" ∧ a = 0","")===donor39api.raw_public_types[parent]);
ck("parent.raw.source.binding",donor39.includes("theorem actual196_ten_four_seventeen_one_four_step_frontier"+donor39api.raw_public_types[parent]+":= by"));
ck("extension.exact.ten.bytes",H(raw).bytes===H(donor39api.raw_public_types[parent]).bytes+10);
ck("parent.explicit.call",source.includes("TenFourSeventeenOneReturnFrontier.actual196_ten_four_seventeen_one_four_step_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
for(const s of specs){const b=current[s.name];ck("scalar.complete."+s.name,b.includes("NgCell x "+s.lo+" "+s.hi+" "+s.y+" a b")&&b.includes("x = "+s.x+" ∧ a = "+s.a+" ∧ b = "+s.b));ck("scalar.binary."+s.name,b.includes("rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl"));}
for(const p of profiles){const b=current[p.name];ck("profile.exact.columns."+p.name,b.includes("[p 0,p 1,p 2,p 3] = ["+p.x.join(",")+"]"));ck("profile.growing.exclusion."+p.name,b.includes("exact "+p.growing));for(let i=0;i<4;i++)ck("profile.cell."+p.name+"."+i,b.includes("change NgCell (p "+i+") "+p.lo[i]+" "+p.hi[i]+" "+p.y[i]+" (carry p "+(i+1)+") (carry p (L-"+(i+1)+")) at hcell"+i));}
ck("actual.bound.exact",source.includes("TenThirteenEightReturnObstruction.actual196_one_six_thirteen_fourth_ge_seven (((k-1)-1)-1) W r hcanR hW"));
ck("terminal.fourth.three",source.includes("have hlast : columnSum r W 3 = 3 := hr.2.2.2"));
ck("selector.same.fourth.clock",source.includes("actual196_ten_thirteen_seven_nine_impossible ((((k-1)-1)-1)-1) (W-1) s"));
return{status:"AUTHOR_SOURCE_API_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,qualification:"Source/interface checks only; no Lean compilation or new mathematical admission."};
}
const PREFIX="research/checkpoints/actual196-ten-thirteen-seven-nine-return-obstruction",CORE=process.argv[2]||"HEAD";
const get=(ref,path)=>execFileSync("git",["show",ref+":"+path],{encoding:"utf8",maxBuffer:16777216});
const source=get(CORE,PREFIX+"/sources/TenThirteenSevenNineReturnObstruction.lean.txt"),audit=get(CORE,PREFIX+"/sources/ImportedAudit.lean.txt"),api=JSON.parse(get(CORE,PREFIX+"/API_BINDINGS.json")),bindings=JSON.parse(get(CORE,PREFIX+"/DEPENDENCY_BINDINGS.json")),input=JSON.parse(get(CORE,PREFIX+"/ARITHMETIC_INPUTS.json"));
const refs=JSON.parse(get(CORE,PREFIX+"/AUTHOR_INPUTS.json")).references,bodies=Object.fromEntries(refs.map(r=>{const b=get(r.commit,r.path);if(!["bytes","sha256","git_blob"].every(k=>H(b)[k]===r[k]))throw Error("Reference "+r.role);return[r.role,b];}));
const result=checkTask41(source,audit,api,bodies["literal-private-donor"],bodies["complete-parent-source"],JSON.parse(bodies["complete-parent-api"]),bindings.literal_donors,input.scalar_specs,input.profile_specs,H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
