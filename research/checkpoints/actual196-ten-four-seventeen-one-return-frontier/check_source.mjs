import {readFileSync} from "node:fs";

function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}

function checkTask39(I,H){
 const checks=[],ck=(name,b)=>{checks.push({name,pass:!!b});if(!b)throw Error(name);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(s,p)=>["bytes","sha256","git_blob"].every(k=>H(s)[k]===p[k]);
 const s=I.source,a=I.audit,A=I.api;
 ck("complete.source.pin",pin(s,A.source_pin));ck("complete.audit.pin",pin(a,A.audit_pin));
 ck("source.imports.exact",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),A.imports));
 ck("audit.import.exact",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[A.module]));
 ck("no.proof.placeholder.or.new.axiom",!/^\s*(sorry|admit|axiom)\b/m.test(s));
 ck("strict.source.options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&!s.includes("set_option linter.unusedVariables false"));
 const all=[...s.matchAll(/^(private )?(?:theorem|def|structure) ([A-Za-z0-9_]+)\b/gm)];
 ck("32.unique.declarations",all.length===32&&new Set(all.map(x=>x[2])).size===32);
 const pubs=[...s.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...a.matchAll(/^example\b/gm)];
 ck("two.complete.public.imported.types",pubs.length===2&&ex.length===2&&A.explicit_imported_types===2);
 for(let i=0;i<2;i++){
  const m=pubs[i],n=A.module+"."+m[1],raw=s.slice(m.index+m[0].length,s.indexOf(":=",m.index)),m2=ex[i],eraw=a.slice(m2.index+m2[0].length,a.indexOf(":=",m2.index));
  ck("endpoint.order."+i,n===A.endpoints[i]);ck("raw.public."+i,raw===A.raw_public_types[n]);ck("raw.imported."+i,eraw===A.raw_expanded_types[n]);ck("full.public."+i,raw.trim()===A.full_public_types[n]);ck("full.imported."+i,eraw.trim()===A.full_expanded_types[n]);ck("same.full.type."+i,raw.trim()===eraw.trim());
  ck("nine.callers."+i,A.explicit_argument_counts[n]===9&&eq(A.argument_order[n],["k","W","d","hcanon","hW","h0","h1","h2","h3"]));
  ck("complete.call."+i,a.includes("exact "+n+" k W d hcanon hW h0 h1 h2 h3"));
  ck("type.pin."+i,pin(raw,A.raw_public_type_pins[n]));
  ck("derived.width9."+i,raw.includes("9 ≤ W")&&raw.includes("(hW : 5 ≤ W)"));
 }
 ck("source.prints.exact",eq([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),A.endpoints));
 ck("audit.prints.exact",eq([...a.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),A.endpoints));
 for(const d of I.donors)ck("complete.donor."+d.origin.commit,pin(d.source,d.origin));
 for(const d of I.inherited){const origin=I.donors.find(x=>x.origin.commit===d.origin.commit);ck("literal.declaration."+d.name,origin.source.includes(d.declaration.trimEnd())&&s.includes(d.declaration));}
 ck("exact21.literal.declarations",I.inherited.length===21&&I.dependencies.literal_count===21);
 const start=s.indexOf("theorem actual196_ten_four_seventeen_one_four_step_frontier"),composite=s.slice(start,s.indexOf("\nend ",start));
 ck("three.actual.predecessor.bindings",(composite.match(/:=\s*\n\s*actual_predecessor /g)||[]).length===3);
 for(const w of["p","q","r"]){ck("canonical."+w,composite.includes("Canonical (orbit 196 "+({p:"(k-1)",q:"((k-1)-1)",r:"(((k-1)-1)-1)"}[w])+") "+w+" W"));ck("full.join."+w,composite.includes("nextColumns (columnSum "+w+" W) W i = columnSum "));}
 for(const row of I.profiles){const p=s.indexOf("private theorem "+row.name),q=s.indexOf("\nprivate theorem",p+1),end=q<0?s.indexOf("\ntheorem ",p+1):q,body=s.slice(p,end);ck("profile.columns."+row.name,body.includes("[p 0,p 1,p 2,p 3] = ["+row.xs.join(",")+"]"));ck("profile.low."+row.name,body.includes("= ["+row.lo.join(",")+"]"));ck("profile.high."+row.name,body.includes("["+row.hi.join(",")+"] := by"));}
 ck("same.fourth.actual.clock",composite.includes("Canonical (orbit 196 ((((k-1)-1)-1)-1)) s (W-1)"));
 ck("terminal.profile.retained",composite.includes("[10,4+9*a,7,9]")&&composite.includes("[0,1,a,0,0]")&&composite.includes("[1,a,0,1,1]"));
 ck("terminal.second.bit.unselected",composite.includes("∃ a : Nat")&&composite.includes("a ≤ 1")&&!composite.includes("a = 0"));
 ck("no.global.resolution.claim",A.native_acceptance===false&&A.source_status==="SOURCE_ONLY_UNCOMPILED");
 return {checks,passed:checks.length,failed:0,native_acceptance:false};
}
const I=JSON.parse(readFileSync(new URL("./AUTHOR_INPUTS.json",import.meta.url),"utf8"));const result=checkTask39(I,H);process.stdout.write(JSON.stringify(result,null,2)+"\n");
