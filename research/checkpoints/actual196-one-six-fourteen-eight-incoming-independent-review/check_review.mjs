import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {dirname,join} from 'node:path';

function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}


function reviewTask32(input,api,H){
 const c=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);function ck(n,p){c.push({name:n,pass:!!p});if(!p)throw Error(n);}
 const s=input.source,a=input.audit,ns="P196.Actual196NongrowthAdjacency.OneSixFourteenEightIncoming",name="actual196_one_six_fourteen_eight_incoming",key=ns+"."+name;
 const start=s.indexOf("theorem "+name)+("theorem "+name).length,raw=s.slice(start,s.indexOf(":=",start));
 ck("whole.source.pin",eq(H(s),input.source_pin));ck("whole.audit.pin",eq(H(a),input.audit_pin));
 ck("one.public.endpoint",eq([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[name]));
 ck("fourteen.declarations",[...s.matchAll(/^(?:private )?(?:def|theorem) /gm)].length===14);
 ck("thirteen.private.declarations",[...s.matchAll(/^private (?:def|theorem) /gm)].length===13);
 ck("no.holes.axioms",!/\b(sorry|admit)\b|^\s*(axiom|opaque)\s/m.test(s+a));
 ck("raw.full.1154",H(raw).bytes===1154);
 for(const map of ["raw_public_types","raw_expanded_types"])ck(map,api[map][key]===raw);
 for(const map of ["full_public_types","full_expanded_types"])ck(map,api[map][key]===raw.trim());
 const callers=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 ck("all.nine.arguments",api.explicit_argument_counts[key]===9&&eq(api.argument_order[key],callers));
 ck("one.full.imported.type",api.explicit_imported_types===1&&api.full_type_count===1&&api.full_endpoint_count===1);
 ck("expanded.audit.raw",a.includes("example"+raw+":="));
 ck("complete.audit.call",a.replace(/\s+/g," ").includes(key+" "+callers.join(" ")));
 ck("source.axiom.endpoint",s.split("#print axioms "+key).length===2);
 ck("audit.axiom.endpoint",a.split("#print axioms "+key).length===2);
 ck("source.audit.current.api",["bytes","sha256","git_blob"].every(k=>H(s)[k]===api.source[k]&&H(a)[k]===api.audit[k]));
 ck("two.accepted.imports",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
 function block(text,n){const m=text.match(new RegExp("^(?:private )?(?:def|theorem) "+n+"\\b","m"));if(!m)throw Error(n);const tail=text.slice(m.index),next=tail.slice(1).search(/^(?:private )?(?:def|theorem) /m);return (next>=0?tail.slice(0,next+1):tail.slice(0,tail.indexOf("\nend "))).trimEnd()+"\n";}
 for(const n of input.dependencies.literal_utility_donor.names)ck("literal.utility."+n,block(s,n)===block(input.utility_source,n));
 for(const n of input.dependencies.literal_scalar_donor.names)ck("literal.scalar."+n,block(s,n)===block(input.scalar_source,n));
 ck("exact.nine.plus.one.donors",input.dependencies.literal_utility_donor.names.length===9&&input.dependencies.literal_scalar_donor.names.length===1);
 ck("utility.existing.genuine59",JSON.parse(input.utility_genuine).checks_passed===59&&JSON.parse(input.utility_genuine).checks_failed===0&&JSON.parse(input.utility_genuine).native_acceptance===false);
 ck("scalar.existing.genuine161",JSON.parse(input.scalar_genuine).checks_passed===161&&JSON.parse(input.scalar_genuine).checks_failed===0&&JSON.parse(input.scalar_genuine).native_acceptance===false);
 ck("width5.reflection",s.includes("have hsym := ha.2.2.2.1 1")&&s.includes("have hind : W-1-1 = 3")&&s.includes("rw [hind,h1,h3] at hsym"));
 ck("no-overflow.outer-one.excluded",s.includes("DecimalPrefixObstruction.no_overflow_outer_ge_two")&&s.includes("have hg : carry (columnSum p L) L = 1"));
 ck("same.canonical.previous.clock",raw.includes("Canonical (orbit 196 (k-1)) p (W-1)")&&raw.includes("∃ p : Nat → Nat, ∃ a : Nat"));
 ck("full.next-width.and.join",raw.includes("nextWidth (columnSum p (W-1)) (W-1) = W")&&raw.includes("∀ i : Nat, i < W"));
 ck("all.three.history-vectors",raw.includes("[10,5+9*a,18,9]")&&raw.includes("[0,1,a,1,1]")&&raw.includes("[1,a,1,0,0]"));
 ck("third.nine.wrap.retained",s.includes("(x = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨"));
 ck("wrap.excluded.by.same.fourth",s.includes("rw [ho3,hx9,hl3zero,hc0] at hbad")&&s.includes("have hregular : q 2 = 18 ∧ b = 1"));
 ck("actual.a.bit.preserved",raw.includes("a ≤ 1 ∧")&&!raw.includes("a = 1 ∧")&&!raw.includes("a = 0 ∧"));
 ck("no.native.promotion",api.native_acceptance===false&&input.native_acceptance===false&&input.lean_execution===false);
 ck("documentary.api.schema.correction.only",input.api_schema_correction.source_changed===false&&input.api_schema_correction.audit_changed===false&&input.api_schema_correction.types_changed===false);
 return {checks:c,checks_passed:c.length,checks_failed:c.filter(x=>!x.pass).length};
}
const here=dirname(fileURLToPath(import.meta.url)),input=JSON.parse(readFileSync(join(here,'REVIEW_INPUT.json'),'utf8'));
const result=reviewTask32(input,input.api,H);process.stdout.write(JSON.stringify(result,null,2)+'\n');
