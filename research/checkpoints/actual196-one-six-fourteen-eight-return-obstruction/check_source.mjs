import {execFileSync} from 'node:child_process';

function U(s){const a=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>6),128|(c&63));else if(c<65536)a.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else a.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return a;}
function pad(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(const x of [hi,lo])b.push(x>>>24,(x>>>16)&255,(x>>>8)&255,x&255);return b;}
const hex=x=>(x>>>0).toString(16).padStart(8,"0"),rot=(x,n)=>((x<<n)|(x>>>(32-n)))>>>0,rr=(x,n)=>((x>>>n)|(x<<(32-n)))>>>0;
function S1(a){const b=pad(a),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Uint32Array(80);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let[a,c,d,e,f]=h;for(let j=0;j<80;j++){const g=j<20?((c&d)|(~c&e)):j<40?(c^d^e):j<60?((c&d)|(c&e)|(d&e)):(c^d^e),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rot(a,5)+g+f+k+w[j])>>>0;f=e;e=d;d=rot(c,30);c=a;a=t;}for(const[j,x]of[a,c,d,e,f].entries())h[j]=(h[j]+x)>>>0;}return h.map(hex).join("");}

const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
function S256(a){const b=pad(a),h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Uint32Array(64);for(let p=0;p<b.length;p+=64){for(let j=0;j<16;j++)w[j]=((b[p+4*j]<<24)|(b[p+4*j+1]<<16)|(b[p+4*j+2]<<8)|b[p+4*j+3])>>>0;for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))>>>0;}let[a,c,d,e,f,g,i,j]=h;for(let n=0;n<64;n++){const t1=(j+(rr(f,6)^rr(f,11)^rr(f,25))+((f&g)^(~f&i))+K[n]+w[n])>>>0,t2=((rr(a,2)^rr(a,13)^rr(a,22))+((a&c)^(a&d)^(c&d)))>>>0;j=i;i=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}for(const[n,x]of[a,c,d,e,f,g,i,j].entries())h[n]=(h[n]+x)>>>0;}return h.map(hex).join("");}
const HC=new Map();function H(s){if(HC.has(s))return HC.get(s);const b=U(s),r={bytes:b.length,sha256:S256(b),git_blob:S1(U("blob "+b.length+"\0").concat(b))};HC.set(s,r);return r;}


function checkSource(source,audit,api,deps,donor,H) {
 const checks=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const add=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const ns="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction";
 const names=["actual196_two_thirteen_third_le_eleven","actual196_ten_five_eighteen_impossible","actual196_ten_fourteen_eighteen_nine_impossible","actual196_one_six_fourteen_eight_impossible"];
 const orders=[["k","W","d","hcanon","hW","h0","h1"],["k","W","d","hcanon","hW","h0","h1","h2"],["k","W","d","hcanon","hW","h0","h1","h2","h3"],["k","W","d","hcanon","hW","h0","h1","h2","h3"]];
 const expectedRaw=[181,192,220,218];
 add("source.pin",["bytes","sha256","git_blob"].every(k=>H(source)[k]===api.source[k]));
 add("audit.pin",["bytes","sha256","git_blob"].every(k=>H(audit)[k]===api.audit[k]));
 add("source.no.holes.or.new.axioms",!/\b(sorry|admit)\b|^\s*(axiom|opaque)\s/m.test(source));
 add("audit.no.holes.or.new.axioms",!/\b(sorry|admit)\b|^\s*(axiom|opaque)\s/m.test(audit));
 add("four.endpoints",eq([...source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names));
 add("four.examples",(audit.match(/^example/gm)||[]).length===4);
 add("pending.native",api.native_acceptance===false&&api.source_status==="SOURCE_ONLY_UNCOMPILED");
 add("imports.exact",eq([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),deps.direct_imports.map(x=>x.module)));
 for(let i=0;i<names.length;i++){
  const name=names[i],key=ns+"."+name,start=source.indexOf("theorem "+name)+("theorem "+name).length,end=source.indexOf(":=",start),raw=source.slice(start,end);
  add("raw.bytes."+name,H(raw).bytes===expectedRaw[i]);
  add("raw.public."+name,api.raw_public_types[key]===raw);
  add("raw.audit."+name,api.raw_expanded_types[key]===raw&&audit.includes("example"+raw+":= by"));
  add("full.public."+name,api.full_public_types[key]===raw.trim());
  add("full.expanded."+name,api.full_expanded_types[key]===raw.trim());
  add("caller.order."+name,eq(api.argument_order[key],orders[i])&&api.explicit_argument_counts[key]===orders[i].length);
  add("caller.exact."+name,audit.includes("exact "+key+" "+orders[i].join(" ")+"\n"));
  add("axioms.source."+name,source.split("#print axioms "+key).length===2);
  add("axioms.audit."+name,audit.split("#print axioms "+key).length===2);
 }
 function block(s,name){const re=new RegExp("^(?:private )?(?:def|theorem) "+name+"\\b","m"),m=s.match(re);if(!m)throw Error(name);const tail=s.slice(m.index);const next=tail.slice(1).search(/^(?:private )?(?:def|theorem) /m);return (next>=0?tail.slice(0,next+1):tail.slice(0,tail.indexOf("\nend "))).trimEnd()+"\n";}
 for(const name of deps.literal_utility_donor.names)add("literal.donor."+name,block(source,name)===block(donor,name));
 add("minimal.unaccepted.imports",deps.direct_imports.filter(x=>x.status.startsWith("SOURCE_ONLY")).length===2);
 add("same.actual.predecessors",source.includes("simpa only [nextWidth,if_pos hng] using hnext")&&source.includes("actual196_two_thirteen_third_le_eleven (k-1) W p hcanP hW hp0 hp1"));
 add("both.task32.arms",source.includes("rcases ha01 with rfl | rfl")&&source.includes("actual196_ten_five_eighteen_impossible (k-1) (W-1)")&&source.includes("actual196_ten_fourteen_eighteen_nine_impossible (k-1) (W-1)"));
 const ng=(x,l,h,y,a,b)=>a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
 let no18=true,cap11=true,second=true,third=true;
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
  if(ng(x,0,1,18,a,b))no18=false;
  for(let y=0;y<=18;y++)if(x<=15&&ng(x,0,1,y,a,b)&&y>11)cap11=false;
  if(a===Math.floor((x+b)/10)&&7===(x+1)%10+(14+a)%10&&x!==2+9*a)second=false;
  for(let c=0;c<=1;c++)if(b===Math.floor((x+c)/10)&&9===(x+a)%10+(2+9*a+b)%10&&x!==7+9*b)third=false;
 }
 add("computational.evidence.ng18.empty",no18);add("computational.evidence.ng11.bound",cap11);add("computational.evidence.growing.second",second);add("computational.evidence.growing.third",third);
 return {schema:"p196-source-author-checks-v1",status:"AUTHOR_SOURCE_CHECKS_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,native_processes:0,original196_status:"UNDECIDED",qualification:"Static API, literal donor and bounded scalar evidence only. These checks do not compile Lean or replace proof checking."};
}
const CORE="e655c30867c3139a776cac8c593e91aa14cd0bb2",PREFIX="research/checkpoints/actual196-one-six-fourteen-eight-return-obstruction";
const get=(ref,path)=>execFileSync('git',['show',ref+':'+path],{encoding:'utf8',maxBuffer:4*1024*1024});
const source=get(CORE,PREFIX+'/sources/OneSixFourteenEightReturnObstruction.lean.txt'),audit=get(CORE,PREFIX+'/sources/ImportedAudit.lean.txt');
const api=JSON.parse(get(CORE,PREFIX+'/API_BINDINGS.json')),deps=JSON.parse(get(CORE,PREFIX+'/DEPENDENCY_BINDINGS.json'));
const donor=get(deps.literal_utility_donor.ref,deps.literal_utility_donor.path);
const result=checkSource(source,audit,api,deps,donor,H);
process.stdout.write(JSON.stringify(result,null,2)+'\n');
