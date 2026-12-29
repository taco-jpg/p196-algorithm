function sha256(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}const n=a.length,hi=Math.floor(n/536870912),lo=(n*8)>>>0;a.push(128);while(a.length%64!==56)a.push(0);for(let i=3;i>=0;i--)a.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)a.push((lo>>>(8*i))&255);const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));for(let p=0;p<a.length;p+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[p+4*j]<<24)|(a[p+4*j+1]<<16)|(a[p+4*j+2]<<8)|a[p+4*j+3];for(let j=16;j<64;j++){const u=w[j-15],v=w[j-2];w[j]=((r(u,7)^r(u,18)^(u>>>3))+w[j-16]+(r(v,17)^r(v,19)^(v>>>10))+w[j-7])>>>0;}let [b,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&h))+k[j]+w[j])>>>0,t2=((r(b,2)^r(b,13)^r(b,22))+((b&c)^(b&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=b;b=(t1+t2)>>>0;}const v=[b,c,d,e,f,g,h,i];for(let j=0;j<8;j++)H[j]=(H[j]+v[j])>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}

function authorChecks(I){
const C=[],add=(name,ok,evidence=null)=>C.push({name,ok:!!ok,evidence}),flat=s=>s.replace(/\s+/g,""),len=s=>Array.from(s).reduce((a,c)=>a+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:c.codePointAt(0)<65536?3:4),0);
const S=I.source,A=I.audit,P=I.plan,t=P.target.theorem_endpoints[0],d=P.target.definition_endpoints[0];
add("exact source and audit pins",len(S)===P.target.source.bytes&&sha256(S)===P.target.source.sha256&&len(A)===P.target.audit.bytes&&sha256(A)===P.target.audit.sha256);
add("literal inherited138 providers",JSON.stringify(P.providers)===JSON.stringify(I.baseline.providers)&&Object.keys(P.providers).length===138);
add("zero pending mathematical parents",P.pending_provider_count===0&&!S.includes("import P196.Direct196Overflow.BSixEightSeven"));
add("can and head4 only",flat(t.raw_type)===flat("(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[15,11,5,9]) : FifteenElevenFiveNineHistory t n d"));
add("one theorem and one expanded predicate",P.target.full_theorem_count===1&&P.target.definition_count===1&&[...S.matchAll(/^theorem /gm)].length===1&&[...S.matchAll(/^def /gm)].length===1);
add("literal full theorem imported audit",flat(A).includes(flat("example"+t.audit_type+" :="))&&A.includes("_root_."+t.name+" "+t.callers.join(" ")));
add("literal expanded predicate audit",S.includes(d.full_declaration)&&flat(A).includes(flat("("+d.body+") := rfl")));
add("no prohibited proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
add("all4 physical cell utilities reused",[...S.matchAll(/accepted71512Ten\[ng_cell\]/g)].length===4);
add("first3 inverse utilities reused",[...S.matchAll(/accepted71512Ten\[ng_old_inverse\]/g)].length===3);
add("accepted neutral disjunction reused",S.includes("accepted71512Five[nine_lower_zero_choices]")&&I.five.includes("z = 0 ∧ (a = 4 ∨ a = 9)"));
add("all4 accepted nongrowing state constructors reused",[...S.matchAll(/accepted71512Ten\[nongrowing_next_cut\]/g)].length===4);
add("full original NoOverflow retained",d.body.includes("NoOverflow [15,11,5,9] (wordPrefix (columnSum r R) 4) 0 0"));
add("same canonical predecessor full map retained",d.body.includes("Canonical (orbit 196 (t-1)) r R")&&d.body.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"));
add("both4and9 and final carry kept",d.body.includes("[7,15,12,4+5*b]")&&d.body.includes("b<2")&&d.body.includes("carry (columnSum r R) 4=b"));
add("actual-mode rule reused without extra source premise",S.includes("forward_head_gt_ten_nongrowing q R ad")&&S.includes("actual_nongrowing_four_relation t n 15 11 5 9"));
add("current width5/6/7 excluded by own symmetry/central parity",S.includes("n=5 ∨ n=6 ∨ n=7")&&S.includes("show n-1-3=1")&&S.includes("show n-1-3=2")&&S.includes("ad.2.2.2.2 3"));
add("width8 meeting and width9 center explicit",d.body.includes("(R=8 → b=0)")&&d.body.includes("(b=1 → 9≤R)")&&d.body.includes("(R=9 → columnSum r R 4≤8 ∧ columnSum r R 4%2=0)"));
add("original clock API reused on same older canonical",S.includes("actual_width_five_three (t-1) R r"));
const pos=Object.fromEntries(P.topological_order.map((x,i)=>[x,i]));
add("139-node acyclic closed project graph",Object.keys(P.graph).length===139&&P.topological_order.length===139&&Object.entries(P.graph).every(([k,ds])=>ds.every(x=>!x.startsWith("P196.")||(x in pos&&pos[x]<pos[k]))));
const carry=(x,c)=>Math.floor((x+c)/10),low=(x,c)=>(x+c)%10;
let states=[{source:[],lo:0,hi:0,cuts:[]}];for(const v of [15,11,5,9]){const next=[];for(const st of states)for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(carry(x,z)===st.hi&&low(x,st.lo)+low(x,z)===v){const lo=carry(x,st.lo);next.push({source:[...st.source,x],lo,hi:z,cuts:[...st.cuts,[lo,z]]});}states=next;}
add("original four scalar cells have exactly two retained sources",states.length===2&&states.every(x=>JSON.stringify(x.source.slice(0,3))==="[7,15,12]"&&[4,9].includes(x.source[3])));
add("both final cells and all physical carry vectors",states.every(x=>x.source[3]===4+5*x.lo&&x.hi===0&&JSON.stringify(x.cuts)===JSON.stringify([[0,1],[1,1],[1,0],[x.lo,0]])),states);
const short=[5,6,7].map(N=>{const q=Array(N).fill(null);let ok=true;for(let i=0;i<4;i++){const v=[15,11,5,9][i];for(const j of [i,N-1-i]){if(q[j]!==null&&q[j]!==v)ok=false;q[j]=v;}if(2*i===N-1&&v%2!==0)ok=false;}return{N,q,possible:ok};});
add("all three narrow current geometries contradict",short.every(x=>!x.possible),short);
function forward(q){const c=[0];for(const x of q)c.push(carry(x,c.at(-1)));const digits=q.map((x,i)=>low(x,c[i]));if(c.at(-1))digits.push(c.at(-1));return{carry:c,next:digits.map((x,i)=>x+digits[digits.length-1-i])};}
const local=[];
for(let b=0;b<2;b++){
 const D=4+5*b;let q=[7,15,12,D,D,12,15,7],r=forward(q);if(r.carry.at(-1)===0&&JSON.stringify(r.next.slice(0,4))==="[15,11,5,9]")local.push({R:8,b,q,...r});
 for(let m=0;m<=18;m+=2){q=[7,15,12,D,m,D,12,15,7];r=forward(q);if(r.carry.at(-1)===0&&JSON.stringify(r.next.slice(0,4))==="[15,11,5,9]")local.push({R:9,b,m,q,...r});}
}
add("width8 has only the b0 meeting corner",local.filter(x=>x.R===8).length===1&&local.filter(x=>x.R===8).every(x=>x.b===0),local.filter(x=>x.R===8));
add("width9 central restriction and both final bits",local.filter(x=>x.R===9).length===10&&local.filter(x=>x.R===9).every(x=>x.m<=8&&x.m%2===0)&&local.some(x=>x.R===9&&x.b===1),local.filter(x=>x.R===9).map(({R,b,m})=>({R,b,m})));
return{schema:"p196.prehistory71512.author-review.v1",status:C.every(x=>x.ok)?"AUTHOR_SOURCE_CHECKS_PASS_NATIVE_PENDING":"AUTHOR_CHECK_FAILED",checks:C,passed:C.filter(x=>x.ok).length,failed:C.filter(x=>!x.ok).length,scalar_evidence:{states,short,local},independent_review:false,native_actions:0,accepted_rebuilds:0,accepted_replays:0,qualification:"Author's exact-source/API/static/cell checks only. No Lean execution is claimed, and local admissible column examples are not actual196 occurrence claims."};
}
