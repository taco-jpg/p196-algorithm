function sha256(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}const n=a.length,hi=Math.floor(n/536870912),lo=(n*8)>>>0;a.push(128);while(a.length%64!==56)a.push(0);for(let i=3;i>=0;i--)a.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)a.push((lo>>>(8*i))&255);const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));for(let p=0;p<a.length;p+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[p+4*j]<<24)|(a[p+4*j+1]<<16)|(a[p+4*j+2]<<8)|a[p+4*j+3];for(let j=16;j<64;j++){const u=w[j-15],v=w[j-2];w[j]=((r(u,7)^r(u,18)^(u>>>3))+w[j-16]+(r(v,17)^r(v,19)^(v>>>10))+w[j-7])>>>0;}let [b,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&h))+k[j]+w[j])>>>0,t2=((r(b,2)^r(b,13)^r(b,22))+((b&c)^(b&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=b;b=(t1+t2)>>>0;}const v=[b,c,d,e,f,g,h,i];for(let j=0;j<8;j++)H[j]=(H[j]+v[j])>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}

function review(I){
const{source:S,audit:A,plan:P,prior_plan:B,suppliers,parents}=I,C=[];
const add=(name,ok,evidence=null)=>C.push({name,ok:!!ok,evidence}),f=s=>s.replace(/\s+/g,"");
const n=s=>Array.from(s).reduce((a,c)=>a+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:c.codePointAt(0)<65536?3:4),0);

for(const[role,body]of [["source",S],["audit",A]])add("exact complete "+role,n(body)===P.target[role].bytes&&sha256(body)===P.target[role].sha256);
add("138 literal accepted rows",Object.keys(P.providers).length===138&&JSON.stringify(P.providers)===JSON.stringify(B.providers));
add("3 explicit pending parents without acceptance",Object.keys(P.pending_providers).length===3&&Object.values(P.pending_providers).every(x=>x.accepted_object===null&&x.status==="SOURCE_ONLY_UNCOMPILED_PENDING_PARENT"));
for(const[name,body]of Object.entries(parents)){const p=P.pending_providers[name].source;add("exact pending source "+name,n(body)===p.bytes&&sha256(body)===p.sha256);}
for(const[name,body]of Object.entries(suppliers)){const p=P.providers[name].source;add("exact consulted accepted source "+name,n(body)===p.bytes&&sha256(body)===p.sha256);}
const t=P.target.theorem_endpoints[0],d=P.target.definition_endpoints[0];
add("one public theorem and one predicate",P.target.full_theorem_count===1&&P.target.definition_count===1&&[...S.matchAll(/^theorem /gm)].length===1&&[...S.matchAll(/^def /gm)].length===1);
add("no prohibited escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
const expected="(t n k : Nat) (d : Nat → Nat) (bit : k<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[5,6,5,9+5*k]) : FiveSixFiveEarlierAt t n k d";
add("exact public can/head4/kbit entry",f(t.raw_type)===f(expected)&&S.includes(t.header+" := by"));
add("full imported theorem type and call",f(A).includes(f("example"+t.audit_type+" :="))&&A.includes("_root_."+t.name+" "+t.callers.join(" ")));
add("literal source definition",S.includes(d.full_declaration));
add("complete expanded imported predicate",f(A).includes(f("("+d.body+") := rfl")));
add("both printed axiom endpoints",A.includes("#print axioms _root_."+t.name)&&A.includes("#print axioms _root_."+d.name));
const pos=Object.fromEntries(P.topological_order.map((x,i)=>[x,i]));
add("complete142-node acyclic graph",Object.keys(P.graph).length===142&&P.topological_order.length===142&&Object.entries(P.graph).every(([k,ds])=>ds.every(x=>!x.startsWith("P196.")||(x in pos&&pos[x]<pos[k]))));
const F=suppliers["P196.Foundations.LychrelDigitSums"],T=suppliers["P196.Direct196Overflow.BTenEighteenZeroNineReturn"],S2=suppliers["P196.Actual196FourteenSourceNineReturnSlice02"],S3=suppliers["P196.Actual196FourteenSourceNineReturnSlice03"];
add("width3 uses accepted quantitative bound",S.includes("DecimalWidthGrowth.numeric196_width_bounds t")&&F.includes("K+11 ≤ 4*W")&&S.includes("have age : t=0 ∨ t=1 := by omega"));
add("width3 actual numeral value and accepted first step",S.includes("have evaluated := can.2.2.2")&&S.includes("change 0+d 0*1+d 1*10+d 2*100=orbit 196 t")&&S.includes("rw [Lychrel196.first_steps.1]")&&F.includes("orbit 196 1 = 887"));
add("no outside-digit vanishing assumption",!S.includes("d 3=0")&&!S.includes("d 3 = 0"));

add("same supplied predecessor used for nongrowing bound",S.includes("actual_two_thirteen_two_fourth_ge_nine\n      s R r canR source3"));
add("same supplied predecessor in both14,1 eliminations",S.includes("actual_fourteen_one_four_impossible\n        s R r canR bad")&&S.includes("actual_fourteen_one_thirteen_fourth_eq_zero\n          s R r canR narrow"));
add("same supplied predecessor in14,10 selection",S.includes("actual_fourteen_ten_family_selection\n      s R b r bbit canR tenHead"));
add("old physical balances reused",S.includes("growing_actual_interior_balance q R 1 5 1 1")&&S.includes("growing_actual_interior_balance q R 2 1 4 a")&&S3.includes("theorem growing_actual_interior_balance"));
add("four existing physical-cut constructor calls",[...S.matchAll(/accepted565SelectedTen\[growing_next_cut\]/g)].length===4&&T.includes("private theorem growing_next_cut"));
add("whole map, tail and final reverse retained",d.body.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)")&&d.body.includes("OverflowTail [6,5,9+5*k] (segment (columnSum r R) 1 3) 14 1 1")&&d.body.includes("SevenColumn.carry (5+4*k) f=k"));
add("conditional width8 corner and free k0 bit",d.body.includes("(R=8 → f=0)")&&d.body.includes("f<2 ∧ k≤f")&&!/(?:^|∧)\s*f\s*=\s*k(?:\s*∧|\s*$)/.test(d.body));
add("derived earlier clock",S.includes("actual_width_five_three (t-1) R r")&&S2.includes("(hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t"));
const carry=(x,c)=>Math.floor((x+c)/10),low=(x,c)=>(x+c)%10;
let inverse=[{s:[],lo:0,hi:0}];for(const v of [5,6,5]){const next=[];for(const st of inverse)for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(carry(x,z)===st.hi&&low(x,st.lo)+low(x,z)===v)next.push({s:[...st.s,x],lo:carry(x,st.lo),hi:z});inverse=next;}
add("independent nongrowing head inverse",JSON.stringify(inverse)===JSON.stringify([{s:[2,13,2],lo:0,hi:0}]),inverse);
const lastNG=[];for(let D=9;D<19;D++)for(let z=0;z<2;z++)if(carry(D,z)===0)lastNG.push({D,z,v:low(D,0)+low(D,z)});
add("lower bound and reverse force18",JSON.stringify(lastNG)===JSON.stringify([{D:9,z:0,v:18}]),lastNG);
const short=[];for(let x=0;x<10;x++)for(let y=0;y<10;y++)for(let z=0;z<10;z++)if(x+z===5&&2*y===6)short.push({digits:[x,y,z],value:x+10*y+100*z});
add("width3 digit values exclude196 and887",short.length>0&&short.every(x=>x.value!==196&&x.value!==887),short);

const profiles=[],rejected=[];
for(let k=0;k<2;k++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let g=0;g<2;g++)for(let Q=0;Q<19;Q++){
 const X=1+9*a,Y=4+9*b;
 if(carry(14,a)!==1||low(X,1)+low(14,a)!==6||carry(X,b)!==a||low(Y,carry(X,1))+low(X,b)!==5||carry(Y,c)!==b||carry(Q,g)!==c)continue;
 const v=low(Q,carry(Y,carry(X,1)))+low(Y,c);
 if(a===0&&b===1&&Q===0)rejected.push({k,a,b,c,f:g,Q,v});
 if(v!==9+5*k||a===0&&b===0||a===0&&b===1&&Q!==0||a===1&&(b!==0||Q>9))continue;
 profiles.push({k,a,b,c,f:g,Q,v,low:[1,carry(X,1),carry(Y,carry(X,1)),carry(Q,carry(Y,carry(X,1)))],far:[a,b,c,g],delays:[low(14,a),low(X,b),low(Y,c),low(Q,g)]});
}
add("exact three retained selected cells",profiles.length===3&&profiles.every(x=>x.a===1&&x.b===0&&x.c===x.k&&x.Q===5+4*x.k&&x.k<=x.f)&&profiles.filter(x=>x.k===0).length===2,profiles);
add("all4 carry and delay components",profiles.every(x=>JSON.stringify(x.low)==="[1,1,0,0]"&&JSON.stringify(x.far)===JSON.stringify([1,0,x.k,x.f])&&JSON.stringify(x.delays)===JSON.stringify([5,0,4+x.k,(5+4*x.k+x.f)%10])));
add("zero-fourth14113 emits only4or5",rejected.length>0&&rejected.every(x=>[4,5].includes(x.v)&&![9,14].includes(x.v)),rejected);
const physical=[];
for(const[k,g,q]of [[0,0,[14,10,4,5,5,4,10,14]],[0,1,[14,10,4,5,10,5,4,10,14]],[1,1,[14,10,4,9,10,9,4,10,14]]]){
 const R=q.length,c=[0];for(const x of q)c.push(carry(x,c.at(-1)));const out=q.map((x,i)=>low(x,c[i]));out.push(c.at(-1));const next=out.map((x,i)=>x+out[out.length-1-i]);
 physical.push({k,f:g,R,q,carry:c,next,admissible:q.every((x,i)=>x<=18&&x===q[R-1-i]&&(2*i!==R-1||x%2===0))});
}
add("retained corner and both free-bit local witnesses",physical.every(x=>x.admissible&&x.carry.at(-1)===1&&x.carry[x.R-4]===x.f&&x.carry[x.R-3]===x.k&&JSON.stringify(x.next.slice(0,4))===JSON.stringify([5,6,5,9+5*x.k])),physical);
return{schema:"p196.selected565.root-peer.v1",status:C.every(x=>x.ok)?"SOURCE_API_PASS_NATIVE_PENDING":"REVIEW_FAILED",checks:C,passed:C.filter(x=>x.ok).length,failed:C.filter(x=>!x.ok).length,assessments:I.assessments,scalar_evidence:{inverse,lastNG,short,profiles,rejected,physical},native_actions:0,source_edits:0,accepted_replays:0,accepted_rebuilds:0,scope:"Whole source/public theorem/predicate and exact API/cell review. Admissible witnesses do not claim actual196 occurrence. Native and three parent gates remain pending."};
}
