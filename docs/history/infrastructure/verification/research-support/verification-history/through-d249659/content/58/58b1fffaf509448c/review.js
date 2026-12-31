function sha256(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}const n=a.length,hi=Math.floor(n/536870912),lo=(n*8)>>>0;a.push(128);while(a.length%64!==56)a.push(0);for(let i=3;i>=0;i--)a.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)a.push((lo>>>(8*i))&255);const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));for(let p=0;p<a.length;p+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[p+4*j]<<24)|(a[p+4*j+1]<<16)|(a[p+4*j+2]<<8)|a[p+4*j+3];for(let j=16;j<64;j++){const u=w[j-15],v=w[j-2];w[j]=((r(u,7)^r(u,18)^(u>>>3))+w[j-16]+(r(v,17)^r(v,19)^(v>>>10))+w[j-7])>>>0;}let [b,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&h))+k[j]+w[j])>>>0,t2=((r(b,2)^r(b,13)^r(b,22))+((b&c)^(b&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=b;b=(t1+t2)>>>0;}const v=[b,c,d,e,f,g,h,i];for(let j=0;j<8;j++)H[j]=(H[j]+v[j])>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}

function review(input){
const{source,audit,plan,prior_plan,ten,parent,slice05}=input,checks=[],add=(name,ok,evidence)=>checks.push({name,ok:!!ok,evidence}),flat=s=>s.replace(/\s+/g,""),len=s=>Array.from(s).reduce((a,c)=>a+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:c.codePointAt(0)<65536?3:4),0);
add("source exact bytes and integrity",len(source)===plan.target.source.bytes&&sha256(source)===plan.target.source.sha256);
add("audit exact bytes and integrity",len(audit)===plan.target.audit.bytes&&sha256(audit)===plan.target.audit.sha256);
add("all137 accepted provider rows literal",JSON.stringify(plan.providers)===JSON.stringify(prior_plan.providers));
add("zero pending or null objects",Object.values(plan.providers).length===137&&Object.values(plan.providers).every(r=>r.object));
add("three full public theorem types",plan.target.full_theorem_count===3&&[...source.matchAll(/^theorem /gm)].length===3);
const heads=["[3,10,7]","[7,0,16]","[14,1,13]"],ends=["≤10","≤9","=0"];
for(let i=0;i<3;i++){const t=plan.target.theorem_endpoints[i],expected="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3="+heads[i]+") : columnSum d n 3"+ends[i];
add("exact public guard and conclusion "+i,flat(t.raw_type)===flat(expected)&&source.includes(t.header));
add("full audit type and call "+i,flat(audit).includes(flat(t.raw_type)+" :=".replace(/\s/g,""))&&audit.includes(t.name+" t n d can head"));
}
add("three imported axiom endpoints",[...audit.matchAll(/^#print axioms /gm)].length===3&&plan.target.theorem_endpoints.every(t=>audit.includes("#print axioms _root_."+t.name)));
add("no prohibited proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
add("existing equal balance called directly",source.includes("growing_equal_balance 7 a B b c")&&slice05.includes("a = 9*z ∧ carry a p = z ∧ z ≤ p"));
add("existing unrestricted final bound called directly",source.includes("accepted14113Ten[growing_five_nine_fourth_bound] C b c hb hc bc")&&ten.includes("(X+b)%10+(9*b+f)%10≤10"));
add("NG3107 uses existing exact13-family source",source.includes("accepted14113Five[three_ten_nongrowing_source] 7")&&parent.includes("∃ w, s = [1,15,w]"));
add("zero-boundary and seven-zero obstruction reused",source.includes("accepted14113Five[nongrowing_zero_one_boundary]")&&source.includes("accepted14113Five[seven_zero_growing_impossible] 16"));
add("same canonical predecessor supplied to both bounds",source.includes("actual_three_ten_seven_fourth_le_ten (t-1) R r canR source3")&&source.includes("actual_seven_zero_sixteen_fourth_le_nine (t-1) R r canR source3"));
add("width and earlier clock derived",source.includes("actual_width_four_positive (t-1) R r")&&[...source.matchAll(/accepted14113Ten\[actual_room_five_of_three\]/g)].length===3);
add("nested carry normalized before last emission",source.includes("rw [Alow,Blow,Bform] at hvC"));
const positions=Object.fromEntries(plan.topological_order.map((k,i)=>[k,i]));
add("complete acyclic graph",Object.keys(plan.graph).length===138&&Object.entries(plan.graph).every(([k,ds])=>ds.every(d=>!d.startsWith("P196.")||d in positions&&positions[d]<positions[k])));
const C=(x,c)=>Math.floor((x+c)/10),L=(x,c)=>(x+c)%10;
const expectedCells=[[7,0,0,3,1,0],[0,0,1,10,0,1],[16,1,0,7,1,0],[14,0,0,7,0,0],[1,0,0,0,1,0],[13,0,1,16,1,1]];
for(const [v,lo,hi,d,z,next]of expectedCells){const got=[];for(let x=0;x<19;x++)for(let y=0;y<2;y++)if(C(x,y)===hi&&v===L(x,lo)+L(x,y))got.push([x,y,C(x,lo)]);add("independent NG scalar "+[v,lo,hi].join("/"),JSON.stringify(got)===JSON.stringify([[d,z,next]]),got);}
const growth=[];
for(let A=0;A<19;A++)for(let a=0;a<2;a++)for(let B=0;B<19;B++)for(let b=0;b<2;b++)for(let D=0;D<19;D++)for(let c=0;c<2;c++)for(let f=0;f<2;f++)if(C(12,a)===1&&L(A,1)+L(12,a)===10&&C(A,b)===a&&L(B,C(A,1))+L(A,b)===7&&C(B,c)===b&&C(D,f)===c)growth.push({A,a,B,b,D,c,f,v:L(D,C(B,C(A,1)))+L(B,c)});
add("all95 growing3107 profiles bounded10",growth.length===95&&growth.every(r=>r.v<=10),{count:growth.length,max:Math.max(...growth.map(r=>r.v))});
const transition1=[],transition2=[];
for(let D=0;D<=10;D++)for(let z=0;z<2;z++)if(C(D,z)===1)transition1.push([D,z,L(D,0)+L(D,z)]);
for(let D=0;D<=9;D++)for(let z=0;z<2;z++)if(C(D,z)===1)transition2.push([D,z,L(D,1)+L(D,z)]);
add("bounded7016 cell retains exactly0,1,9",JSON.stringify(transition1)==="[[9,1,9],[10,0,0],[10,1,1]]",transition1);
add("14113 retains neutral9 and forces0",JSON.stringify(transition2)==="[[9,1,0]]",transition2);
return {schema:"p196.frontier14113.root-distinct-peer.v1",status:"SOURCE_API_PASS_NATIVE_PENDING",reviewer:"/root",source_author:"/root/issue_frontier",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,growth_profiles:growth,assessments:input.assessments,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,source_edits:0};
}
