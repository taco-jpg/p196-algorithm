function sha256(s){const a=[];for(const ch of s){const c=ch.codePointAt(0);if(c<128)a.push(c);else if(c<2048)a.push(192|(c>>>6),128|(c&63));else if(c<65536)a.push(224|(c>>>12),128|((c>>>6)&63),128|(c&63));else a.push(240|(c>>>18),128|((c>>>12)&63),128|((c>>>6)&63),128|(c&63));}const n=a.length,hi=Math.floor(n/536870912),lo=(n*8)>>>0;a.push(128);while(a.length%64!==56)a.push(0);for(let i=3;i>=0;i--)a.push((hi>>>(8*i))&255);for(let i=3;i>=0;i--)a.push((lo>>>(8*i))&255);const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],r=(x,n)=>(x>>>n)|(x<<(32-n));for(let p=0;p<a.length;p+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[p+4*j]<<24)|(a[p+4*j+1]<<16)|(a[p+4*j+2]<<8)|a[p+4*j+3];for(let j=16;j<64;j++){const u=w[j-15],v=w[j-2];w[j]=((r(u,7)^r(u,18)^(u>>>3))+w[j-16]+(r(v,17)^r(v,19)^(v>>>10))+w[j-7])>>>0;}let [b,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(r(f,6)^r(f,11)^r(f,25))+((f&g)^(~f&h))+k[j]+w[j])>>>0,t2=((r(b,2)^r(b,13)^r(b,22))+((b&c)^(b&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=b;b=(t1+t2)>>>0;}const v=[b,c,d,e,f,g,h,i];for(let j=0;j<8;j++)H[j]=(H[j]+v[j])>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}

function review(input) {
  const {source,audit,plan,prior_plan,ten,escape,last,uniqueness,growing,mode}=input;
  const checks=[],add=(name,ok,evidence=null)=>checks.push({name,ok:!!ok,evidence});
  const flat=s=>s.replace(/\s+/g,""),len=s=>Array.from(s).reduce((a,c)=>a+(c.codePointAt(0)<128?1:c.codePointAt(0)<2048?2:c.codePointAt(0)<65536?3:4),0);
  add("exact selected source identity",len(source)===plan.target.source.bytes&&sha256(source)===plan.target.source.sha256);
  add("exact selected full5 audit identity",len(audit)===plan.target.audit.bytes&&sha256(audit)===plan.target.audit.sha256);
  add("all138 inherited provider rows literal",Object.keys(plan.providers).length===138&&JSON.stringify(plan.providers)===JSON.stringify(prior_plan.providers));
  add("zero pending and five exact endpoints",plan.pending_provider_count===0&&plan.target.full_theorem_count===5&&plan.target.definition_count===0);
  add("five public declarations only",[...source.matchAll(/^theorem /gm)].length===5);
  add("no prohibited proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(source));
  const heads=["[1,6,11]","[2,13,2]","[3,12,10+2*k]","[7,5,2+4*k]","[14,10,4+9*k]"];
  const conclusions=["5≤columnSum d n 3","9≤columnSum d n 3","columnSum d n 3≤11+2*k","columnSum d n 3≤4+4*k","k=0 ∧ columnSum d n 3≤9"];
  for(let i=0;i<5;i++){
    const t=plan.target.theorem_endpoints[i],local=t.name.split(".").at(-1);
    const expected=(i<2?"(t n : Nat) (d : Nat → Nat)":"(t n k : Nat) (d : Nat → Nat) (bit : k<2)")+
      " (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3="+heads[i]+") : "+conclusions[i];
    add("full public type "+i,flat(t.raw_type)===flat(expected)&&flat(source).includes(flat("theorem "+local+t.raw_type+" := by")));
    add("full imported audit "+i,flat(audit).includes(flat("example"+t.raw_type+" :="))&&audit.includes("_root_."+t.name+" "+t.callers.join(" "))&&audit.includes("#print axioms _root_."+t.name));
  }
  const positions=Object.fromEntries(plan.topological_order.map((x,i)=>[x,i]));
  add("139 node acyclic complete dependency graph",Object.keys(plan.graph).length===139&&plan.topological_order.length===139&&Object.entries(plan.graph).every(([k,ds])=>ds.every(d=>!d.startsWith("P196.")||(d in positions&&positions[d]<positions[k]))));
  const suppliers=[
    ["P196.Direct196Overflow.BTenEighteenZeroNineReturn",ten],
    ["P196.Actual196BandP1EscapeRestriction",escape],
    ["P196.Actual196TwoFourteenOuterLastRows",last],
    ["P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness",uniqueness],
    ["P196.Actual196BSecondNongrowingRootOneGrowingRestriction",growing],
    ["P196.Actual196TwoFourteenPZeroAOneObstruction",mode]
  ];
  for(const [name,body] of suppliers){const pin=plan.providers[name].source;add("exact consulted supplier "+name,len(body)===pin.bytes&&sha256(body)===pin.sha256);}
  add("head-one lower bound calls existing balance twice",source.includes("growing_source_balance 1 5 1 A a b")&&source.includes("growing_source_balance 5 6 a B b c")&&source.includes("(growing_output_bounds 6 b v C c hb hc hyC hvC).1"));
  add("plus-nine equality uses exact accepted namespace",source.includes("accepted565BoundsLast[growing_plus_nine_balance]")&&last.includes("namespace Actual196TwoFourteenOuterAncestry")&&last.includes("(z = 0 → p = 0 ∧ r = 0)"));
  add("two-thirteen source uses exact accepted nongrowing helper",source.includes("accepted565BoundsEscape[two_thirteen_forward_nongrowing] 2")&&escape.includes("private theorem two_thirteen_forward_nongrowing"));
  add("nongrowing inversion calls old uniqueness directly",source.includes("nongrowing_inverse_unique (2+4*k) A2 1 1 z2")&&source.includes("nongrowing_inverse_unique (4+9*k) A2 0 0 z2")&&uniqueness.includes("(hne : v ≠ 9)"));
  add("small-second mode exact strict inequality",source.includes("small_second_three_mode\n      7 5 (2+4*k)")&&mode.includes("(hv : v+1 < u)"));
  add("two-thirteen small widths exclude odd center and mirror",source.includes("have center := ad.2.2.2.2 1")&&source.includes("show n-1-1=2")&&source.includes("by simpa only [Nat.reduceMod] using center"));
  add("three-twelve width4 retained instead of excluded",source.includes("by_cases four : n=4")&&source.includes("adN.2.2.2.1 3")&&source.includes("show n-1-3=0"));
  add("three-twelve nongrowing contradiction uses earlier actual canonical",source.includes("actual_one_large_impossible\n      (t-1) R r priorClock")&&source.includes("actual_width_four_positive (t-1) R r"));
  add("same earlier canonical witnesses propagated across all3 links",source.includes("actual_one_six_eleven_fourth_ge_five (t-1) R r canR source3")&&source.includes("actual_three_twelve_ten_twelve_fourth_le (t-1) R k r bit canR source3")&&source.includes("actual_seven_five_two_six_fourth_le (t-1) R k r bit canR source3"));
  add("both neutral9 fourth cases explicitly retained",source.includes("have value : columnSum d n 3=9")&&source.includes("have value : columnSum d n 3=0")&&[...source.matchAll(/by_cases D9 : D=9/g)].length===2);
  const C=(x,c)=>Math.floor((x+c)/10),L=(x,c)=>(x+c)%10;
  function grow(head){
    const out=[];
    for(let A=0;A<19;A++)for(let a=0;a<2;a++)for(let B=0;B<19;B++)for(let b=0;b<2;b++){
      if(C(head[0]+9,a)!==1||L(A,1)+L(head[0]+9,a)!==head[1]||C(A,b)!==a||L(B,C(A,1))+L(A,b)!==head[2])continue;
      for(let D=0;D<19;D++)for(let z=0;z<2;z++){
        if(C(B,z)!==b)continue;
        out.push({A,a,B,b,D,z,v:L(D,C(B,C(A,1)))+L(B,z)});
      }
    }
    return out;
  }
  function ng(prefix){
    let states=[{s:[],lo:0,hi:0,cuts:[]}];
    for(const v of prefix){
      const next=[];
      for(const st of states)for(let x=0;x<19;x++)for(let z=0;z<2;z++){
        if(C(x,z)===st.hi&&L(x,st.lo)+L(x,z)===v)
          next.push({s:[...st.s,x],lo:C(x,st.lo),hi:z,cuts:[...st.cuts,[st.lo,st.hi,x,z]]});
      }
      states=next;
    }
    return states;
  }
  const g1611=grow([1,6,11]),g31210=grow([3,12,10]),g31212=grow([3,12,12]);
  add("independent whole growing1611 cell bound",g1611.length>0&&g1611.every(x=>x.v>=5),{count:g1611.length,min:Math.min(...g1611.map(x=>x.v))});
  add("independent whole growing31210 cell bound",g31210.length>0&&g31210.every(x=>x.v<=11),{count:g31210.length,max:Math.max(...g31210.map(x=>x.v))});
  add("independent whole growing31212 cell bound",g31212.length>0&&g31212.every(x=>x.v<=13),{count:g31212.length,max:Math.max(...g31212.map(x=>x.v))});
  const prefixes=[[2,13,2],[7,5,2],[7,5,6],[14,10,4],[14,10,13]];
  const expected=[{s:[1,6,11],lo:1,hi:0},{s:[3,12,10],lo:1,hi:1},{s:[3,12,12],lo:1,hi:1},{s:[7,5,2],lo:0,hi:0},{s:[7,5,6],lo:0,hi:1}];
  const inverse=prefixes.map(ng);
  for(let i=0;i<5;i++)add("independent exact nongrowing prefix "+prefixes[i],inverse[i].length===1&&JSON.stringify(inverse[i][0].s)===JSON.stringify(expected[i].s)&&inverse[i][0].lo===expected[i].lo&&inverse[i][0].hi===expected[i].hi,inverse[i]);
  const ng2132=[],ng75=[[],[]],ng1410=[[],[]];
  for(let D=0;D<19;D++)for(let z=0;z<2;z++){
    if(D>=5&&C(D,z)===0)ng2132.push({D,z,v:L(D,1)+L(D,z)});
    for(let k=0;k<2;k++){
      if(D<=11+2*k&&C(D,z)===1)ng75[k].push({D,z,v:L(D,1)+L(D,z)});
      if(D<=4+4*k&&C(D,z)===k)ng1410[k].push({D,z,v:L(D,0)+L(D,z)});
    }
  }
  add("2132 exact inherited-bound emission cells",ng2132.length>0&&ng2132.every(x=>x.v>=9)&&ng2132.some(x=>x.D===9&&x.z===0&&x.v===9),ng2132);
  for(let k=0;k<2;k++)add("75 family exact inherited-bound cells "+k,ng75[k].length>0&&ng75[k].every(x=>x.v<=4+4*k)&&ng75[k].some(x=>x.D===9&&x.z===1&&x.v===0),ng75[k]);
  add("14104 exact inherited-bound cells",ng1410[0].length>0&&ng1410[0].every(x=>x.v<=9),ng1410[0]);
  add("141013 inherited-bound reverse contradiction",ng1410[1].length===0,ng1410[1]);
  return {schema:"p196.supporting565bounds.root-peer.v1",status:checks.every(x=>x.ok)?"SOURCE_API_PASS_NATIVE_PENDING":"REVIEW_FAILED",checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,assessments:input.assessments,scalar_evidence:{g1611,g31210,g31212,inverse,ng2132,ng75,ng1410},native_actions:0,source_edits:0,accepted_dependency_rebuilds:0,accepted_replays:0,scope:"Independent exact source/API and finite-cell review, not Lean execution or repository-wide acceptance."};
}
