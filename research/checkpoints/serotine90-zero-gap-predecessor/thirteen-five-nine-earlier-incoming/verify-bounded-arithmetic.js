function verifyEarlierIncoming(input) {
  const checks=[];
  function check(name, pass, details) {
    checks.push({name,pass,details});
    if(!pass) throw new Error(name);
  }
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const start=()=>[{coeff:[],cuts:[0],reflected:[0],low:0,high:0}];
  function ngStep(front,y) {
    const out=[];
    for(const s of front) for(let x=0;x<=18;x++) for(let z=0;z<=1;z++) {
      const u=Math.floor((x+s.low)/10);
      if(s.high!==Math.floor((x+z)/10) || y!==(x+s.low)%10+(x+z)%10) continue;
      out.push({coeff:[...s.coeff,x],cuts:[...s.cuts,u],
        reflected:[...s.reflected,z],low:u,high:z});
    }
    return out;
  }
  function gOuter(y) {
    const out=[];
    for(let x=1;x<=18;x++) for(let z=0;z<=1;z++) {
      const u=Math.floor(x/10);
      if(Math.floor((x+z)/10)!==1 || x%10+1!==y) continue;
      out.push({coeff:[x],cuts:[0,u],reflected:[1,z],prev:x,low:u,high:z});
    }
    return out;
  }
  function gStep(front,y) {
    const out=[];
    for(const s of front) for(let x=0;x<=18;x++) for(let z=0;z<=1;z++) {
      const u=Math.floor((x+s.low)/10);
      if(s.high!==Math.floor((x+z)/10) ||
         y!==(x+s.low)%10+(s.prev+s.high)%10) continue;
      out.push({coeff:[...s.coeff,x],cuts:[...s.cuts,u],
        reflected:[...s.reflected,z],prev:x,low:u,high:z});
    }
    return out;
  }
  const ng6=ngStep(start(),6);
  check("NG outer6 gives source3 and cuts0/0",ng6.length===1&&
    ng6[0].coeff[0]===3&&ng6[0].low===0&&ng6[0].high===0,ng6);
  const g6=gOuter(6);
  check("G outer6 gives source15 and low1",g6.length===2&&
    g6.every(x=>x.coeff[0]===15&&x.low===1),g6);
  const g61=gStep(g6,1);
  check("G output6/1 has no local scalar realization",g61.length===0,g61);
  const ng61=ngStep(ng6,1);
  check("NG output6/1 forces source3/0 and next cuts0/1",ng61.length===1&&
    eq(ng61[0].coeff,[3,0])&&ng61[0].low===0&&ng61[0].high===1,ng61);
  const ng6116=ngStep(ng61,16);
  check("NG output6/1/16 forces source3/0/18 and next cuts1/0",ng6116.length===1&&
    eq(ng6116[0].coeff,[3,0,18])&&ng6116[0].low===1&&ng6116[0].high===0,ng6116);
  const ng9=ngStep(ng6116,9),ng14=ngStep(ng6116,14);
  check("Fourth9 exact source4/9 correlated low0/1 high0",eq(ng9.map(s=>[s.coeff[3],s.low,s.high]),[[4,0,0],[9,1,0]]),ng9);
  check("Fourth14 exact source6 low0 high1",eq(ng14.map(s=>[s.coeff[3],s.low,s.high]),[[6,0,1]]),ng14);
  const ancestry=[];
  for(const h of input.hGrowing3674States) {
    let rr=start();
    for(const y of h.coeff) rr=ngStep(rr,y);
    ancestry.push({h,r:rr});
  }
  const all=ancestry.flatMap(x=>x.r.map(r=>({h:x.h,r})));
  check("Retained ten h states induce nine local r alternatives across eight states",
    input.hGrowing3674States.length===10&&all.length===9&&ancestry.filter(x=>x.r.length).length===8,
    {h_states:input.hGrowing3674States.length,r_alternatives:all.length,nonempty_h_states:ancestry.filter(x=>x.r.length).length});
  check("Every retained r alternative has r0=6 and r1 in1/6",all.every(x=>
    x.r.coeff[0]===6&&[1,6].includes(x.r.coeff[1])));
  const one=all.filter(x=>x.r.coeff[1]===1),six=all.filter(x=>x.r.coeff[1]===6);
  check("r1=1 gives three correlated alternatives",one.length===3,one);
  check("r1=1 forces r2=16 and lowcuts0/0/0/1/1",one.every(x=>
    x.r.coeff[2]===16&&eq(x.r.cuts,[0,0,0,1,1])));
  check("r1=1 forces reflectedcuts0/0/1/1",one.every(x=>
    eq(x.r.reflected.slice(0,4),[0,0,1,1])));
  check("r1=1 fourth9/high1 or fourth14/high0",one.every(x=>
    (x.r.coeff[3]===9&&x.r.high===1)||(x.r.coeff[3]===14&&x.r.high===0)));
  check("Distinct r1=6 branch is retained",six.length===6,six);
  function value(a) {
    return a.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
  }
  function edge(a) {
    const cuts=[0],digits=[];
    for(const x of a){const t=x+cuts[cuts.length-1];digits.push(t%10);cuts.push(Math.floor(t/10));}
    const clock=cuts[a.length];if(clock)digits.push(clock);
    return {cuts,digits,clock,width:digits.length,next:digits.map((x,i)=>x+digits[digits.length-1-i])};
  }
  const admissible=a=>a.length>0&&a[0]>0&&a.every((x,i)=>
    Number.isInteger(x)&&x>=0&&x<=18&&x===a[a.length-1-i]&&
    (2*i+1!==a.length||x%2===0));
  const canonical=(n,d)=>d.length>0&&d.every(x=>Number.isInteger(x)&&x>=0&&x<=9)&&
    d[d.length-1]>0&&value(d)===n;
  const pair=d=>d.map((x,i)=>x+d[d.length-1-i]);
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const step=n=>n+reverse(n);
  const s=input.s,r=input.r,se=edge(s),re=edge(r),S=s.length,R=r.length;
  const rProfile=r[0]===6&&r[1]===1&&r[2]===16&&
    eq(re.cuts.slice(1,5),[0,0,1,1])&&
    eq([re.cuts[R-1],re.cuts[R-2],re.cuts[R-3]],[0,1,1])&&
    ((r[3]===9&&re.cuts[R-4]===1)||(r[3]===14&&re.cuts[R-4]===0));
  const outer=(se.clock===0&&S===R&&s[0]===3&&se.cuts[1]===0&&se.cuts[S-1]===0)||
    (se.clock===1&&R===S+1&&s[0]===15&&se.cuts[1]===1);
  const incoming=se.clock===0&&se.width===S&&S===R&&eq(s.slice(0,3),[3,0,18])&&
    eq(se.cuts.slice(1,4),[0,0,1])&&
    eq([se.cuts[S-1],se.cuts[S-2],se.cuts[S-3]],[0,1,0])&&
    ((r[3]===9&&s[3]===4&&se.cuts[4]===0&&se.cuts[S-4]===0)||
     (r[3]===9&&s[3]===9&&se.cuts[4]===1&&se.cuts[S-4]===0)||
     (r[3]===14&&s[3]===6&&se.cuts[4]===0&&se.cuts[S-4]===1));
  const target=318996590803n,seed=209289607901n,oldSeed=519999290701n,seedD=input.seedDigits;
  const controlFields=[
    ["Admissible12 earlierControlS",S===12&&admissible(s)],
    ["NG clock0",se.clock===0],
    ["Next width12",se.width===12],
    ["Full SAME residualR join",eq(se.next,r)],
    ["SixOneSixteenRProfile",rProfile],
    ["SixIncomingOuter",outer],
    ["SixOneSixteenIncomingEntry",incoming],
    ["Source weighted value",value(s)===target],
    ["Source weighted mod11",value(s)%11n===0n],
    ["Source weighted mod3",value(s)%3n===1n],
    ["Canonical successor from output",canonical(target,se.digits)],
    ["Canonical successor pair row equals SAME residualR",eq(pair(se.digits),r)],
    ["Numeric successor step merges at627092290616",step(target)===627092290616n],
    ["Canonical successor differs from prior convenient seed",target!==oldSeed],
    ["Canonical earlier seed",canonical(seed,seedD)],
    ["Canonical earlier seed pair row equals earlierControlS",eq(pair(seedD),s)],
    ["Earlier numeric step",step(seed)===target],
    ["Earlier seed mod11",seed%11n===0n],
    ["Earlier seed mod3",seed%3n===2n]
  ];
  for(let i=0;i<controlFields.length;i++)check("Control field"+(i+1)+": "+controlFields[i][0],controlFields[i][1]);
  const sequence=input.sequence.map(BigInt);
  check("Complete seven-number path has six exact numeric edges",
    sequence.length===7&&sequence.every((n,i)=>i===sequence.length-1||step(n)===sequence[i+1]),
    sequence.map((n,i)=>({n:n.toString(),mod11:Number(n%11n),mod3:Number(n%3n),
      next:i<sequence.length-1?step(n).toString():null})));
  check("All seven canonical numbers are divisible11 and nondivisible3",
    sequence.every(n=>n%11n===0n&&n%3n!==0n));
  check("Two new literal functions contain exactly24 entries",s.length+seedD.length===24);
  return {schema:"p196-earlier-incoming-bounded-arithmetic-v1",
    status:"COMPUTATIONAL_CHECKS_PASS_NOT_LEAN_ACCEPTANCE",
    input,checks,check_count:checks.length,
    local_frontiers:{ng6,g6,g61,ng61,ng6116,ng9,ng14,retained_h_to_r:ancestry},
    fixed_control:{source:s,target_r:r,source_edge:se,target_r_edge:re,
      source_value:value(s).toString(),seed:seed.toString(),seed_digits:seedD,
      seed_reverse:reverse(seed).toString(),sequence:sequence.map(String)},
    remaining_branch:"r1=6 retained; no complete deeper incoming classification asserted",
    actual196_membership_asserted:false,proof_execution_count:0,
    target_census_count:0,controller_ref_payload_actions:0};
}
