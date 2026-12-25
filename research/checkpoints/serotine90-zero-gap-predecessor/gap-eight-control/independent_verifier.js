/* Independent fixed-witness arithmetic. No graph enumeration, Lean execution,
   proof replay, network, filesystem, workflow, artifact or ref operations.
   Input: exact JSON blob0e020efbe97d978f84a7e372fa1d5db8ac34cde0.
   acceptedLiveStates is extracted from source6dd36335a866408eabfbc65241ce4fa68bd6d0cb.
   All nine rows are reconstructed from each first canonical numeral. */
function verifyGap8(data, acceptedLiveStates = [[9,1,0,0,1,1,0],[4,0,0,1,1,1,0],[4,0,1,1,1,1,0],[7,0,0,1,1,0,0],[7,0,1,1,1,0,0],[9,0,1,1,0,1,0],[16,1,0,1,1,0,0],[16,1,1,1,1,0,0],[4,0,1,1,1,0,1],[11,1,1,0,1,0,0],[14,1,0,0,0,1,0],[9,0,1,1,0,0,1],[14,1,0,0,0,0,1],[14,1,1,0,0,0,1],[16,1,0,0,1,1,1],[16,1,1,0,1,1,1],[2,0,0,0,0,1,1],[2,0,1,0,0,1,1],[9,1,0,0,1,0,1],[11,1,0,0,0,1,1],[11,1,1,0,0,1,1]]) {
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const digits=n=>n.toString().split("").reverse().map(Number);
  const fromDigits=ds=>ds.reduce((sum,d,i)=>sum+BigInt(d)*10n**BigInt(i),0n);
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const pairs=ds=>ds.map((d,i)=>d+ds[ds.length-1-i]);
  const between=(lo,hi,p,inclusive=false)=>{
    for(let i=lo;i<(inclusive?hi+1:hi);i++)if(!p(i))return false;
    return true;
  };
  const initialNumbers=[
    "95299474999299473855959800000000005050000005002",
    "95299474999999991310755300000005000000000005002",
    "95299474999999991310759350000005000000000005002"
  ];
  const names=["q","r","p","T","G","E","H","K","M"];
  const widths=[47,48,48,48,49,50,50,50,50];
  const clocks=[1,0,0,1,1,0,0,0,0];
  const allChecks=[], witnesses=[];
  const check=(w,group,name,pass,actual,expected)=>{
    const c={witness:w,group,name,pass:Boolean(pass)};
    if(actual!==undefined)c.actual=actual;
    if(expected!==undefined)c.expected=expected;
    allChecks.push(c);return c.pass;
  };
  check(null,"input","three fixed witnesses",data.witnesses.length===3);
  data.witnesses.forEach((claimed,wi)=>{
    const ns=[BigInt(initialNumbers[wi])];
    for(let t=0;t<9;t++)ns.push(ns[t]+reverse(ns[t]));
    const rows=ns.slice(0,9).map((n,ri)=>{
      const ds=digits(n), row=pairs(ds), carry=[0], output=[];
      for(const coefficient of row){
        const s=coefficient+carry[carry.length-1];
        output.push(s%10);carry.push(Math.floor(s/10));
      }
      const terminal=carry[carry.length-1];
      if(terminal!==0)output.push(terminal);
      const width=row.length, nextWidth=output.length, next=pairs(output);
      const canonical=width>0 && ds.every(d=>Number.isInteger(d)&&0<=d&&d<=9)
        && ds[width-1]>0 && fromDigits(ds)===n;
      const admissible=width>0 && row[0]>0 && row.every(c=>Number.isInteger(c)&&0<=c&&c<=18)
        && row.every((c,i)=>c===row[width-1-i])
        && row.every((c,i)=>i!==width-1-i||c%2===0);
      const actual={
        name:names[ri],width,inputNumber:n.toString(),inputDigits:ds,row,carry,
        digits:output,terminal,nextWidth,next,columnValue:fromDigits(row).toString(),
        centre:width%2===0
          ?{parity:"even",columns:[width/2-1,width/2],coefficients:[row[width/2-1],row[width/2]],
             cut:width/2,carry:carry[width/2],
             adjacentCuts:[carry[width/2-1],carry[width/2],carry[width/2+1]]}
          :{parity:"odd",column:(width-1)/2,coefficient:row[(width-1)/2],
             cuts:[(width-1)/2,(width+1)/2],
             carries:[carry[(width-1)/2],carry[(width+1)/2]]},
        canonical,admissible
      };
      const expected=claimed.rows[ri];
      check(wi,"row",names[ri]+" genuine canonical digits",canonical);
      check(wi,"row",names[ri]+" exact Admissible definition",admissible);
      check(wi,"row",names[ri]+" coefficient array",eq(row,expected.row));
      check(wi,"row",names[ri]+" complete carry array",eq(carry,expected.carry));
      check(wi,"row",names[ri]+" complete output digits",eq(output,expected.digits));
      check(wi,"row",names[ri]+" full nextColumns array",eq(next,expected.next));
      check(wi,"row",names[ri]+" width, terminal, nextWidth",
        width===expected.width&&terminal===expected.terminal&&nextWidth===expected.nextWidth);
      check(wi,"row",names[ri]+" output numeral equals independent reverse-add",
        fromDigits(output)===ns[ri+1]&&eq(output,digits(ns[ri+1])));
      check(wi,"row",names[ri]+" column polynomial equals independent reverse-add",
        fromDigits(row)===ns[ri+1]);
      check(wi,"row",names[ri]+" actual carry bits",carry.every(c=>c===0||c===1));
      return actual;
    });
    const [q,r,p,T,G,E,H,K,M]=rows;
    const L=q.width,W=r.width,V=p.width,U=G.width,N=E.width,j=16,v=24,u=j+2;
    const state=i=>[q.row[i-1],q.carry[i],q.carry[L-i],
      r.carry[i],r.carry[W-i],p.carry[i],p.carry[V-i]];
    const actualInlet=state(j);
    const residues=ns.map((n,i)=>({index:i,number:n.toString(),width:n.toString().length,
      mod3:Number(n%3n),mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n)}));
    check(wi,"numeric","exact independent ten-number sequence",eq(ns.map(String),claimed.numbers));
    check(wi,"numeric","exact first canonical digit array",eq(digits(ns[0]),claimed.canonicalDigits));
    check(wi,"numeric","reported mod3/mod9",eq(residues.map(x=>({mod9:x.mod9,mod3:x.mod3})),claimed.numberResidues));
    check(wi,"physical","all nine widths",eq(rows.map(x=>x.width),widths));
    check(wi,"physical","all eight transition clocks plus final clock",eq(rows.map(x=>x.terminal),clocks));
    for(let i=0;i<8;i++)check(wi,"join",names[i]+" -> "+names[i+1],
      rows[i].nextWidth===rows[i+1].width&&eq(rows[i].next,rows[i+1].row));
    check(wi,"physical","canonical first numeral is positive",ns[0]>0n);
    check(wi,"physical","final row entirely low",M.row.every(x=>x<=9));
    check(wi,"physical","ninth successor is a genuine palindrome",ns[9]===reverse(ns[9]));
    check(wi,"prefix","r2777 full first four",eq(r.row.slice(0,4),[2,7,7,7]));
    check(wi,"prefix","r first four low/high cuts zero",
      [1,2,3,4].every(i=>r.carry[i]===0&&r.carry[W-i]===0));
    check(wi,"prefix","p fourth low/high cuts",p.carry[4]===1&&p.carry[V-4]===0);
    const fifthFacts={
      q3:q.row[3],q4:q.row[4],r4:r.row[4],p4:p.row[4],
      qCut4:q.carry[4],qCut5:q.carry[5],qCutLm3:q.carry[L-3],
      qCutLm4:q.carry[L-4],qCutLm5:q.carry[L-5],
      rCut5:r.carry[5],rCutWm5:r.carry[W-5],
      pCut5:p.carry[5],pCutVm5:p.carry[V-5]
    };
    const expectedFifth={q3:14,q4:9,r4:4,p4:9,qCut4:1,qCut5:1,
      qCutLm3:1,qCutLm4:0,qCutLm5:0,rCut5:0,rCutWm5:1,pCut5:1,pCutVm5:0};
    check(wi,"prefix","all thirteen actual fifth-entry facts",eq(fifthFacts,expectedFifth));
    check(wi,"prefix","T exact 9,9,10,9 entrance",eq(T.row.slice(0,4),[9,9,10,9]));
    check(wi,"prefix","T full nine prefix before marker",between(4,j,i=>T.row[i]===9));
    check(wi,"prefix","T marker at16",T.row[j]===4);
    check(wi,"prefix","original wrapper marker bounds",6<=j&&j<V-4&&T.row[j]<=8);
    check(wi,"prefix","actual inlet agrees with declared inlet",eq(actualInlet,claimed.inlet));
    check(wi,"prefix","actual inlet is accepted live state",acceptedLiveStates.some(s=>eq(s,actualInlet)));
    check(wi,"prefix","actual starting state at4",eq(state(4),[14,1,0,0,0,1,0]));
    check(wi,"prefix","declared target half",eq(T.row.slice(j,v),claimed.targetHalfFromMarker));
    const entranceArgs=[E.row[j+1],T.row[j+1],T.row[j+2],G.row[j+1],G.row[j+2],
      T.carry[j+2],T.carry[j+3],T.carry[V-(j+2)],G.carry[j+3],G.carry[U-(j+2)]];
    const [F,A,B,G1,G2,a,t,b,D,R]=entranceArgs;
    const entrance=t===b&&D===R&&F===8&&A===8+9*a&&[8,17].includes(A)
      &&G1===12&&G2===15&&D===1&&B===7+9*t&&[7,16].includes(B);
    check(wi,"contract","SourceEntranceSupport exact F8 branch",entrance,entranceArgs);
    const centreProfileArgs=[E.row[v],H.row[v],K.row[v],M.row[v],H.carry[N-v]];
    const [Ev,Hv,Kv,Mv,delta]=centreProfileArgs;
    const profile=delta===0&&Ev===10&&Hv===1&&Kv===3&&Mv===7;
    check(wi,"contract","SevenEightEvenCentreProfiles exact branch",profile,centreProfileArgs);
    const phase=((v-1)-(u-1))%2===0?F-5:9-(F-5);
    const lift=F===8&&delta===0&&phase===3&&Ev===10&&G.row[v]===16;
    check(wi,"contract","EvenSourceCentreLift exact branch",lift,[F,delta,phase,Ev,G.row[v]]);
    const massArgs=[F,Ev,Number(fromDigits(G.row)%9n),Number(fromDigits(T.row)%9n)];
    const mass=eq(massArgs,[8,10,7,8]);
    check(wi,"contract","EvenSourceCentreMass exact branch",mass,massArgs);
    const notThree=fromDigits(T.row)%3n!==0n;
    const centreNondiv3=!notThree||(F===7&&[12,14,15].includes(Ev))||(F===8&&Ev===10);
    check(wi,"contract","EvenSourceCentreData nondiv3 implication",centreNondiv3,
      {antecedent:notThree,conclusion:F===8&&Ev===10});
    const centreData=profile&&lift&&mass&&centreNondiv3;
    check(wi,"contract","all EvenSourceCentreData conjuncts",centreData);
    check(wi,"contract","later E full nine collar",between(j+2,v,i=>E.row[i]===9));
    check(wi,"contract","F8 at17",E.row[j+1]===8);
    check(wi,"contract","exit10 at24",E.row[v]===10);
    check(wi,"contract","same witness dimensions and gap",
      claimed.j===j&&claimed.v===v&&j>=1&&j+8===v&&V===2*v&&L===2*v-1);
    check(wi,"contract","earlier G/NG/NG and full joins",
      q.admissible&&r.admissible&&p.admissible&&q.terminal===1&&r.terminal===0
      &&p.terminal===0&&q.nextWidth===W&&eq(q.next,r.row)&&r.nextWidth===V&&eq(r.next,p.row));
    check(wi,"contract","T/G growth and actual let-bound aliases",
      T.terminal===1&&G.terminal===1&&p.nextWidth===V&&eq(p.next,T.row)
      &&T.nextWidth===U&&eq(T.next,G.row)&&G.nextWidth===N&&eq(G.next,E.row));
    check(wi,"contract","entire proposed False input is inhabited",
      q.admissible&&r.admissible&&p.admissible&&q.terminal===1&&r.terminal===0&&p.terminal===0
      &&q.nextWidth===W&&eq(q.next,r.row)&&r.nextWidth===V&&eq(r.next,p.row)
      &&j>=1&&j+8<=v&&V===2*v&&acceptedLiveStates.some(s=>eq(s,actualInlet))
      &&T.terminal===1&&G.terminal===1&&T.row[j]===4&&entrance&&centreData
      &&between(j+2,v,i=>E.row[i]===9)&&E.row[j+1]===8&&E.row[v]===10);
    const stripPorts=[];
    for(let i=u;i<=v;i++)stripPorts.push({i,eLow:E.carry[i],hLow:H.carry[i],
      eHigh:E.carry[N-i],hHigh:H.carry[N-i],kLow:K.carry[i],kHigh:K.carry[N-i]});
    const stripA=between(u,v,i=>E.carry[i]===0&&H.carry[i]===1&&E.carry[N-i]===1
      &&H.carry[N-i]===H.carry[N-u],true);
    const stripB=between(u,v,i=>H.row[i]===9);
    const stripC=H.carry[N-u]===0&&between(u,v,i=>K.carry[i]===K.carry[u]
      &&K.carry[N-i]===K.carry[N-u],true)&&K.carry[u]+K.carry[N-u]>=1
      &&between(u,v,i=>K.row[i]===9&&M.row[i]===9*(1-K.carry[u])+9*(1-K.carry[N-u]));
    check(wi,"wrapper","full NineStripTransfer, delta0 branch",stripA&&stripB&&stripC);
    check(wi,"wrapper","first exit selected by exact full collar",
      u<v&&2*v<N&&E.row[v]!==9&&between(u,v,i=>E.row[i]===9));
    check(wi,"wrapper","later three actual nongrowth transitions",
      E.terminal===0&&H.terminal===0&&K.terminal===0);
    const growthPorts=[];
    for(let i=j+1;i<v;i++){
      const rho=((i-(u-1))%2===0)?3:6;
      growthPorts.push({i,rho,coefficient:G.row[i],lowAfter:G.carry[i+1],
        reflected:G.carry[U-i],match:G.row[i]===rho+9*G.carry[i+1]
          &&G.carry[i+1]===G.carry[U-i]});
    }
    check(wi,"wrapper","actual alternating growth strip",growthPorts.every(x=>x.match));
    check(wi,"wrapper","delayed growth strip cut aliases",
      between(u,v,i=>G.carry[i]===G.carry[U-i+1],true));
    const innerCells=[];
    for(let i=j;i<v;i++){
      const s=state(i),x=q.row[i],qa=q.carry[L-1-i],rb=r.carry[W-1-i],pc=p.carry[V-1-i];
      const R=(x+s[1])%10+(s[0]+s[2])%10;
      const P=(R+s[3])%10+(R+rb)%10;
      const target=(P+s[5])%10+(P+pc)%10;
      const nextState=[x,Math.floor((x+s[1])/10),qa,Math.floor((R+s[3])/10),rb,
        Math.floor((P+s[5])/10),pc];
      const valid=s[2]===Math.floor((x+qa)/10)&&s[4]===Math.floor((R+rb)/10)
        &&s[6]===Math.floor((P+pc)/10)&&target===T.row[i];
      innerCells.push({i,state:s,x,a:qa,b:rb,c:pc,R,P,T:target,nextState,
        valid,actualRows:R===r.row[i]&&P===p.row[i],actualNext:eq(nextState,state(i+1))});
    }
    check(wi,"cells","eight actual earlier cells, all reflected quotients and aliases",
      innerCells.every(x=>x.valid&&x.actualRows&&x.actualNext));
    const delayedBalances=[];
    for(let i=j+1;i<=v;i++){
      const left=G.row[i]+10*(T.carry[i+1]+T.carry[V-i+1]);
      const right=T.row[i]+T.row[i-1]+T.carry[i]+T.carry[V-i];
      delayedBalances.push({i,coefficient:G.row[i],targetLow:T.carry[i],
        targetNextLow:T.carry[i+1],targetHigh:T.carry[V-i],
        targetPreviousHigh:T.carry[V-i+1],left,right,equal:left===right});
    }
    check(wi,"cells","eight actual delayed reflected balances",delayedBalances.every(x=>x.equal));
    const last=innerCells[innerCells.length-1],s=last.state,nxt=last.nextState;
    const terminalTests={
      qCentreEven:last.x%2===0,qActualCutAlias:last.a===s[1],
      qOtherCutAlias:nxt[1]===s[2],rCentralCuts:nxt[3]===nxt[4],
      pCentralCuts:nxt[5]===nxt[6],targetCentralCuts:T.carry[v]===T.carry[V-v],
      targetCentreFibre:T.row[v-1]===8+9*T.carry[v],
      growthCentre:2*((T.row[v-1]+T.carry[v])%10)===G.row[v],
      growthCentreHigh:Math.floor((G.row[v]+G.carry[v])/10)===G.carry[v+1],
      growthLastBackward:Math.floor((G.row[v-1]+G.carry[v+1])/10)===G.carry[v],
      exitTen:(G.row[v]+G.carry[v])%10+(G.row[v-1]+G.carry[v+1])%10===E.row[v]
    };
    check(wi,"centre","all eleven actual terminal tests",Object.values(terminalTests).every(Boolean));
    check(wi,"centre","true T centre carry pair and coefficient",
      T.carry[v+1]===T.carry[v]&&T.row[v]===G.row[v]/2+9*T.carry[v]
      &&T.row[v-1]===T.row[v]);
    check(wi,"centre","exact E/H/K/M actual central cuts at25",
      eq([E.carry[25],H.carry[25],K.carry[25],M.carry[25]],[1,0,0,0]));
    check(wi,"centre","actual exit high H cut is26, value0",H.carry[N-v]===0&&N-v===26);
    check(wi,"numeric","all ten canonical numbers nondivisible by3",residues.every(x=>x.mod3!==0));
    const expectedMod11=wi===0?[5,10,0,0,0,0,0,0,0,0]
      :wi===1?[0,0,0,0,0,0,0,0,0,0]:[9,7,0,0,0,0,0,0,0,0];
    check(wi,"numeric","exact mod11 residues",eq(residues.map(x=>x.mod11),expectedMod11),
      residues.map(x=>x.mod11),expectedMod11);
    const mine=allChecks.filter(x=>x.witness===wi);
    witnesses.push({index:wi,j,v,L,W,V,U,N,rows,numbers:ns.map(String),residues,actualInlet,
      fifthFacts,entranceArgs,centreProfileArgs,massArgs,phase,stripPorts,growthPorts,
      innerCells,delayedBalances,terminalTests,
      fullProposedContractSatisfied:mine.filter(x=>x.group==="contract").every(x=>x.pass),
      allChecks:mine.every(x=>x.pass),passed:mine.filter(x=>x.pass).length,
      failed:mine.filter(x=>!x.pass)});
  });
  return {
    schema:"p196-gap8-independent-fixed-witness-reconstruction-v1",
    method:"Independent BigInt reverse-add from each literal seed; full coefficients/carries regenerated. No broad graph execution.",
    source_data:"0e020efbe97d978f84a7e372fa1d5db8ac34cde0",
    source_search_code:"92863e5fcabe6eda40cc08a1947f066cafb1daed",
    proposed_false_contract:"06dda705acf5cf906a2912c7bf10f2a2932c5154",
    selected_strongest_witness:1,
    witnesses,checks:allChecks,passed:allChecks.filter(x=>x.pass).length,
    failed:allChecks.filter(x=>!x.pass),allChecks:allChecks.every(x=>x.pass),
    status:"COMPUTATIONAL_FIXED_WITNESS_VERIFICATION_ONLY_LEAN_ACCEPTANCE_PENDING",
    actual196Occurrence:"NOT SUPPLIED OR INFERRED"
  };
}
