function runRootEightWidthSeven(frames) {
  if (frames.length !== 76) throw Error("Expected the complete76-row original frame table");
  const roots=[];
  for (const n of [1,2,4,6]) for (const a of [8,17,18]) for(let m=0;m<=18;m++) {
    const charge=((a-m+n+4)%11+11)%11;
    if(charge===3 && (n!==1 || m===8 || m===17)) roots.push([a,m,n,0,8,6,2]);
  }
  if(roots.length!==17) throw Error("Root-domain count changed");
  function normalize(A,c) {
    const digits=[];
    for(const x of A){digits.push((x+c)%10);c=Math.floor((x+c)/10);}
    return {digits,exit:c};
  }
  function edge(t,Q) {
    const u=[2,4,8,16,14,10][t%6],v=[2,4,8,16,14,10][(t+1)%6];
    const c=u>9?1:0,d=u-9*c,b=frames[t%76];
    const f={...b,highIn:c,lowHead0:[d],lowHead1:[d],
      highRight0:Array(b.highRight0.length).fill(d),
      highRight1:Array(b.highRight0.length).fill(d),
      suffix0:true,suffix1:true,targetRight:Array(b.targetRight.length).fill(v)};
    const A=Q.concat([u,u]),lo=normalize(A,f.lowIn),hi=normalize(A.slice().reverse(),f.highIn);
    const low=lo.digits.concat(lo.exit===0?f.lowHead0:f.lowHead1);
    const high=(hi.exit===0?f.highLeft0:f.highLeft1).concat(hi.digits.slice().reverse(),lo.exit===0?f.highRight0:f.highRight1);
    const raw=low.slice(0,Math.min(low.length,high.length)).map((x,i)=>x+high[i]);
    const next=raw.slice(f.targetLeft.length,f.targetLeft.length+Q.length);
    const expected=f.targetLeft.concat(next,[v,v],f.targetRight);
    const bounded=A.every(x=>Number.isInteger(x)&&x>=0&&x<=18);
    const prefix=hi.exit===0?f.prefix0:f.prefix1;
    const suffix=lo.exit===0?f.suffix0:f.suffix1;
    const windowEqual=JSON.stringify(raw)===JSON.stringify(expected);
    return {t,source:Q,target:next,raw,expected,lowExit:lo.exit,highExit:hi.exit,
      bounded,prefix,suffix,windowEqual,accepted:bounded&&prefix&&suffix&&windowEqual};
  }
  const results=roots.map((root,index)=>{
    let Q=root;const edges=[];
    for(let t=0;t<228;t++){
      const e=edge(t,Q);edges.push(e);
      if(!e.accepted)return {index,root,status:"REJECTED_ORIGINAL_PHYSICAL_EDGE",failedPhase:t,checkedEdges:t+1,edges};
      Q=e.target;
    }
    return {index,root,status:JSON.stringify(Q)===JSON.stringify(root)?"CLOSED_228_CANDIDATE":"SURVIVES_228_WITHOUT_ROOT_CLOSURE",edges,final:Q};
  });
  return {schema:"ffba-root8-width7-original-physical-query-v1",
    status:"COMPUTATIONAL_EVIDENCE_ONLY_LEAN_CERTIFICATE_PENDING",
    rootDomain:{width:7,shape:"[a,m,n,0,8,6,2]",head:[8,17,18],fifth:[1,2,4,6],sixthBounds:[0,18],
      chargeModulo11:3,fifthOneSixth:[8,17],count:roots.length},
    results,histogram:results.reduce((o,r)=>{const k=String(r.failedPhase);o[k]=(o[k]||0)+1;return o;},{})};
}
if (typeof require !== "undefined" && require.main === module) {
  const fs=require("node:fs");
  const frames=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  process.stdout.write(JSON.stringify(runRootEightWidthSeven(frames),null,2)+"\n");
}
