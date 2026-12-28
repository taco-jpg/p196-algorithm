(function evaluate(input) {
  const checks=[],check=(name,ok,details={})=>{checks.push({name,pass:!!ok,...details});if(!ok)throw Error(name);};
  const files=Object.fromEntries(input.source_files.map(x=>[x.role,x]));
  const fs=files.physical_frames.text;
  const start=fs.indexOf("def frames : List Frame := ["),end=fs.indexOf("\n]",start);
  check("complete literal frame block",start>=0&&end>start);
  const frameLines=fs.slice(start,end).split("\n").filter(x=>x.trim().startsWith("{ lowIn"));
  const frames=frameLines.map(line=>Object.fromEntries([...line.matchAll(/(\w+)\s*:=\s*(\[[^\]]*\]|\d+|true|false)/g)].map(m=>[m[1],JSON.parse(m[2])])));
  check("76 exact physical frames",frames.length===76&&frames.every(x=>Array.isArray(x.targetLeft)));
  const bulk=files.bulk_words.text;
  const evenMatch=bulk.match(/def eightEven[^:]*:\s*List Nat\s*:=\s*(\[[^\]]*\])/);
  const oddMatch=bulk.match(/def eightOdd[^:]*:\s*List Nat\s*:=\s*(\[[^\]]*\])/);
  check("both bulk words parsed from exact source",!!evenMatch&&!!oddMatch);
  const even=JSON.parse(evenMatch[1]),odd=JSON.parse(oddMatch[1]);
  const rs=files.rotation.text;
  const inletMatch=rs.match(/def lowIn[\s\S]*?then\s*(\[[^\]]*\])\s*else\s*(\[[^\]]*\])/);
  check("low inlet arrays parsed from exact source",!!inletMatch);
  const lowEven=JSON.parse(inletMatch[1]),lowOdd=JSON.parse(inletMatch[2]);
  check("rotation formula bound",rs.includes("(10*phase t/76)%8")&&rs.includes("t%304"));
  const word=u=>{const p=u%304,r=Math.floor(10*p/76)%8,a=p%2===0?even:odd;return a.slice(r).concat(a.slice(0,r));};
  const inlet=u=>{const p=u%304,r=Math.floor(10*p/76)%8;return(p%2===0?lowEven:lowOdd)[r];};
  function fullStep(a,u,t) {
    const Q=word(u).concat(a),Z=word(u+1),crop=frames[u%76].targetLeft.length;
    const H=Array(Q.length+1).fill(0),L=Array(Q.length+1).fill(0);H[Q.length]=t;L[0]=inlet(u);
    for(let j=Q.length-1;j>=0;j--)H[j]=Math.floor((Q[j]+H[j+1])/10);
    for(let j=0;j<Q.length;j++)L[j+1]=Math.floor((Q[j]+L[j])/10);
    const out=[];
    for(let j=1;j<Q.length;j++){
      const x=(Q[j]+L[j])%10+(u%2===0?(Q[j-1]+H[j])%10:(Q[j]+H[j+1])%10),target=j-crop;
      if(target<0)continue;
      if(target<8){if(x!==Z[target])return null;}else out.push(x);
    }
    return out;
  }
  function fullSurvival(seed,keep=false) {
    let states=new Map([[seed.join(","),seed]]),layers=[];
    for(let u=8;u<=22;u++){
      const next=new Map();
      for(const a of states.values())for(let t=0;t<=1;t++){const q=fullStep(a,u,t);if(q)next.set(q.join(","),q);}
      if(keep)layers.push({phase:u+1,rows:[...next.values()]});
      if(next.size===0)return{survives:false,rejection_edge:u,...(keep?{layers}:{})};
      states=next;
    }
    return{survives:true,rows:[...states.values()],...(keep?{layers}:{})};
  }
  function scans(q,inlet,tail){
    const H=Array(q.length+1).fill(0),L=Array(q.length+1).fill(0);H[q.length]=tail;L[0]=inlet;
    for(let j=q.length-1;j>=0;j--)H[j]=Math.floor((q[j]+H[j+1])/10);
    for(let j=0;j<q.length;j++)L[j+1]=Math.floor((q[j]+L[j])/10);
    return{H,L};
  }
  function compactStep(q,u,t){
    const l=u<=15?u%2:1-u%2,b=u<=15?0:16,{H,L}=scans(q,l,t);
    return q.map((x,j)=>(x+L[j])%10+(u%2===0?((j===0?b:q[j-1])+H[j])%10:(x+H[j+1])%10));
  }
  const memo=new Map();
  function compactSurvival(u,q){
    const key=u+":"+q.join(",");if(memo.has(key))return memo.get(key);
    let answer=false;
    for(let t=0;t<=1&&!answer;t++){
      const l=u<=15?u%2:1-u%2,{H}=scans(q,l,t);
      if(u===22){answer=(q[0]+1)%10+(16+H[0])%10===12;continue;}
      if(u===15){
        if(H[0]!==0||(q[0]+1)%10+(q[0]+H[1])%10!==16)continue;
        answer=compactSurvival(16,compactStep(q,u,t).slice(1));continue;
      }
      const want=u<15?0:1;
      if(u%2===1&&H[0]!==want)continue;
      answer=compactSurvival(u+1,compactStep(q,u,t));
    }
    memo.set(key,answer);return answer;
  }

  const inlet_cases=[];
  for(let l=0;l<=1;l++)for(let r=0;r<=1;r++){
    const value=(9+l)%10+(9+r)%10;
    inlet_cases.push({l,r,value});check("exact odd7 inlet case "+l+"_"+r,value===(l===0?(r===0?18:9):(r===0?9:0)));
  }
  const upper_gap=[];
  for(let v=0;v<=18;v++)for(let u=0;u<=18;u++)for(let r=0;r<=1;r++){
    const p=Math.floor((u+r)/10),y=v%10+Math.floor((v+p)/10),m=(u+Math.floor(v/10))%10+(v+p)%10;
    upper_gap.push({v,u,r,p,y,m,holds:m<=y+10});check("even6 upper gap "+v+"_"+u+"_"+r,m<=y+10);
  }
  const profile_cases=[],survivors=[],rejection_edges={};
  for(let y=1;y<=9;y++)for(let m=0;m<=18;m++)for(let r=0;r<=1;r++)for(let z=0;z<=18;z++){
    const e=Math.floor((y+1)/10),h=Math.floor((m+r)/10);
    const seed=[(y+1)%10+(y+h)%10,(m+e)%10+(m+r)%10,(9+1)%10+(9+r)%10,z];
    const eligible=y+h<=9&&Math.floor((m+e)/10)===1&&m<=y+10;
    const record={y,m,r,z,e,h,seed,eligible};
    if(eligible){
      const full=fullSurvival(seed,true),compact=compactSurvival(8,seed);
      Object.assign(record,{full,compact});
      check("actual-frame compact equality "+y+"_"+m+"_"+r+"_"+z,compact===full.survives);
      check("sharp surviving profile "+y+"_"+m+"_"+r+"_"+z,!full.survives||(y===6&&m===12&&r===0&&z>=9));
      if(full.survives)survivors.push({y,m,r,z,seed});
      else rejection_edges[full.rejection_edge]=(rejection_edges[full.rejection_edge]||0)+1;
    }
    profile_cases.push(record);
  }
  check("all6498 quantified profile assignments",profile_cases.length===6498);
  check("exact1691 eligible profile assignments",profile_cases.filter(x=>x.eligible).length===1691);
  check("ten projected survivors through22",survivors.length===10&&survivors.every(x=>x.seed[0]===14&&x.seed[1]===4&&x.seed[2]===9&&x.seed[3]>=9));
  const early_candidates=[];
  for(let v=3;v<=18;v++)for(let u=0;u<=18;u++)for(let x=0;x<=18;x++)for(let t=0;t<=1;t++){
    const q=fullStep([0,v,u,x],6,t);if(!q||q[3]!==9)continue;
    for(let r=0;r<=1;r++){const s=scans(q,0,r),tri=fullStep(q,7,r);
      if(tri&&s.L[3]===1)early_candidates.push({v,u,x,t6:t,r7:r,row7:q,triple8:tri,low7_11:s.L[3],high7_12:r});}
  }
  const early_triples=[...new Map(early_candidates.map(x=>[x.triple8.join(","),x.triple8])).values()];
  check("1008 early actual-scan candidates",early_candidates.length===1008);
  check("85 distinct early triples",early_triples.length===85);
  function projected38(seed){
    let states=new Map([[seed.join(","),{row:seed,path:[]}]]),counts=[];
    for(let u=8;u<=38;u++){
      const next=new Map();
      for(const st of states.values())for(let t=0;t<=1;t++){
        const q=fullStep(st.row,u,t);
        if(q&&!next.has(q.join(",")))next.set(q.join(","),{row:q,path:st.path.concat({phase:u,row:st.row,tail:t,next:q})});
      }
      counts.push({edge:u,before:states.size,after:next.size});
      if(!next.size)return{survives:false,rejection_edge:u,counts};
      states=next;
    }
    return{survives:true,states:[...states.values()],counts};
  }
  const early_seed_results=[];
  for(const tri of early_triples)for(let z=0;z<=18;z++){
    const seed=tri.concat(z),through22=fullSurvival(seed),through38=projected38(seed);
    early_seed_results.push({seed,through22,through38});
    if(seed[2]===0)check("early zero branch rejected "+seed.join("_"),!through22.survives);
  }
  check("1615 early projected seeds",early_seed_results.length===1615);
  check("nine projected survivors through38",early_seed_results.filter(x=>x.through38.survives).length===9);
  return{schema:"p196.e8-phase-seven-nine-nonzero-low.finite-result.v1",status:"PASS_COMPUTATIONAL_ONLY_UNCOMPILED",
    check_count:checks.length,failed:0,checks,inlet_cases,upper_gap,profile_cases,eligible_profile_count:1691,survivors,rejection_edges,
    early_candidates,early_triples,early_seed_results,
    qualification:"The nonzero low alternatives are 0/9, correcting tentative8/9. Projected survivors satisfy necessary finite prefix equations only; no complete returning history, occurrence, realizability, Lean execution, or kernel admission is asserted. The earlier eighteen-case computation is not repeated."};
})
