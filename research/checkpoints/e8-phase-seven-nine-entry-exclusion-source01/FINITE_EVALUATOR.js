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
  const scalar=[];
  for(let v=0;v<=18;v++)for(let u=0;u<=18;u++)for(let r=0;r<=1;r++){
    const p=Math.floor((u+r)/10),y=v%10+Math.floor((v+p)/10),m=(u+Math.floor(v/10))%10+(v+p)%10;
    scalar.push({v,u,r,p,y,m,premise:y<=9,holds:y>9||y<=m+1});
  }
  check("all 722 qualified early scalar cases",scalar.length===722&&scalar.every(x=>x.holds));
  const scalarScopeCounterexamples=scalar.filter(x=>x.y>x.m+1);
  check("early scalar premise is necessary",scalarScopeCounterexamples.length===18&&scalarScopeCounterexamples.every(x=>x.y===10));
  const entries=[],rejections={};
  for(let y=1;y<=9;y++)for(let m=0;m<=9;m++)for(let z=0;z<=18;z++){
    const e=Math.floor((y+1)/10),seed=[(y+1)%10+y,2*m+e,18,z],eligible=m+e<=9&&y<=m+1;
    const compact=compactSurvival(8,seed),full=fullSurvival(seed,eligible);
    if(eligible){check("entry_"+y+"_"+m+"_"+z,!compact&&!full.survives);rejections[full.rejection_edge]=(rejections[full.rejection_edge]||0)+1;}
    entries.push({y,m,z,e,seed,eligible,compact,full});
  }
  check("exact 1710 endpoint seed assignments",entries.length===1710);
  const comparison=[],survivors=[];
  for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)for(let z=0;z<=18;z++){
    const seed=[a,b,18,z],compact=compactSurvival(8,seed),full=fullSurvival(seed);
    check("projection_"+a+"_"+b+"_"+z,compact===full.survives);
    comparison.push({seed,compact,full});
    if(compact)survivors.push(seed);
  }
  check("complete four-cell comparator",comparison.length===6859&&survivors.length===78);
  const projectionStats=[];
  for(const max of [15,17]){
    const rows=[],edges={};
    for(let a=3;a<=max;a+=2)for(let b=0;b<=18;b+=2)if(a<=b+3)for(let z=0;z<=18;z++){
      const seed=[a,b,18,z],full=fullSurvival(seed),compact=compactSurvival(8,seed);
      rows.push({seed,compact,full});if(!full.survives)edges[full.rejection_edge]=(edges[full.rejection_edge]||0)+1;
    }
    check("preliminary odd/even projection "+max,rows.length===(max===15?931:988)&&rows.every(x=>!x.compact&&!x.full.survives));
    projectionStats.push({maximum_first:max,count:rows.length,rejection_edges:edges,rows});
  }
  const boundaries=Array.from({length:23},(_,u)=>{const W=word(u),L=[inlet(u)];for(let j=0;j<8;j++)L[j+1]=Math.floor((W[j]+L[j])/10);return{phase:u,word:W,low:L,crop:frames[u%76].targetLeft.length};});
  return{schema:"p196.e8-phase-seven-nine-entry.finite-result.v1",status:"PASS_COMPUTATIONAL_ONLY_UNCOMPILED",
   check_count:checks.length,failed:0,checks,scalar,scalar_scope_counterexamples:scalarScopeCounterexamples,
   entries,eligible_entry_count:entries.filter(x=>x.eligible).length,rejection_edges:rejections,
   full_model_comparison:comparison,local_survivor_count:survivors.length,local_survivors:survivors,
   preliminary_projections:projectionStats,boundaries,memoized_compact_states:memo.size,
   qualification:"Finite arithmetic and exact literal-frame comparison only. No Lean execution, existence, returning-cap realization, or kernel admission is inferred."};
})
