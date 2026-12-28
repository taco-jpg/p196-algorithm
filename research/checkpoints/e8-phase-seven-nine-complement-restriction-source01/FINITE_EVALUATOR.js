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

  const profile_cases=[],survivors=[],rejection_edges={};
  for(let y=1;y<=9;y++)for(let m=0;m<=9;m++)for(let z=0;z<=18;z++){
    const e=Math.floor((y+1)/10),h=Math.floor((m+1)/10),seed=[(y+1)%10+(y+h)%10,(m+e)%10+(m+1)%10,9,z],eligible=y+h<=9&&m+e<=9,item={y,m,z,e,h,seed,eligible};
    if(eligible){
      const full=fullSurvival(seed),compact=compactSurvival(8,seed);Object.assign(item,{full,compact});
      check("frame/compact "+y+"_"+m+"_"+z,full.survives===compact);
      check("profile "+y+"_"+m+"_"+z,!full.survives||(y===1&&m===6&&z>=10));
      if(full.survives)survivors.push({y,m,z,seed});else rejection_edges[full.rejection_edge]=(rejection_edges[full.rejection_edge]||0)+1;
    }profile_cases.push(item);
  }
  check("1710 complementary assignments",profile_cases.length===1710);
  check("1691 eligible assignments",profile_cases.filter(x=>x.eligible).length===1691);
  check("nine survivors",survivors.length===9&&survivors.every(x=>x.y===1&&x.m===6&&x.z>=10));
  const next_column=[];
  for(let x=0;x<=18;x++)for(let t=0;t<=1;t++){
    const z=x%10+(x+t)%10,eligible=Math.floor((x+t)/10)===1&&z>=10,holds=!eligible||(x>=15&&z<=17&&z===2*(x-10)+t);
    check("next-column "+x+"_"+t,holds);next_column.push({x,t,z,eligible,holds});
  }
  const frame7=frames[7];
  check("terminal high0",frame7.highIn===0);
  check("exact terminal paddings",JSON.stringify([frame7.lowHead0,frame7.lowHead1,frame7.highRight0,frame7.highRight1,frame7.targetRight])===JSON.stringify([[5],[6],[5],[5],[]]));
  check("low1 width4 output11",frame7.lowHead1[0]+frame7.highRight1[0]===11);

function fullTo38(seed){let states=new Map([[seed.join(","),{row:seed,path:[]}]]),counts=[];for(let u=8;u<=38;u++){const next=new Map();for(const st of states.values())for(let t=0;t<=1;t++){const q=fullStep(st.row,u,t);if(q&&!next.has(q.join(",")))next.set(q.join(","),{row:q,path:st.path.concat({phase:u,row:st.row,tail:t,next:q})});}counts.push({edge:u,before:states.size,after:next.size});if(!next.size)return{survives:false,rejection_edge:u,counts};states=next;}return{survives:true,states:[...states.values()],counts};}

  const projected_long=survivors.map(x=>({seed:x.seed,result:fullTo38(x.seed)}));
  check("eight longer projected histories",projected_long.filter(x=>x.result.survives).length===8);
  let targets=new Map();for(const u of[5,14])for(const x of[4,13]){const row=[0,10,u,x];targets.set(row.join(","),row);}
  const backward=[];
  for(let phase=5;phase>=0;phase--){
    const next=new Map(),edges=[];
    for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)for(let c=0;c<=18;c++)for(let d=0;d<=18;d++)for(let t=0;t<=1;t++){
      const row=[a,b,c,d],q=fullStep(row,phase,t);
      if(q&&targets.has(q.join(","))){next.set(row.join(","),row);edges.push({row,tail:t,next:q});}
    }
    backward.push({phase,input_targets:[...targets.values()],preimages:[...next.values()],edges,checked_assignments:2*19**4});targets=next;
  }
  check("five backward projected initial prefixes",targets.size===5);
  const early_refinement=[];
  for(let v=3;v<=18;v++)for(let u=0;u<=18;u++)for(let r=0;r<=1;r++){
    const p=Math.floor((u+r)/10),y=v%10+Math.floor((v+p)/10),m=(u+Math.floor(v/10))%10+(v+p)%10,eligible=y===1&&m===6,holds=!eligible||(v===10&&(u===5||u===14));
    if(eligible)early_refinement.push({v,u,r,p,y,m,holds});check("early refinement "+v+"_"+u+"_"+r,holds);
  }
  return{schema:"p196.e8-phase-seven-nine-complement.finite-result.v1",status:"PASS_COMPUTATIONAL_ONLY_UNCOMPILED",check_count:checks.length,failed:0,checks,profile_cases,eligible_profile_count:1691,survivors,rejection_edges,next_column,
    terminal_width4:{frame:frame7,low1_last_cell9_exit:1,next_output:11,low1_width_exclusion:false,complementary_high1_width_exclusion:true},projected_long,backward,early_refinement,
    qualification:"Only low0/high1 is enumerated. No old eighteen or nonzero branch table is repeated. Survivors are projected necessary conditions, not complete returning histories. Lean endpoints use phase22 and the actual next column; through38/backward results are computational context only."};
})
