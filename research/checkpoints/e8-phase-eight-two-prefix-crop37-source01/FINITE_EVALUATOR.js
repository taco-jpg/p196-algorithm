(function verifyFinite(input,pinText){
 const checks=[],check=(name,ok,details={})=>{checks.push({name,pass:!!ok,...details});if(!ok)throw Error(name);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const f of input.source_files){check("full source identity "+f.role,same(pinText(f.text),f.pin));}
 check("current Lean source identity",same(pinText(input.lean.text),input.lean.pin));
 const rows=(name,size)=>{const re=new RegExp("private def "+name+" : List (?:Triple|Pair) :=\\s*\\[([\\s\\S]*?)\\]"),m=input.lean.text.match(re);check("physical Lean table "+name,!!m);return[...m[1].matchAll(/\((\d+(?:,\d+)+)\)/g)].map(x=>{const a=x[1].split(",").map(Number);check("table arity "+name+" "+x.index,a.length===size);return a;});};
 check("triple table equals Lean",same(rows("tripleFrontier",3),input.block.triples));
 check("pair table equals Lean",same(rows("pairFrontier",2),input.block.pairs));
 check("only two selected seeds",same(input.block.seeds,[[14,4,9,10],[3,13,9,14]]));
 const M=(function model(input){const check=(name,ok)=>{if(!ok)throw Error(name);};  const files=Object.fromEntries(input.source_files.map(x=>[x.role,x]));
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
return {frames,word,inlet,fullStep};})(input),B=(function evaluateBlocks(input){
 const records=[],check=(name,ok,details={})=>{records.push({name,pass:!!ok,...details});if(!ok)throw Error(name);};
 const triples=input.triples,pairs=input.pairs,mem=(a,rs)=>rs.some(r=>JSON.stringify(a)===JSON.stringify(r));
 function scans(q,l,t){const H=Array(q.length+1).fill(0),L=Array(q.length+1).fill(0);H[q.length]=t;L[0]=l;for(let j=q.length-1;j>=0;j--)H[j]=Math.floor((q[j]+H[j+1])/10);for(let j=0;j<q.length;j++)L[j+1]=Math.floor((q[j]+L[j])/10);return{H,L};}
 function next(q,u,b,l,t){const{H,L}=scans(q,l,t);return q.map((x,j)=>(x+L[j])%10+(u%2===0?((j===0?b:q[j-1])+H[j])%10:(x+H[j+1])%10));}
 const memo=new Map(),calls=[];
 function early(n,u,q){const k="E:"+n+":"+u+":"+q.join(",");if(memo.has(k))return memo.get(k);let ok=true;
   for(let t=0;t<=1;t++){const{H}=scans(q,u%2,t);const guard=n===0?(H[0]===0&&(q[0]+1)%10+(q[0]+H[1])%10===16):(u%2===0||H[0]===0);
     const z=next(q,u,0,u%2,t);const hold=!guard||(n===0?mem(z.slice(1),triples):early(n-1,u+1,z));calls.push({block:"early",n,u,q,t,guard,next:z,holds:hold});ok=ok&&hold;}
   memo.set(k,ok);return ok;}
 function middle(n,u,q){const k="M:"+n+":"+u+":"+q.join(",");if(memo.has(k))return memo.get(k);let ok=true;
   for(let t=0;t<=1;t++){const{H}=scans(q,1-u%2,t),guard=n===0?((q[0]+1)%10+(16+H[0])%10===12):(u%2===0||H[0]===1);
     const z=next(q,u,16,1-u%2,t),hold=!guard||(n===0?mem(z.slice(1),pairs):middle(n-1,u+1,z));calls.push({block:"middle",n,u,q,t,guard,next:z,holds:hold});ok=ok&&hold;}
   memo.set(k,ok);return ok;}
 function pair(n,u,q){const k="P:"+n+":"+u+":"+q.join(",");if(memo.has(k))return memo.get(k);let ok=true;
   for(let t=0;t<=1;t++){const{H}=scans(q,u%2,t),guard=n===0?(q[0]%10+(5+H[0])%10===13):(u%2===0||H[0]===1);
     const z=next(q,u,5,u%2,t),hold=!guard||(n===0?(z[1]>=8&&z[1]<=10):pair(n-1,u+1,z));calls.push({block:"pair",n,u,q,t,guard,next:z,holds:hold});ok=ok&&hold;}
   memo.set(k,ok);return ok;}
 for(const seed of input.seeds)check("selected early block "+seed.join("_"),early(7,8,seed));
 for(const q of triples)check("middle block "+q.join("_"),middle(6,16,q));
 for(const q of pairs)check("pair block "+q.join("_"),pair(7,23,q));
 for(const c of calls)check("all local branch "+c.block+":"+c.u+":"+c.q.join("_")+":"+c.t,c.holds);
 const scalar=[];
 for(let x=0;x<=10;x++)for(let t=0;t<=1;t++){const z=(x+1)%10+(x+t)%10,a=x<8||Math.floor((x+t)/10)!==1||z<=2,b=x<8||z!==3;check("odd bound "+x+"_"+t,a);check("crop37 "+x+"_"+t,b);scalar.push({x,t,z,odd_bound:a,crop37:b});}
 for(let y=0;y<=2;y++)for(let t=0;t<=1;t++){const z=y%10+(8+Math.floor((y+t)/10))%10;check("even bound "+y+"_"+t,z>=8&&z<=10);scalar.push({y,t,z,even_bound:true});}
 return{schema:"p196.e8-phase-eight-two-prefix-crop37.blocks.v1",status:"PASS_COMPUTATIONAL_ONLY",check_count:records.length,failed:0,checks:records,seeds:input.seeds,triples,pairs,calls,scalar,new_full_seed_enumeration:false};
})(input.block);
 check("all factored block checks",B.failed===0&&B.check_count===1903);
 for(const c of B.calls){const q=M.fullStep(c.q,c.u,c.t),expected=[15,22,30].includes(c.u)?c.next.slice(1):c.next;
  check("complete-frame compact branch "+c.block+":"+c.u+":"+c.q.join("_")+":"+c.t,c.guard?same(q,expected):q===null);}
 const selected=[];
 for(const seed of input.block.seeds){let states=[seed],layers=[{phase:8,rows:states}],counts=[];
  for(let u=8;u<=37;u++){const next=new Map(),edges=[];
   for(const row of states)for(let t=0;t<=1;t++){const q=M.fullStep(row,u,t);edges.push({row,tail:t,next:q});if(q)next.set(q.join(","),q);}
   counts.push({edge:u,before:states.length,after:next.size});states=[...next.values()];layers.push({phase:u+1,rows:states,edges});}
  check("selected prefix fails at37 "+seed.join("_"),layers.at(-1).rows.length===0&&layers.at(-2).rows.length===3);
  const old=input.saved_observations.find(x=>same(x.seed,seed));check("saved earlier count agreement "+seed.join("_"),!!old&&same(old.counts,counts));
  check("exact shared phase23 pair set "+seed.join("_"),same(layers.find(x=>x.phase===23).rows,input.block.pairs));
  check("phase31 head interval "+seed.join("_"),same(layers.find(x=>x.phase===31).rows,[[8],[9],[10]]));
  selected.push({seed,layers,counts});}
 const merged=[...new Map(selected.flatMap(x=>x.layers.find(q=>q.phase===16).rows).map(r=>[r.join(","),r])).values()];
 check("exact phase16 union28",merged.length===28&&same(merged,input.block.triples));
 check("true actual crop schedule",[15,22,30,37].every(u=>M.frames[u].targetLeft.length===1));
 check("target bulk30 and37",M.word(31)[7]===13&&M.word(38)[7]===3);
 check("no fixed-width assumption",input.scope.minimum_width===4&&input.scope.exact_width===null);
 return{schema:"p196.e8-phase-eight-two-prefix-crop37.finite-full-result.v1",status:"PASS_COMPUTATIONAL_ONLY_UNCOMPILED",check_count:checks.length,failed:0,checks,block_checks:B,selected,old_full_seed_tables_repeated:false,compiler_executed:false,opaque_or_original_reads:false,qualification:"Two already selected failing prefixes only. Full literal-frame transitions and compact factored certificates agree. No returning realization, compiler acceptance or kernel theorem is inferred."};
})
