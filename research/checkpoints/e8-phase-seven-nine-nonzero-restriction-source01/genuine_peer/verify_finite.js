function verifyNonzeroFinite(input,bodies,G){
  const checks=[];function check(name,pass,details){checks.push({name,pass:!!pass,...(details?{details}:{})});if(!pass)throw Error(name);}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pin(role){const p=input.roles[role],t=bodies[p.git_blob];check("complete input "+role,typeof t==="string"&&same(G.textPin(t),p));return t;}
  const source=pin("source"),fin=JSON.parse(pin("finiteInput")),parts=JSON.parse(pin("partsManifest"));
  const pieceText=input.finite_parts.map((p,i)=>{const t=bodies[p.git_blob];check("full finite part "+i,typeof t==="string"&&same(G.textPin(t),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes}));return t;}).join("");
  check("complete reconstructed finite identity",same(G.textPin(pieceText),input.finite_whole));
  const saved=JSON.parse(pieceText);
  const sf=Object.fromEntries(fin.source_files.map(r=>[r.role,r]));
  for(const r of fin.source_files)check("finite source equality "+r.role,same(G.textPin(r.text),r.pin)&&r.text===bodies[r.pin.git_blob]);
  const literal=sf.physical_frames.text;
  const block=literal.slice(literal.indexOf("def frames : List Frame := ["));
  const frameLines=block.slice(0,block.indexOf("\n]")).split("\n").filter(l=>/^\s*\{\s*lowIn\s*:=/.test(l));
  const frames=frameLines.map(l=>{const o={};for(const m of l.matchAll(/([A-Za-z0-9]+)\s*:=\s*(\[[^\]]*\]|true|false|\d+)/g))o[m[1]]=JSON.parse(m[2]);return o;});
  check("exact full physical frame list",frames.length===76&&frames.every(f=>Array.isArray(f.targetLeft)));
  const bulk=sf.bulk_words.text,rotation=sf.rotation.text;
  const even=JSON.parse(bulk.match(/def eightEven[^:]*:\s*List Nat\s*:=\s*(\[[^\]]*\])/)[1]);
  const odd=JSON.parse(bulk.match(/def eightOdd[^:]*:\s*List Nat\s*:=\s*(\[[^\]]*\])/)[1]);
  const im=rotation.match(/def lowIn[\s\S]*?then\s*(\[[^\]]*\])\s*else\s*(\[[^\]]*\])/);
  const il=[JSON.parse(im[1]),JSON.parse(im[2])];
  check("literal eight-cell words and inlet lists",even.length===8&&odd.length===8&&il.every(a=>a.length===8));
  check("actual rotation formula",rotation.includes("(10*phase t/76)%8")&&rotation.includes("t%304"));
  function word(t){const p=t%304,s=Math.floor(10*p/76)%8,a=p%2?odd:even;return a.slice(s).concat(a.slice(0,s));}
  function incoming(t){const p=t%304,s=Math.floor(10*p/76)%8;return il[p%2][s];}
  function ports(q,left,right){const l=[left],h=Array(q.length+1);h[q.length]=right;for(let i=0;i<q.length;i++)l.push(Math.floor((q[i]+l[i])/10));for(let i=q.length-1;i>=0;i--)h[i]=Math.floor((q[i]+h[i+1])/10);return{l,h};}
  const attachments=[];
  for(let u=6;u<=23;u++){const w=word(u),p=ports(w,incoming(u),0),f=frames[u%76];attachments.push({phase:u,word:w,low8:p.l[8],targetLeft:f.targetLeft});}
  for(let u=8;u<=14;u++){const a=attachments[u-6];check("early literal attachment "+u,a.low8===u%2&&a.targetLeft.length===0&&a.word[7]===(u%2?10:0));}
  for(let u=16;u<=21;u++){const a=attachments[u-6];check("late literal attachment "+u,a.low8===1-u%2&&a.targetLeft.length===0&&a.word[7]===(u%2?7:16));}
  check("crop15 actual two fixed target cells",attachments[15-6].low8===1&&word(15)[7]===10&&frames[15].targetLeft.length===1&&word(16)[6]===0&&word(16)[7]===16);
  check("crop22 actual boundary",attachments[22-6].low8===1&&word(22)[7]===16&&frames[22].targetLeft.length===1&&word(23)[7]===12);
  check("phase6 and phase7 actual inlet8",attachments[0].low8===1&&attachments[1].low8===0);
  function absoluteAdvance(t,a,right){
    const q=word(t).concat(a),next=word(t+1),{l,h}=ports(q,incoming(t),right),shift=frames[t%76].targetLeft.length,out=[];
    for(let j=1;j<q.length;j++){const v=(q[j]+l[j])%10+(t%2?(q[j]+h[j+1])%10:(q[j-1]+h[j])%10),dst=j-shift;
      if(dst>=0&&dst<8&&v!==next[dst])return null;if(dst>=8)out[dst-8]=v;}
    return out;
  }
  function independentHistory(seed){
    let rows=[seed],earliest=null;
    for(let u=8;u<=22;u++){const next=new Map();for(const row of rows)for(const bit of [0,1]){const out=absoluteAdvance(u,row,bit);if(out)next.set(out.join(","),out);}
      rows=[...next.values()];if(!rows.length){earliest=u;break;}}
    return{survives:rows.length>0,rejection_edge:earliest,rows:rows.sort((a,b)=>a.join(",").localeCompare(b.join(",")))};
  }
  const memo=new Map();
  function leanSpecification(t,q){
    const key=t+"|"+q.join(",");if(memo.has(key))return memo.get(key);
    const left=t<=15?t%2:1-t%2,bulk=t<=15?0:16;
    let answer=false;
    for(const tail of [0,1]){
      const {l,h}=ports(q,left,tail);
      if(t===22){if((q[0]+1)%10+(16+h[0])%10===12)answer=true;continue;}
      if(t===15){if(h[0]!==0||(q[0]+1)%10+(q[0]+h[1])%10!==16)continue;}
      else if(t%2&&h[0]!== (t<15?0:1))continue;
      const out=q.map((v,i)=>(v+l[i])%10+(t%2?(v+h[i+1])%10:((i?q[i-1]:bulk)+h[i])%10));
      if(leanSpecification(t+1,t===15?out.slice(1):out))answer=true;
    }
    memo.set(key,answer);return answer;
  }
  const gap=[];
  for(let v=0;v<19;v++)for(let u=0;u<19;u++)for(let r=0;r<2;r++){
    const p=Math.floor((u+r)/10),y=v%10+Math.floor((v+p)/10),m=(u+Math.floor(v/10))%10+(v+p)%10;
    check("new even6 bound "+v+"/"+u+"/"+r,m<=y+10);gap.push({v,u,r,p,y,m});
  }
  const inlets=[];for(const l of [0,1])for(const r of [0,1]){const value=(9+l)%10+(9+r)%10;check("odd7 zero implies both inlets1 "+l+"/"+r,value!==0||(l===1&&r===1));inlets.push({l,r,value});}
  const results=[],survivors=[],raw=[],rejections={};let eligible=0;
  const byTuple=new Map(saved.profile_cases.map(x=>[[x.y,x.m,x.r,x.z].join(","),x]));
  for(let y=1;y<=9;y++)for(let m=0;m<19;m++)for(let r=0;r<2;r++)for(let z=0;z<19;z++){
    const e=Math.floor((y+1)/10),h=Math.floor((m+r)/10),seed=[(y+1)%10+(y+h)%10,(m+e)%10+(m+r)%10,(9+1)%10+(9+r)%10,z],
      ok=y+h<=9&&Math.floor((m+e)/10)===1&&m<=y+10,old=byTuple.get([y,m,r,z].join(","));
    raw.push({y,m,r,z,e,h,seed,eligible:ok});
    if(!old||old.eligible!==ok||!same(seed,old.seed))throw Error("raw profile binding "+[y,m,r,z]);
    if(!ok)continue;eligible++;
    const full=independentHistory(seed),compact=leanSpecification(8,seed);
    const expectedRows=old.full.rows?[...old.full.rows].sort((a,b)=>a.join(",").localeCompare(b.join(","))):[];
    const pass=full.survives===compact&&full.survives===old.full.survives&&
      (full.survives?same(full.rows,expectedRows):full.rejection_edge===old.full.rejection_edge)&&
      (!full.survives||(y===6&&m===12&&r===0&&z>=9));
    check("independent whole-frame profile "+y+"/"+m+"/"+r+"/"+z,pass);
    results.push({y,m,r,z,seed,...full,compact});
    if(full.survives)survivors.push({y,m,r,z,seed});else rejections[full.rejection_edge]=(rejections[full.rejection_edge]||0)+1;
  }
  check("exact raw domain",raw.length===6498&&byTuple.size===6498);
  check("exact eligible domain",eligible===1691);
  check("exact ten surviving projected prefixes",survivors.length===10&&same(survivors,saved.survivors));
  check("zero-output branch excluded",results.filter(x=>x.seed[2]===0).every(x=>!x.survives));
  check("all gap records independently reproduced",saved.upper_gap.length===722&&gap.every((x,i)=>["v","u","r","p","y","m"].every(k=>x[k]===saved.upper_gap[i][k])));
  check("Lean Fin domains and ordinary kernel decision",source.includes("∀ v u : Fin 19, ∀ r : Fin 2,")&&source.includes("m≤y+10 := by decide")&&Array.from({length:9},(_,i)=>"private theorem profile_"+(i+1)+" :").every(s=>source.includes(s))&&!/\bnative_decide\b|\bsorry\b|\badmit\b/.test(source));
  return{schema:"p196.phase7-nine-nonzero.genuine-finite-checks.v1",status:"PASS_INDEPENDENT_BOUNDED_ARITHMETIC_UNCOMPILED",passed:checks.length,failed:0,checks,source:input.roles.source,input_scope:input.scope,attachments,scalar_gap_case_count:gap.length,inlet_cases:inlets,raw_profile_cases:raw.length,eligible_profile_cases:eligible,profiles:results,survivors,rejection_edges:rejections,qualifications:["Full-width trace attachment is inspected separately against accepted suppliers.","Each binary tail branch overapproximates an actual scan; no local branch is promoted to a complete returning history.","The exploratory through38 result is reproduced separately from the author evaluator, not required by either Lean endpoint.","No Lean compiler, checker, runtime, original request or theorem admission occurred."]};
}
