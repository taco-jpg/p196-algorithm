function auditFixedCertificate(src,base,recipe,report){
  const checks=[], ck=(name,pass,detail={})=>checks.push({name,pass:!!pass,detail});
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  function blocks(t){const ms=[...t.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|def|abbrev|instance|structure)\s+([A-Za-z0-9_']+)/gm)];return new Map(ms.map((m,i)=>[m[1],t.slice(m.index,ms[i+1]?.index??t.length)]));}
  const ds=blocks(src), bs=blocks(base), N=523*30*481*9*11*3;
  function arr(t){const p=t.indexOf(":="),b=t.indexOf("[",p);let z=0;for(let i=b;i<t.length;i++){if(t[i]==="[")z++;if(t[i]==="]"&&!--z)return JSON.parse(t.slice(b,i+1));}throw Error("Array parse");}
  const tables={};for(const [local,k,n]of [["safe","safe3",523],["guard","guard30",30],["image","image481",481]]){
    const rows=arr(bs.get(local+"Rows")),masks=arr(bs.get(local+"Masks"));tables[local]={rows,masks};
    ck("Literal "+local+" rows",eq(rows,recipe.tables[k].table)&&rows.length===n&&rows.every(r=>r.length===19&&r.every(x=>Number.isInteger(x)&&x>=0&&x<n)));
    ck("Literal "+local+" masks",eq(masks,recipe.tables[k].masks)&&masks.length===n&&masks.every(x=>Number.isInteger(x)&&x>=0&&x<2048));
  }
  function baseStep(z,x){let c=z%3;z=Math.floor(z/3);let e=z%11;z=Math.floor(z/11);let m=z%9;z=Math.floor(z/9);let i=z%481;z=Math.floor(z/481);let g=z%30;let s=Math.floor(z/30);
    s=tables.safe.rows[s][x];g=tables.guard.rows[g][x];i=tables.image.rows[i][x];m=(m+x)%9;e=(10*e+x)%11;c=c===0?(x===9?0:x<9?1:2):c;return(((((s*30+g)*481+i)*9+m)*11+e)*3+c);
  }
  const edges=[...ds.get("baseEdges").matchAll(/\((\d+), (\d+), (\d+)\)/g)].map(m=>m.slice(1).map(Number));ck("154 literal base edges",edges.length===154);
  const edgeIndex=new Map();edges.forEach(([s,x,t],j)=>{ck("Base edge "+j,s<N&&t<N&&x<=18&&baseStep(s,x)===t);edgeIndex.set(s+","+x,j);const d=ds.get("base_"+j)||"";ck("Base proof binding "+j,d.includes(`A.step (idx ${s}) ${x} = idx ${t}`)&&d.includes(`h (${s}, ${x}, ${t}) (by decide)`)&&/^private theorem/.test(d));});
  const bproof=ds.get("concrete_base_facts");ck("Complete base case split",(bproof.match(/\brfl\b/g)||[]).length===154&&bproof.includes("all_goals decide +kernel")&&bproof.includes("BaseFacts FixedDepthTwoBase.observer"));
  const physical=new Map(), physicalIndex=new Map(recipe.tables.image481.physical.map((p,i)=>[JSON.stringify(p),i]));
  for(const [name,t]of ds){if(!/^physical\d+$/.test(name))continue;const nums=[...t.matchAll(/⟨(\d+), by decide⟩/g)].map(m=>+m[1]),id=+name.slice(8),p=[nums[0],nums[1],nums[2],t.includes("none")?-1:nums[3],/\btrue⟩/.test(t)?1:0];physical.set(id,p);ck("Physical literal "+id,eq(p,recipe.tables.image481.physical[id]));}
  function live(p,o){const [g,l,h,d,started]=p,out=[];for(let q=0;q<=18;q++)for(let b=0;b<=1;b++){
    const valid=(started!==0||q>0)&&Math.floor((q+b)/10)===h;
    const target=[g,Math.floor((q+l)/10),b,g===0?-1:(q+b)%10,1];
    const emit=g===0?(q+l)%10+(q+b)%10:(q+l)%10+Math.max(d,0);
    if(valid&&emit===o){const id=physicalIndex.get(JSON.stringify(target));if(id===undefined)throw Error("Physical target");out.push(["L",q,id]);}
  }
  for(const c of [null,...Array.from({length:10},(_,i)=>2*i)]){
    const valid=(started===1||(c??0)>0)&&(c===null?l===h:c<=18&&c%2===0&&Math.floor((c+l)/10)===h);
    if(valid&&g!==0&&c!==null&&(c+l)%10+Math.max(d,0)===o)out.push(["D",c/2]);
  }return out;}
  const liveRows=new Map();let finiteCases=0;
  for(const[name,t]of ds){const h=name.match(/^live_(\d+)_(\d+)$/);if(!h)continue;const p=+h[1],o=+h[2],rhs=t.match(/=\s*(\[[\s\S]*?\])\s*:= by\s+rfl/)?.[1];if(!rhs)throw Error("Live syntax "+name);
    const nodes=[...rhs.matchAll(/\.live \(M.step a (\d+)\) physical(\d+)|\.done a \(some ⟨(\d+), by decide⟩\)/g)].map(m=>m[1]!==undefined?["L",+m[1],+m[2]]:["D",+m[3]]);
    const leftover=rhs.replace(/\.live \(M.step a \d+\) physical\d+|\.done a \(some ⟨\d+, by decide⟩\)/g,"").replace(/[\s,\[\]]/g,"");
    ck("Original live update "+name,leftover===""&&eq(nodes,live(physical.get(p),o)),{inputHighCases:38,centerCases:11});
    ck("Literal live proof "+name,t.includes(`stepNode A M (.live a physical${p}) ${o}`)&&/ := by\s+rfl/.test(t));
    liveRows.set(p+","+o,nodes);finiteCases+=49;
  }
  ck("Exactly106 live rows /5194 assignments",liveRows.size===106&&finiteCases===5194);
  function parseLayers(name,child){const layers=new Map();for(const m of ds.get(name).matchAll(/^  \| (\d+) => (\[[^\n]*\])$/gm)){
    const re=child?/\.echo \(idx (\d+)\)|\.live \(child A (\d+)\) physical(\d+)|\.done \(child A (\d+)\) \(some ⟨(\d+), by decide⟩\)/g:/\.echo \(idx (\d+)\)|\.live \(idx (\d+)\) physical(\d+)|\.done \(idx (\d+)\) \(some ⟨(\d+), by decide⟩\)/g;
    const ns=[...m[2].matchAll(re)].map(x=>x[1]!==undefined?["E",+x[1]]:x[2]!==undefined?["L",+x[2],+x[3]]:["D",+x[4],+x[5]]);
    ck(name+" parse "+m[1],m[2].replace(re,"").replace(/[\s,\[\]]/g,"")==="");layers.set(+m[1],ns);
  }return layers;}
  const one=parseLayers("savedLayerOne",false),two=parseLayers("savedLayerTwo",true),norm=x=>[...new Set(x.map(y=>JSON.stringify(y)))].sort();
  ck("Saved layer counts",one.size===29&&two.size===26);
  for(const[d,ls]of [[1,one],[2,two]])for(const[i,ns]of ls){const r=report.concrete_weighted_banks[d][i];const expected=[["E",r.base],...r.pairs.map(([p,a])=>["L",a,p]),...r.extras.map(([a,c])=>["D",a,c-1])];ck("Original full saved bank "+d+"/"+i,eq(norm(ns),norm(expected)));}
  const oneTransitions=new Map(),twoTransitions=new Map();for(const[name,t]of ds){let m=name.match(/^(one|two)_(\d+)_(\d+)$/);if(!m)continue;const d=m[1]==="one"?1:2,s=+m[2],o=+m[3],hm=d===1?t.match(/LayerStep A A \(savedLayerOne (\d+)\) (\d+) \(savedLayerOne (\d+)\)/):t.match(/LayerStep A \(observer A A\) \(savedLayerTwo A (\d+)\) (\d+)\s*\(savedLayerTwo A (\d+)\)/);if(!hm)throw Error("Layer header "+name);const target=+hm[3];ck("Layer header "+name,+hm[1]===s&&+hm[2]===o);
    (d===1?oneTransitions:twoTransitions).set(s+","+o,{source:s,input:o,target,body:t,name});
  }
  ck("30 child /27 outer transitions",oneTransitions.size===30&&twoTransitions.size===27);
  for(const tr of oneTransitions.values()){const ns=[], needed=new Set(),bp=new Set();for(const n of one.get(tr.source)){
    if(n[0]==="E"){ns.push(["E",baseStep(n[1],tr.input)]);bp.add(edgeIndex.get(n[1]+","+tr.input));}
    if(n[0]==="L"){needed.add("live_"+n[2]+"_"+tr.input);for(const z of live(physical.get(n[2]),tr.input)){if(z[0]==="L"){ns.push(["L",baseStep(n[1],z[1]),z[2]]);bp.add(edgeIndex.get(n[1]+","+z[1]));}else ns.push(["D",n[1],z[1]]);}}
  }ck("Complete child update "+tr.name,eq(norm(ns),norm(one.get(tr.target))));ck("All child proof rewrites "+tr.name,[...needed].every(n=>tr.body.includes(n))&&[...bp].every(n=>n!==undefined&&tr.body.includes("base_"+n+" A h")));
  const cb=ds.get("child_"+tr.source+"_"+tr.input)||"";ck("Symbolic child transition "+tr.name,cb.includes(`(observer A A).step (child A ${tr.source}) ${tr.input} = child A ${tr.target}`)&&cb.includes(`(child_decoded A ${tr.source}) (${tr.name} A h)`)&&cb.includes(`(savedLayerOne ${tr.target})`));}
  for(const tr of twoTransitions.values()){const ns=[], needed=new Set(),cp=new Set(),bp=new Set();for(const n of two.get(tr.source)){
    if(n[0]==="E"){ns.push(["E",baseStep(n[1],tr.input)]);bp.add(edgeIndex.get(n[1]+","+tr.input));}
    if(n[0]==="L"){needed.add("live_"+n[2]+"_"+tr.input);for(const z of live(physical.get(n[2]),tr.input)){if(z[0]==="L"){const child=oneTransitions.get(n[1]+","+z[1]);if(!child)throw Error("Missing SAME child");cp.add("child_"+n[1]+"_"+z[1]);ns.push(["L",child.target,z[2]]);}else ns.push(["D",n[1],z[1]]);}}
  }ck("Complete outer update "+tr.name,eq(norm(ns),norm(two.get(tr.target))));ck("All outer proof rewrites "+tr.name,[...needed].every(n=>tr.body.includes(n))&&[...cp].every(n=>tr.body.includes(n+" A h"))&&[...bp].every(n=>n!==undefined&&tr.body.includes("base_"+n+" A h")));}
  const paths=[["firstInput","pipehjhA",7],["firstAlias","peliljhA",7],["secondInput","qrbfkcclA",18],["secondAlias","ksesajnkA",18]];
  for(const[name,w,expected]of paths){const t=ds.get("certificate_"+name),moves=[...t.matchAll(/LayerRun.cons \(two_(\d+)_(\d+) A h\)/g)].map(m=>[+m[1],+m[2]]);const digits=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97);let state=0,ok=moves.length===digits.length;
    moves.forEach(([s,d],i)=>{ok&&=s===state&&d===digits[i];const tr=twoTransitions.get(s+","+d);ok&&=!!tr;state=tr?.target;});ck("Exact literal certificate "+name,ok&&state===expected&&t.includes(`(LayerRun.nil (savedLayerTwo A ${expected}))`));
  }
  ck("Four closed public collisions",["first_counted_collision","second_counted_collision","first_signature_collision","second_signature_collision"].every(n=>ds.get(n)&&!ds.get(n).includes("(h : BaseFacts")));
  ck("Final concrete factorization hypotheses",["no_safe_counted_observer_factor","no_safe_counted_signature_factor"].every(n=>ds.get(n).includes("hSeed : Q seed")&&ds.get(n).includes("hClosed : OriginalClosed Q")&&ds.get(n).includes("hSafe : OriginalSafe Q")&&ds.get(n).includes("hFactor : FactorsThrough Q")&&ds.get(n).includes("two_switches_impossible Q hSeed hClosed hSafe")));
  ck("No trusted proof escape",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(src.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms .*$/gm,"")));
  return {checks,finiteCases,counts:{base:edges.length,physical:liveRows.size,child:oneTransitions.size,outer:twoTransitions.size,oneLayers:one.size,twoLayers:two.size},rowDescriptors:{edges,physical:[...physical],oneTransitions:[...oneTransitions.values()].map(({body,...x})=>x),twoTransitions:[...twoTransitions.values()].map(({body,...x})=>x)},scope:"Fixed saved rows only; no new words, layers, census inputs, native process, or global bank closure."};
}