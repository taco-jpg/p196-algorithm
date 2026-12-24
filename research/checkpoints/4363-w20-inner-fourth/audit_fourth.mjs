import fs from "node:fs";
import crypto from "node:crypto";
import assert from "node:assert/strict";
import {computeFourth} from "./compute_fourth.mjs";
const sha=x=>crypto.createHash("sha256").update(x).digest("hex");
const read=p=>fs.readFileSync(new URL(p,import.meta.url));
const pins={"ThirdFinite.lean.txt":"7b511c797b9fb2baa11b8ad4165ca52ea23bfebc5a6409abc2d8e21b43e1ec02","FourthRelation.lean.txt":"e6ce6c5857f1fcb6b11c0224853815fe18eea8f00d9c96f01f1907e802c9c6c1","Spec.lean.txt":"5acaf55a5f369a594c7594851a02f483745dbf44b42d623e5e60b36f582c2424"};
for(const[p,h]of Object.entries(pins))assert.equal(sha(read(p)),h,p);
const text=read("ThirdFinite.lean.txt").toString();
const ts=JSON.parse(text.slice(text.indexOf(":=",text.indexOf("def thirdStages"))+2,text.indexOf("def thirdDomain")).trim());
const initial=ts[4].map(r=>r.flatMap(a=>Array.from({length:19},(_,y)=>19*a+y)));
const S=[8,16,14,10,2,4],sc=t=>S[t%6],carry=t=>Number(sc(t)>=10);
function norm(xs,c){const ds=[];for(const q of xs){ds.push((q+c)%10);c=Math.floor((q+c)/10);}return ds;}
const sig=(target,w)=>[target,w.b,w.v??-1,w.d??-1].join(",");
const controls={classification:"exhaustive local software controls; not a Lean proof or physical cap witness",phases:12,input_triples:12*6859,witnesses:0,accepted:0,rejected:0,by_phase:[]};
function audit(t,src,actual){
 const[y,z,x]=[src%19,Math.floor(src/19)%19,Math.floor(src/361)],expected=new Set(),c=carry(t);
 const p=controls.by_phase[t]??(controls.by_phase[t]={phase:t,witnesses:0,accepted:0,rejected:0});
 function check(word,inlet,w){
  controls.witnesses++;p.witnesses++;
  const low=norm(word,inlet),high=norm([...word].reverse(),c).reverse();
  assert.equal(Math.floor((sc(t)+c)/10),c);
  let out,accept;
  if(t%2===1){accept=low[3]+high[3]===sc((t+1)%240);out=[low[0]+high[0],low[1]+high[1],low[2]+high[2]];}
  else if(t%4===0){assert.equal(2*high[3],sc((t+1)%240));accept=true;out=[low[1]+high[0],low[2]+high[1],low[3]+high[2]];}
  else{accept=low[4]+high[3]===sc((t+1)%240);out=[low[1]+high[0],low[2]+high[1],low[3]+high[2]];}
  if(accept){controls.accepted++;p.accepted++;expected.add(sig(361*out[2]+19*out[1]+out[0],w));}
  else{controls.rejected++;p.rejected++;}
 }
 if(t%4===2){for(let v=0;v<=18;v++)for(let d=0;d<=1;d++)check([v,y,z,x,sc(t)],d,{b:Math.floor((v+d)/10),v,d});}
 else for(let b=0;b<=1;b++)check([y,z,x,sc(t)],b,{b});
 const got=new Set();for(const[target,ws]of actual)for(const w of ws)got.add(sig(target,w));
 assert.deepEqual([...got].sort(),[...expected].sort(),"phase="+t+",source="+src);
}
const g=computeFourth(initial,audit);
assert.equal(controls.witnesses,905388);
assert.deepEqual(g.totalCounts,[2698,1605,884,641,578,573,566,562,561]);
assert.equal(g.edges.reduce((n,e)=>n+e.length,0),4357);
assert.equal(g.finalEdges.reduce((n,e)=>n+e.length,0),970);
g.classification="computed necessary relaxation; Lean certificates pending";
g.provenance={sourcebase:"e89197caefb9cf582d85de68a9eca6712e29a28f",relation_commit:"3be2c37eadcd69588bb2e05b433e1a5a8b748ac4",source_pins:pins,original_compute_sha256:sha(read("compute_fourth_original.js")),audited_compute_sha256:sha(read("compute_fourth.mjs")),controls_source_sha256:sha(read("audit_fourth.mjs")),lean_source_sha256:sha(read("FourthFinite.lean"))};
g.initialPairDomains=ts[4];
g.removedPairs=ts[4].map((r,p)=>r.filter(a=>!g.finalPairs[p].includes(a)));
g.removedPairDetails=g.removedPairs.flatMap((r,phase)=>r.map(code=>({phase,code,z:code%19,x:Math.floor(code/19)})));
g.projectedPairCounts=g.finalPairs.map(r=>r.length);
assert.equal(g.removedPairDetails.length,12);
assert.equal(g.projectedPairCounts.reduce((a,b)=>a+b,0),130);
g.finalYContains9=g.finalY.map(r=>r.includes(9));assert(g.finalYContains9.every(Boolean));
g.penultDomainsUnchanged=g.finalX.every((r,p)=>JSON.stringify(r)===JSON.stringify([...new Set(ts[4][p].map(a=>Math.floor(a/19)))].sort((a,b)=>a-b)));
assert(g.penultDomainsUnchanged);
const cx=[4,12,5,10,2,4,8,12,5,10,2,2],cz=[2,6,14,9,0,2,4,6,13,9,0,1];
const rows=g.stages.at(-1).map((r,p)=>r.filter(a=>Math.floor(a/19)===19*cx[p]+cz[p]));
let cycle=null;
for(const start of rows[0]){
 let paths=new Map([[start,[start]]]);
 for(let p=0;p<12&&paths.size;p++){
  const targets=new Set(p===11?[start]:rows[p+1]),next=new Map();
  for(const[a,b]of g.finalEdges[p])if(paths.has(a)&&targets.has(b)&&!next.has(b))next.set(b,[...paths.get(a),b]);
  paths=next;
 }
 if(paths.has(start)){cycle=paths.get(start);break;}
}
g.oldNonscalarPairCycleLift={classification:"relaxed graph only; no physical cap claim",exists:cycle!==null,codes:cycle,y:cycle?.slice(0,12).map(a=>a%19)??null};
const write=(p,x)=>fs.writeFileSync(new URL(p,import.meta.url),JSON.stringify(x,null,2)+"\n");
write("fourth-graph.json",g);
write("fourth-formula-controls.json",{...controls,provenance:g.provenance});
write("fourth-projected-pairs.json",{code:"19*x+z",triple_code:"361*x+19*z+y",classification:g.classification,final_pairs:g.finalPairs,removed_pairs:g.removedPairs,removed_pair_details:g.removedPairDetails,counts:g.projectedPairCounts,provenance:g.provenance});
console.log(JSON.stringify({totalCounts:g.totalCounts,phaseCounts:g.roundCounts.at(-1),pairCounts:g.projectedPairCounts,removedPairs:g.removedPairDetails,controls,relaxedCycle:g.oldNonscalarPairCycleLift,leanSHA256:g.provenance.lean_source_sha256}));
