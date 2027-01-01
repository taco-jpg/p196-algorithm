function runCarryRefinedPhysicalCheck(tables, weightedFactory, carry, config, knownWords) {
"use strict";
const P=tables.image481, stateLimit=config.observerStateLimit, nodeCap=config.physicalNodeLimit, safeCap=config.safetyNodeLimit;
const W=weightedFactory(tables,2,stateLimit,config.transitionCacheLimit);
const checks=[];
function check(name,ok){checks.push({name,ok:!!ok});if(!ok)throw Error("CHECK_FAILED:"+name);}
function cstep(s,x){return carry.table[s][x<9?0:x===9?1:2];}
function valid(w){return w.length===1?w.charCodeAt(0)>66:w.charCodeAt(0)>97;}
function bad(w){let a=w.charCodeAt(w.length-1)<=70,b=w[0]==="l"&&w.charCodeAt(w.length-1)<=66;for(const c of w.slice(0,-1)){a&&=c<="j";b&&=c==="l"||c==="a";}return a||b;}
function next(w){
 const pairs=[...w.slice(0,-1)].map(c=>c.charCodeAt(0)-97),slot=w.charCodeAt(w.length-1)-65;
 const q=pairs.concat(slot?[2*(slot-1)]:[],[...pairs].reverse()),ds=[];let c=0;
 for(const x of q){const n=x+c;ds.push(n%10);c=Math.floor(n/10);}if(c)ds.push(c);
 let out="";for(let i=0;i<Math.floor(ds.length/2);i++)out+=String.fromCharCode(97+ds[i]+ds[ds.length-1-i]);
 return out+String.fromCharCode(ds.length%2?66+ds[Math.floor(ds.length/2)]:65);
}
function run(w){let a=0,b=0;for(const c of w.slice(0,-1)){const x=c.charCodeAt(0)-97;a=W.step(2,a,x);b=cstep(b,x);}return {state:a,carry:b,slot:w.charCodeAt(w.length-1)-65};}
function key(a,b,z){return (a*8+b)*11+z;}
function cell(w){const r=run(w);return key(r.state,r.carry,r.slot);}
function coreId(v){const[g,l,h,d,st]=v;return ((g*2+l)*2+h)*10+(g?d:0)+80*(1-st);}
const coreIds=P.physical.map(coreId), idSet=new Set(coreIds);
for(let i=0;i<P.physical.length;i++){
 const[g,l,h,d,st]=P.physical[i],moves=[],ends=[];
 for(let x=st?0:1;x<19;x++)for(let u=0;u<2;u++)if(Math.floor((x+u)/10)===h){
  const dst=[g,Math.floor((x+l)/10),u,g?(x+u)%10:-1,1];
  moves.push([x,coreId(dst),(x+l)%10+(g?d:(x+u)%10)].join("/"));
 }
 if(l===h&&st)ends.push([0,-1,g?d+1:0].join("/"));
 for(let v=st?0:1;v<10;v++)if(Math.floor((2*v+l)/10)===h){
  const digit=(2*v+l)%10;ends.push([v+1,g?d+digit:-1,g?0:digit+1].join("/"));
 }
 const actualMoves=P.arcs[i].map(e=>[e.input,coreIds[e.target],e.output].join("/")).sort();
 const actualEnds=P.ends[i].map(e=>[e.inputCenter===null?0:e.inputCenter/2+1,e.extra===null?-1:e.extra,e.center===null?0:e.center/2+1].join("/")).sort();
 check("physical_arcs_"+i,JSON.stringify(moves.sort())===JSON.stringify(actualMoves));
 check("physical_ends_"+i,JSON.stringify(ends.sort())===JSON.stringify(actualEnds));
}
check("physical_starts",coreIds[0]===80&&coreIds[1]===131);
check("physical_distinct",idSet.size===P.physical.length);
const cells=new Map(),edges=[],edgeKeys=new Set(),outgoing=new Map(),badByCell=new Map(),forced=new Map(),front=[];
let head=0,contradiction=null;
function putCell(k,w){if(!cells.has(k))cells.set(k,{word:w,count:w.length-1});}
function force(k,via){if(!forced.has(k)){forced.set(k,via);front.push(k);}}
function addBad(k,w){putCell(k,w);if(!badByCell.has(k))badByCell.set(k,w);}
function addEdge(w,v,origin){
 check("literal_physical_"+edges.length,valid(w)&&next(w)===v);
 const a=cell(w),b=cell(v),ek=a+"/"+b;
 putCell(a,w);putCell(b,v);
 if(bad(w))addBad(a,w);if(bad(v))addBad(b,v);
 if(edgeKeys.has(ek))return;
 edgeKeys.add(ek);
 const index=edges.length;edges.push({input:w,output:v,inputCount:w.length-1,outputCount:v.length-1,from:a,to:b,origin});
 if(!outgoing.has(a))outgoing.set(a,[]);outgoing.get(a).push(index);
 if(forced.has(a))force(b,{edge:index});
}
function propagate(){
 while(head<front.length&&!contradiction){
  const k=front[head++];if(badByCell.has(k)){contradiction={cell:k,bad:badByCell.get(k)};break;}
  for(const i of outgoing.get(k)||[])force(edges[i].to,{edge:i});
 }
}
const initial=cell("hK");putCell(initial,"hK");force(initial,{seed:true});
for(const w of [...new Set(knownWords)]){check("known_valid_"+w,valid(w));addEdge(w,next(w),"preserved_literal");}
propagate();
let physicalComplete=false,safetyComplete=false,physicalStop=null,safetyStop=null;
const nodes=[],seen=new Map();let physicalExpanded=0,terminalRows=0,physicalMoves=0;
function push(a,b,c,d,p,parent,x,y,depth){
 const k=(((a*8+b)*stateLimit*8+(c*8+d))*P.physical.length+p);
 if(seen.has(k))return;
 if(nodes.length>=nodeCap)throw Error("PHYSICAL_NODE_LIMIT");
 seen.set(k,nodes.length);nodes.push({a,b,c,d,p,parent,x,y,depth});
}
function nodeWord(i,side,z,extra){
 let s="";for(let n=i;nodes[n].parent>=0;n=nodes[n].parent)s+=String.fromCharCode(97+nodes[n][side]);s=[...s].reverse().join("");
 if(extra!==null)s+=String.fromCharCode(97+extra);
 return s+String.fromCharCode(65+z);
}
try{
 push(0,0,0,0,0,-1,0,0,0);push(0,0,0,0,1,-1,0,0,0);
 for(let i=0;i<nodes.length&&!contradiction;i++){
  const n=nodes[i];
  for(const e of P.ends[n.p]){
   terminalRows++;
   const z=e.inputCenter===null?0:e.inputCenter/2+1,y=e.center===null?0:e.center/2+1;
   const w=nodeWord(i,"x",z,null),v=nodeWord(i,"y",y,e.extra);
   addEdge(w,v,"original_physical_product");
  }
  propagate();if(contradiction)break;
  for(const e of P.arcs[n.p]){
   physicalMoves++;
   const a=W.step(2,n.a,e.input),b=cstep(n.b,e.input),c=W.step(2,n.c,e.output),d=cstep(n.d,e.output);
   push(a,b,c,d,e.target,i,e.input,e.output,n.depth+1);
  }
  physicalExpanded=i+1;
 }
 physicalComplete=!contradiction&&physicalExpanded===nodes.length;
}catch(e){physicalStop=String(e.message||e);}
const safeNodes=[{a:0,b:0,m:0,parent:-1,x:0}],safeSeen=new Set(["0/0/0"]);let safetyExpanded=0,safetyMoves=0;
function safeWord(i,z){let s="";for(let n=i;safeNodes[n].parent>=0;n=safeNodes[n].parent)s+=String.fromCharCode(97+safeNodes[n].x);return [...s].reverse().join("")+String.fromCharCode(65+z);}
try{
 for(let i=0;i<safeNodes.length&&!contradiction;i++){
  const n=safeNodes[i],mask=n.m===0?60:n.m===1?63:3;
  for(let z=0;z<11;z++)if((mask>>z)&1){const w=safeWord(i,z);check("unsafe_monitor_"+i+"_"+z,valid(w)&&bad(w));addBad(key(n.a,n.b,z),w);}
  for(let x=n.m===0?1:0;x<19;x++){
   const m=n.m===0?(x<=9?1:x===11?2:3):n.m===1?(x<=9?1:3):(x===0||x===11?2:3);
   if(m>=3)continue;
   const a=W.step(2,n.a,x),b=cstep(n.b,x),k=a+"/"+b+"/"+m;safetyMoves++;
   if(!safeSeen.has(k)){if(safeNodes.length>=safeCap)throw Error("SAFETY_NODE_LIMIT");safeSeen.add(k);safeNodes.push({a,b,m,parent:i,x});}
  }
  safetyExpanded=i+1;
 }
 safetyComplete=!contradiction&&safetyExpanded===safeNodes.length;
}catch(e){safetyStop=String(e.message||e);}
for(const k of forced.keys())if(badByCell.has(k)){contradiction={cell:k,bad:badByCell.get(k)};break;}
function certificate(){
 if(!contradiction)return null;
 const path=[];let k=contradiction.cell;
 while(!forced.get(k)?.seed){const i=forced.get(k)?.edge;if(i===undefined)throw Error("missing forced predecessor");path.push(edges[i]);k=edges[i].from;}
 path.reverse();let word="hK",counted=true;
 for(const e of path){check("conflict_same_full_cell_"+e.input,cell(word)===cell(e.input));counted&&=word.length===e.input.length;word=e.output;}
 check("conflict_bad_cell",cell(word)===cell(contradiction.bad));counted&&=word.length===contradiction.bad.length;
 return {start:"hK",path,bad:contradiction.bad,counted,qualification:counted?"same-exact-count computational conflict":"uncounted closed-safe obstruction only"};
}
const witness=certificate();
const status=witness?"REFUTED":physicalComplete&&safetyComplete?"EXACT_COMPLETION":"INCOMPLETE";
return {schema:"P196_CARRY8_REFINED_S2_ORIGINAL_PHYSICAL_CHECK_V1",status,scope:"All-width original physical product and independent Bad monitor; limits are node/state limits, not a pair-count census.",config,checks,metrics:{observerStates:W.banks.map(b=>b.length),physicalNodes:nodes.length,physicalExpanded,terminalRows,physicalMoves,safetyNodes:safeNodes.length,safetyExpanded,safetyMoves,edges:edges.length,cells:cells.size,forcedCells:forced.size,badCells:badByCell.size,maxPhysicalRepresentativePairs:nodes.reduce((m,n)=>Math.max(m,n.depth),0)},completion:{physicalComplete,safetyComplete,physicalStop,safetyStop},witness,forced:[...forced.keys()].map(k=>({cell:k,...cells.get(k)})),preservedWords:[...new Set(knownWords)],physicalTableChecks:94,qualification:"Pure JS computational result; no Lean/native acceptance. A resource stop is not a positive invariant. The encountered observer states are not asserted globally closed."};
}