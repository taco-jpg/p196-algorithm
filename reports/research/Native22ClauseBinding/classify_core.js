"use strict";
/* Structural preparation only. Lean checks all generated rule conditions
   and the exact whole-CNF relabel equality; this program is not trusted. */
function classifyCore(variableData, clauseData) {
 const N=22, eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const req=(h,m)=>{if(!h)throw Error(m);};
 const bound=(n,b)=>Number.isSafeInteger(n)&&0<=n&&n<b;
 function nativeIndex(s) {
  if(eq(s,["INIT"]))return 0;
  req(Array.isArray(s)&&s.length===4,"native shape");
  const [g,c,e,p]=s;
  req(bound(g,2)&&bound(c,2)&&bound(e,2)&&(g===0?p===0:bound(p,10)),"native bounds");
  return 1+22*c+11*e+(g===0?0:p+1);
 }
 function atom(k) {
  switch(k[0]) {
   case"d":req(bound(k[1],N)&&bound(k[2],19)&&bound(k[3],N),"d bounds");return k;
   case"e":req(bound(k[1],N)&&bound(k[2],11),"e bounds");return k;
   case"s":req(Array.isArray(k[1])&&k[1].every(q=>bound(q,19))&&bound(k[2],N),"s bounds");return k;
   case"accept":{const [xs,c]=k[1];req(Array.isArray(xs)&&xs.every(q=>bound(q,19))&&(c===null||bound(c,10)),"accept bounds");return["accept",xs,c===null?0:c+1];}
   case"canonical_safety_raw":req(bound(k[1],N)&&bound(k[2],4),"monitor bounds");return["monitor",k[1],k[2]];
   case"Rc":req(bound(k[1],N)&&bound(k[2],N),"Rc bounds");return["rc",nativeIndex(k[3]),k[1],k[2]];
   case"X":req(bound(k[1],N)&&bound(k[2],N)&&bound(k[4],19),"X bounds");return["x",nativeIndex(k[3]),k[4],k[1],k[2]];
   default:throw Error("unknown atom "+JSON.stringify(k));
  }
 }
 const map=new Map();
 for(const v of variableData.variables) {
  req(!map.has(v.original_id)&&v.original_id>0,"invalid original ID");
  map.set(v.original_id,atom(v.key));
 }
 function raw(i){const j=i-1,k=j%11;return[k===0?0:1,Math.floor(j/22),Math.floor((j%22)/11),k===0?0:k-1];}
 function stepsFrom(g,c,e,p,a) {
  const out=[];
  for(const h of [0,1])if(Math.floor((a+h)/10)===e) {
   const cp=Math.floor((a+c)/10),hi=(a+h)%10,lo=(a+c)%10;
   out.push([g===0?1+22*cp+11*h:2+22*cp+11*h+hi,g===0?lo+hi:lo+p]);
  }return out;
 }
 function steps(i,a){return i===0?(a===0?[]:[...stepsFrom(0,0,0,0,a),...stepsFrom(1,0,1,1,a)]):stepsFrom(...raw(i),a);}
 function finishFrom(g,c,e,p,z) {
  if(z===0)return c===e?[[null,g===0?0:p+1]]:[];
  const sm=2*(z-1)+c;if(Math.floor(sm/10)!==e)return[];
  return g===0?[[null,sm%10+1]]:[[sm%10+p,0]];
 }
 function finishes(i,z){return i===0?(z===0||z===1?[]:[...finishFrom(0,0,0,0,z),...finishFrom(1,0,1,1,z)]):finishFrom(...raw(i),z);}
 const mstep=(m,q)=>m===0?(q<=9?1:q===11?2:3):m===1?(q<=9?1:3):m===2?(q===0||q===11?2:3):3;
 const allowed=(m,q)=>bound(q,19)&&(m!==0||q>0);
 const bad=(m,z)=>(m!==0||z>1)&&((m<=1&&(z===0||2*(z-1)<=9))||(m===2&&(z===0||z===1)));
 const facts={positive:[],negative:[],implications:[],required:[],forbidden:[]},rules=[],census={};

 for(const c of clauseData.clauses) {
  const ls=c.literals.map(l=>{req(Number.isSafeInteger(l)&&l!==0&&map.has(Math.abs(l)),"invalid literal");return[map.get(Math.abs(l)),l>0];});
  const sig=ls.map(([a,p])=>(p?"+":"-")+a[0]).join(","),as=ls.map(l=>l[0]);
  const [a,b,d,e]=as, need=(h,m)=>req(h,"clause "+c.original_id+": "+m);let r;
  if(as.length===N&&ls.every(([v,p])=>p&&v[0]==="d")) {
   need(as.every((v,i)=>eq(v,["d",a[1],a[2],i])),"dTotal");
   r=["dTotal",a[1],a[2]];
  }else if(sig==="-d,-d") {
   need(a[1]===b[1]&&a[2]===b[2]&&a[3]!==b[3],"dDistinct");
   r=["dDistinct",a[1],a[2],a[3],b[3]];
  }else if(as.length===N&&ls.every(([v,p])=>p&&v[0]==="s")) {
   need(as.every((v,i)=>eq(v,["s",a[1],i])),"sTotal");r=["sTotal",a[1]];
  }else if(sig==="-s,-s") {
   need(eq(a[1],b[1])&&a[2]!==b[2],"sDistinct");r=["sDistinct",a[1],a[2],b[2]];
  }else if(sig==="+s") {
   facts.required.push([a[1],a[2]]);r=["sRequired",a[1],a[2]];
  }else if(sig==="-s") {
   facts.forbidden.push([a[1],a[2]]);r=["sForbidden",a[1],a[2]];
  }else if(sig==="-s,-d,+s") {
   need(a[2]===b[1]&&eq(d,["s",[...a[1],b[2]],b[3]]),"sTransition");r=["sTransition",a[1],b[2],a[2],b[3]];
  }else if(sig==="-s,-accept,+e"||sig==="-s,+accept,-e") {
   need(eq(a[1],b[1])&&eq(d,["e",a[2],b[2]]),"accept link");r=[sig==="-s,-accept,+e"?"acceptForward":"acceptBackward",[b[1],b[2]],a[2]];
  }else if(sig==="+accept") {
   facts.positive.push([a[1],a[2]]);r=["positive",[a[1],a[2]]];
  }else if(sig==="-accept") {
   facts.negative.push([a[1],a[2]]);r=["negative",[a[1],a[2]]];
  }else if(sig==="-accept,+accept") {
   facts.implications.push([[a[1],a[2]],[b[1],b[2]]]);r=["implication",[a[1],a[2]],[b[1],b[2]]];
  }else if(sig==="+monitor") {
   need(eq(a,["monitor",0,0]),"monitor initial");r=["monitorInitial",0];
  }else if(sig==="-monitor,-d,+monitor") {
   need(a[1]===b[1]&&allowed(a[2],b[2])&&eq(d,["monitor",b[3],mstep(a[2],b[2])]),"monitor transition");
   r=["monitorTransition",a[1],b[3],a[2],b[2]];
  }else if(sig==="-monitor,-e") {
   need(a[1]===b[1]&&bad(a[2],b[2]),"monitor terminal");r=["monitorTerminal",a[1],a[2],b[2]];
  }else if(sig==="+rc") {
   need(eq(a,["rc",0,0,0]),"closure initial");r=["closureInitial",0,0];
  }else if(sig==="-rc,-d,+x") {
   need(a[2]===b[1]&&eq(d,["x",a[1],b[2],b[3],a[3]])&&steps(a[1],b[2]).length>0,"closure input");
   r=["closureInput",a[1],b[2],a[2],a[3],b[3]];
  }else if(sig==="-x,-d,+rc") {
   need(a[4]===b[1]&&d[2]===a[3]&&d[3]===b[3]&&steps(a[1],a[2]).some(r=>eq(r,[d[1],b[2]])),"closure edge");
   r=["closureEdge",a[1],d[1],a[2],b[2],a[3],a[4],b[3]];
  }else if(sig==="-rc,-e,+e") {
   need(a[2]===b[1]&&a[3]===d[1]&&finishes(a[1],b[2]).some(r=>eq(r,[null,d[2]])),"closure short");
   r=["closureShort",a[1],b[2],d[2],a[2],a[3]];
  }else if(sig==="-rc,-e,-d,+e") {
   need(a[2]===b[1]&&a[3]===d[1]&&e[1]===d[3]&&finishes(a[1],b[2]).some(r=>eq(r,[d[2],e[2]])),"closure long");
   r=["closureLong",a[1],b[2],e[2],d[2],a[2],a[3],d[3]];
  }else throw Error("unclassified "+c.original_id+" "+sig);
  census[r[0]]=(census[r[0]]??0)+1;
  rules.push({original_id:c.original_id,compact_id:c.compact_id,source_family:c.source_family,rule:r});
 }
 req(rules.length===19462,"core count changed");req(map.size===12063,"variable count changed");
 return{schema:"p196-selected22-rule-classification-v1",status:"STRUCTURALLY_CLASSIFIED_LEAN_CHECK_PENDING",
 query_sha256:clauseData.query_sha256,state_count:N,dimacs_zero_based:true,
 variables:[...map].sort((a,b)=>a[0]-b[0]).map(([id,a])=>({id:id-1,atom:a})),rules,facts,census,
 solver_calls:0,trajectory_probes:0,lean_verified:false,p196_status:"UNRESOLVED"};
}
if(typeof module!=="undefined")module.exports={classifyCore};
