// Deterministic exact interval-cell exploration of named physical relay families.
// Each edge is checked for the complete parameter interval, not sampled widths.
const {contactEngine}=require("./affine_contact_checker.js");
const data={"P":[1,5,10,12,13,10,3,7,14,11,4,2,3,9,15,7,9,15,11,14,13,13,14,5,5,12,6,15,6,7,11,12,8,4,4,9,16,8,2,10,15,13,12,12,11,12,17,4,5,4,7,2,9],"W":[16,11,14,13,14,1,6,7,6,6,5,3,8,16,10,2,9,14,14,10,6,7,11,12,3,12,6,13,13,4,5,5,4,7,3,9,11,3,9,15,16,14,7,4,11,15,8,5,6,8,13,17],"Wr":[17,13,8,6,5,8,15,11,4,7,14,16,15,9,3,11,9,3,7,4,5,5,4,13,13,6,12,3,12,11,7,6,10,14,14,9,2,10,16,8,3,5,6,6,7,6,1,14,13,14,11,16],"A":[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12],"B":[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8],"C":[8,14,12,12,11,6,9,2,2,5,18,16,8,1,11,18,0,12,13,0,14,0,4,9,4,2,9,13,8,12,13,11,17,6,8,1,10,18,16,10,2,12,12,3,13,11,9,4,18,5,6,10]};
function construct(data){
 const make=(segments,center=null)=>{const runs=[];const put=(q,l)=>{if(runs.length&&runs.at(-1)[0]===q){const k=runs.at(-1)[1];runs.at(-1)[1]=[k[0]+l[0],k[1]+l[1]];}else runs.push([q,l]);};
 for(const seg of segments){if(typeof seg==="number")put(seg,[1n,0n]);else if(seg.kind==="stock")put(seg.q,[BigInt(seg.base),BigInt(seg.slope)]);else for(const q of seg)put(q,[1n,0n]);}return {runs,center};};
 const S=(q,base,slope=1)=>({kind:"stock",q,base,slope});
 return [
 {name:"clean dual birth equal stocks",row:make([S(9,1),4,S(9,1),14,S(9,1)])},
 {name:"neutral relay equal stocks",row:make([data.A,S(9,9),data.B,S(18,5),data.C,S(0,7)])},
 {name:"phase1 high selector equal stocks",row:make([data.P,S(9,5),data.W,S(18,5),data.Wr,10,S(9,5),4])},
 {name:"neutral relay variable terminal stock",row:make([data.A,S(9,9,0),data.B,S(18,5,0),data.C,S(0,7)])}
 ];
}
function explore(E,input,horizon=220,cap=8000){
 const nodes=[{row:input.row,lo:0n,hi:null,depth:0,targets:[]}],index=new Map();
 const key=r=>JSON.stringify([r.center,r.runs.map(([q])=>q)]);
 index.set(key(input.row),[0]);
 let contact=0,closed=0,edges=0,stop=0,unsafe=[],unresolved=[],maxDepth=0;
 const trace=[];
 for(let i=0;i<nodes.length;i++){
   const node=nodes[i];maxDepth=Math.max(maxDepth,node.depth);
   if(node.depth>=horizon||nodes.length>=cap){stop++;if(unresolved.length<4)unresolved.push({i,depth:node.depth,lo:String(node.lo),hi:node.hi===null?null:String(node.hi),runs:node.row.runs.length});continue;}
   const out=E.partition(node.row,node.lo,node.hi);
   contact+=out.length-1;
   for(const e of out){edges++;if(!e.safe){if(unsafe.length<8)unsafe.push({t:node.depth+1,lo:String(e.lo),hi:e.hi===null?null:String(e.hi)});node.targets.push(-1);continue;}
     const k=key(e.row),list=index.get(k)||[];let target=-1;
     for(const j of list){if(E.match(e,nodes[j])!==null){target=j;closed++;if(trace.length<6)trace.push({from:i,to:j,time:node.depth+1,targetDepth:nodes[j].depth,map:Object.fromEntries(Object.entries(E.match(e,nodes[j])).map(([k,v])=>[k,String(v)]))});break;}}
     if(target<0){target=nodes.length;nodes.push({row:e.row,lo:e.lo,hi:e.hi,depth:node.depth+1,targets:[]});list.push(target);index.set(k,list);}
     node.targets.push(target);
   }
 }
 let accepted=false;if(unsafe.length===0&&stop===0){E.verifyGraph(nodes);accepted=true;}
 return {name:input.name,accepted,nodes:nodes.length,edges,contact,closed,unresolvedCount:stop,maxDepth,unsafe,unresolved,trace};
}
console.log(JSON.stringify(construct(data).map(r=>explore(contactEngine(),r)),null,2));
