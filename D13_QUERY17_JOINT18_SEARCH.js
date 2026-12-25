function query17JointEighteenSharedStencilSearch(){
"use strict";
const started=Date.now(),limits={max_ms:45000,max_nodes:2400,max_tuple_tests:120000000},observed=[{"offset":10,"phase":2,"A":[8,8,4],"L":[0,0,0],"H":[0,0,0]},{"offset":11,"phase":3,"A":[16,12,6],"L":[1,0,1],"H":[1,1,0]},{"offset":12,"phase":4,"A":[14,5,14],"L":[0,1,0],"H":[1,0,1]},{"offset":13,"phase":5,"A":[10,10,9],"L":[1,1,1],"H":[1,1,1]},{"offset":14,"phase":0,"A":[2,2,0],"L":[0,0,0],"H":[0,0,0]},{"offset":15,"phase":1,"A":[4,2,0],"L":[0,0,0],"H":[0,0,0]},{"offset":16,"phase":2,"A":[8,4,0],"L":[0,0,0],"H":[0,0,0]},{"offset":17,"phase":3,"A":[12,4,7],"L":[0,0,1],"H":[1,0,0]},{"offset":0,"phase":4,"A":[5,9,15],"L":[1,1,0],"H":[0,0,1]},{"offset":1,"phase":5,"A":[15,5,5],"L":[0,0,1],"H":[1,0,0]},{"offset":2,"phase":0,"A":[11,11,11],"L":[1,1,0],"H":[1,1,1]},{"offset":3,"phase":1,"A":[4,4,4],"L":[0,0,0],"H":[0,0,0]},{"offset":4,"phase":2,"A":[8,8,8],"L":[0,0,0],"H":[0,0,0]},{"offset":5,"phase":3,"A":[16,16,16],"L":[1,1,1],"H":[1,1,1]},{"offset":6,"phase":4,"A":[14,14,14],"L":[1,1,0],"H":[1,1,1]},{"offset":7,"phase":5,"A":[10,10,10],"L":[1,1,1],"H":[1,1,1]},{"offset":8,"phase":0,"A":[2,2,2],"L":[0,0,0],"H":[0,0,0]},{"offset":9,"phase":1,"A":[4,4,2],"L":[0,0,0],"H":[0,0,0]}],vars=[],ids={},initial=[],constraints=[],nodes=[],dom=[];
function variable(kind,i,d,max){const key=kind+"_"+i+"_"+d;ids[key]=vars.length;vars.push({kind,i,d,max});dom.push((1<<(max+1))-1);initial.push({reason:kind==="A"&&i===17?"even_output_mod_bound":"Rules.bounds",max});}
function id(k,i,d){const n=ids[k+"_"+i+"_"+d];if(n===undefined)throw Error("missing variable");return n;}
for(let i=0;i<=16;i++){for(let d=1;d<=10;d++)variable("A",i,d,18);for(let d=1;d<=9;d++)variable("L",i,d,1);for(let d=0;d<=9;d++)variable("H",i,d,1);}for(let d=1;d<=9;d++)variable("A",17,d,18);
for(let i=0;i<18;i++){if(observed[i].phase%2!==i%2)throw Error("saved even-start parity");for(let d=1;d<=3;d++){const v=id("A",i,d),x=observed[i].A[d-1];dom[v]=1<<x;initial[v]={reason:"saved_joint_coefficient",value:x};}}for(let i=0;i<17;i++)for(let d=1;d<=3;d++)for(const kind of ["L","H"]){const v=id(kind,i,d),x=observed[i][kind][d-1];dom[v]=1<<x;initial[v]={reason:"saved_joint_source_port",value:x};}
const tables={low:[],high:[],even:[],odd:[]};for(let a=0;a<=18;a++)for(let k=0;k<=1;k++){tables.low.push([a,k,Math.floor((a+k)/10)]);tables.high.push([a,k,Math.floor((a+k)/10)]);for(let h=0;h<=1;h++){tables.odd.push([a,k,h,(a+k)%10+(a+h)%10]);for(let n=0;n<=18;n++)tables.even.push([a,k,n,h,(a+k)%10+(n+h)%10]);}}
function add(type,i,d,vs){constraints.push({type,i,d,vars:vs});}
for(let i=0;i<=16;i++){for(let d=1;d<=8;d++)add("low",i,d,[id("A",i,d+1),id("L",i,d+1),id("L",i,d)]);for(let d=1;d<=9;d++){add("high",i,d,[id("A",i,d),id("H",i,d-1),id("H",i,d)]);if(i%2===0)add("even",i,d,[id("A",i,d),id("L",i,d),id("A",i,d+1),id("H",i,d),id("A",i+1,d)]);else add("odd",i,d,[id("A",i,d),id("L",i,d),id("H",i,d-1),id("A",i+1,d)]);}}
const incidence=vars.map(()=>[]);constraints.forEach((c,j)=>c.vars.forEach(v=>incidence[v].push(j)));let scans=0,tupleTests=0,reductions=0,cutoff=null,witness=null;
function bounded(){if(Date.now()-started>limits.max_ms){cutoff="time";return true;}if(nodes.length>=limits.max_nodes){cutoff="nodes";return true;}if(tupleTests>=limits.max_tuple_tests){cutoff="tuple_tests";return true;}return false;}
function values(mask){const a=[];for(let x=0;x<=18;x++)if(mask&(1<<x))a.push(x);return a;}
function propagate(ds,node){
 const queue=constraints.map((_,i)=>i),queued=constraints.map(()=>true);
 for(let at=0;at<queue.length;at++){
  if(bounded())return "BOUND";const j=queue[at],c=constraints[j];queued[j]=false;scans++;
  const before=c.vars.map(v=>ds[v]),support=c.vars.map(()=>0);
  for(const row of tables[c.type]){tupleTests++;if(row.every((x,k)=>(before[k]&(1<<x))!==0))row.forEach((x,k)=>support[k]|=1<<x);}
  for(let k=0;k<c.vars.length;k++){const v=c.vars[k],next=ds[v]&support[k];if(next!==ds[v]){reductions++;node.reductions++;if(node.id===0)node.trace.push({constraint:j,variable:v,before:ds[v],after:next,premises:before});ds[v]=next;if(!next){node.empty={constraint:j,variable:v,before};return "UNSAT";}for(const n of incidence[v])if(!queued[n]){queued[n]=true;queue.push(n);}}}
 }
 return "AC";
}
function visit(ds,parent,decision){
 if(bounded())return {status:"BOUND",node:null};const node={id:nodes.length,parent,decision,reductions:0,children:[]};if(node.id===0)node.trace=[];nodes.push(node);
 const p=propagate(ds,node);if(node.id===0)node.domains=ds.slice();if(p!=="AC"){node.status=p;return {status:p,node:node.id};}
 let selected=-1,best=100000;
 for(let v=0;v<ds.length;v++){const count=values(ds[v]).length;if(count>1&&incidence[v].length){const score=count*100-incidence[v].length*3+(vars[v].kind==="A"?0:1)+vars[v].d;if(score<best){best=score;selected=v;}}}
 if(selected<0){witness=ds.map(mask=>values(mask)[0]);for(let j=0;j<constraints.length;j++){const c=constraints[j],row=c.vars.map(v=>witness[v]);if(!tables[c.type].some(t=>t.every((x,k)=>x===row[k])))throw Error("witness invalid at"+j);}node.status="SAT";return {status:"SAT",node:node.id};}
 node.split={variable:selected,values:values(ds[selected])};
 for(const value of node.split.values){const next=ds.slice();next[selected]=1<<value;const child=visit(next,node.id,{variable:selected,value});node.children.push(child);if(child.status!=="UNSAT"){node.status=child.status;return {status:child.status,node:node.id};}}
 node.status="UNSAT";return {status:"UNSAT",node:node.id};
}
const outcome=visit(dom.slice(),null,null);return{schema:"p196-query17-joint-eighteen-shared-stencil-search-v1",status:outcome.status==="UNSAT"?"UNSAT_FINITE_SEARCH_PENDING_LEAN":outcome.status==="SAT"?"FINITE_STENCIL_SAT_COMPUTATIONAL_ONLY":"INCOMPLETE_BOUND",observed,required_laws:{source_rows:17,last_source_row:16,source_coefficient_bound:18,source_port_bound:1,low_depth:[1,8],high_depth:[1,9],even_update_depth:[1,9],odd_update_depth:[1,9],terminal_row:17,terminal_ports_free:true,observed_depths:{X:1,Z:2,W:3}},vars,initial,constraints,nodes,witness,cutoff,counts:{variables:vars.length,constraints:constraints.length,nodes:nodes.length,reductions,scans,tuple_tests:tupleTests},resources:{elapsed_ms:Date.now()-started,limits},scope:"One shared finite nonperiodic eighteen-row joint X/Z/W stencil; A row17 bound follows from final even update. Same local recurrence orientation as accepted Rules, extended source range0..16 and update depth1..9. No hidden periodicity. Computational evidence only, no physical realization or P196 conclusion.",old_queries_repeated:0,hidden_period_assumed:false,lean_verified:false,physical_realization_claimed:false};
}