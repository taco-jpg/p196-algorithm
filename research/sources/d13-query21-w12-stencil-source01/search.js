function query21TwelveWordObservedInletStencilSearch(){
"use strict";
const started=Date.now(),limits={max_ms:45000,max_nodes:2400,max_tuple_tests:120000000,max_records:60000},word=[17,8,17,8,17,16,14,9,0,0,0,8],vars=[],ids={},initial=[],constraints=[],nodes=[],dom=[];
function variable(kind,i,d,max){const key=kind+"_"+i+"_"+d;ids[key]=vars.length;vars.push({kind,i,d,max});dom.push((1<<(max+1))-1);initial.push({reason:kind==="A"&&i===11?"even_output_mod_bound":"Rules.bounds",max});}
function id(k,i,d){const n=ids[k+"_"+i+"_"+d];if(n===undefined)throw Error("missing variable");return n;}
for(let i=0;i<=10;i++){for(let d=1;d<=7;d++)variable("A",i,d,18);for(let d=1;d<=6;d++)variable("L",i,d,1);for(let d=0;d<=6;d++)variable("H",i,d,1);}for(let d=1;d<=6;d++)variable("A",11,d,18);
for(let i=0;i<12;i++){const v=id("A",i,1),x=word[i];dom[v]=1<<x;initial[v]={reason:"Values",value:x};}const inlets=[0,1,0,0,0,1,0,1,0,0,0];for(let i=0;i<11;i++){const v=id("L",i,1),x=inlets[i];dom[v]=1<<x;initial[v]={reason:"original_query21_w_source_inlet",value:x};}
const tables={low:[],high:[],even:[],odd:[]};for(let a=0;a<=18;a++)for(let k=0;k<=1;k++){tables.low.push([a,k,Math.floor((a+k)/10)]);tables.high.push([a,k,Math.floor((a+k)/10)]);for(let h=0;h<=1;h++){tables.odd.push([a,k,h,(a+k)%10+(a+h)%10]);for(let n=0;n<=18;n++)tables.even.push([a,k,n,h,(a+k)%10+(n+h)%10]);}}
function add(type,i,d,vs){constraints.push({type,i,d,vars:vs});}
for(let i=0;i<=10;i++){for(let d=1;d<=5;d++)add("low",i,d,[id("A",i,d+1),id("L",i,d+1),id("L",i,d)]);for(let d=1;d<=6;d++){add("high",i,d,[id("A",i,d),id("H",i,d-1),id("H",i,d)]);if(i%2===0)add("even",i,d,[id("A",i,d),id("L",i,d),id("A",i,d+1),id("H",i,d),id("A",i+1,d)]);else add("odd",i,d,[id("A",i,d),id("L",i,d),id("H",i,d-1),id("A",i+1,d)]);}}
const incidence=vars.map(()=>[]);constraints.forEach((c,j)=>c.vars.forEach(v=>incidence[v].push(j)));let scans=0,tupleTests=0,reductions=0,cutoff=null,witness=null;
function bounded(){if(Date.now()-started>limits.max_ms){cutoff="time";return true;}if(nodes.length>=limits.max_nodes){cutoff="nodes";return true;}if(tupleTests>=limits.max_tuple_tests){cutoff="tuple_tests";return true;}if(reductions>=limits.max_records){cutoff="records";return true;}return false;}
function values(mask){const a=[];for(let x=0;x<=18;x++)if(mask&(1<<x))a.push(x);return a;}
function propagate(ds,node){
 const queue=constraints.map((_,i)=>i),queued=constraints.map(()=>true);
 for(let at=0;at<queue.length;at++){
  if(bounded())return "BOUND";const j=queue[at],c=constraints[j];queued[j]=false;scans++;
  const before=c.vars.map(v=>ds[v]),support=c.vars.map(()=>0);
  for(const row of tables[c.type]){tupleTests++;if(row.every((x,k)=>(before[k]&(1<<x))!==0))row.forEach((x,k)=>support[k]|=1<<x);}
  for(let k=0;k<c.vars.length;k++){const v=c.vars[k],next=ds[v]&support[k];if(next!==ds[v]){reductions++;node.reductions++;node.trace.push({constraint:j,variable:v,before:ds[v],after:next,premises:before});ds[v]=next;if(!next){node.empty={constraint:j,variable:v,before};return "UNSAT";}for(const n of incidence[v])if(!queued[n]){queued[n]=true;queue.push(n);}}}
 }
 return "AC";
}
function visit(ds,parent,decision){
 if(bounded())return {status:"BOUND",node:null};const node={id:nodes.length,parent,decision,reductions:0,children:[],trace:[]};nodes.push(node);
 const p=propagate(ds,node);if(node.id===0)node.domains=ds.slice();if(p!=="AC"){node.status=p;return {status:p,node:node.id};}
 let selected=-1,best=100000;
 for(let v=0;v<ds.length;v++){const count=values(ds[v]).length;if(count>1&&incidence[v].length){const score=count*100-incidence[v].length*3+(vars[v].kind==="A"?0:1)+vars[v].d;if(score<best){best=score;selected=v;}}}
 if(selected<0){witness=ds.map(mask=>values(mask)[0]);for(let j=0;j<constraints.length;j++){const c=constraints[j],row=c.vars.map(v=>witness[v]);if(!tables[c.type].some(t=>t.every((x,k)=>x===row[k])))throw Error("witness invalid at"+j);}node.status="SAT";return {status:"SAT",node:node.id};}
 node.split={variable:selected,values:values(ds[selected])};
 for(const value of node.split.values){const next=ds.slice();next[selected]=1<<value;const child=visit(next,node.id,{variable:selected,value});node.children.push(child);if(child.status!=="UNSAT"){node.status=child.status;return {status:child.status,node:node.id};}}
 node.status="UNSAT";return {status:"UNSAT",node:node.id};
}
const outcome=visit(dom.slice(),null,null);return{schema:"p196-query21-twelve-word-observed-inlet-stencil-search-v1",status:outcome.status==="UNSAT"?"UNSAT_FINITE_SEARCH_PENDING_LEAN":outcome.status==="SAT"?"FINITE_STENCIL_SAT_COMPUTATIONAL_ONLY":"INCOMPLETE_BOUND",observed:{coefficients:word,depth:1,source_inlets:inlets,other_source_ports_free:true},required_laws:{source_rows:11,last_source_row:10,source_coefficient_bound:18,source_port_bound:1,low_depth:[1,5],high_depth:[1,6],even_update_depth:[1,6],odd_update_depth:[1,6],terminal_row:11,terminal_ports_free:true},vars,initial,constraints,nodes,witness,cutoff,counts:{variables:vars.length,constraints:constraints.length,nodes:nodes.length,reductions,recorded_reductions:nodes.reduce((n,x)=>n+x.trace.length,0),scans,tuple_tests:tupleTests},resources:{elapsed_ms:Date.now()-started,limits},scope:"Original EvenSeventeenTwelveLowOneTurn.Rules, SAME A/L/H, all12 saved Query21 w values and11 actual source inlets observed. Other depth inlets and all initial high ports free. Finite nonperiodic stencil only; no physical realization or P196 conclusion.",old_queries_repeated:0,all_node_propagations_recorded:true,hidden_period_assumed:false,lean_verified:false,physical_realization_claimed:false};
}