function testPredecessorPositiveEnteringDelta(oldSource,newSource) {
"use strict";
const ALL=(1n<<40n)-1n,counts={positive_tables:0,positive_options:0,entry_tables:0,unchanged_options:0,unit_gain_options:0,mutation_controls:0,negative_controls:0};
function must(x,m){if(!x)throw Error(m);}
function ids(m){const out=[];let i=0;for(;m;m>>=1n,i++)if(m&1n)out.push(i);return out;}
const cycle={ids,boundaryEdge:()=>true,analyzeCycle:()=>{throw Error("Actual cycle analysis is forbidden in these source-delta controls");}};
const boundary={prepare(g,r){return{phaseCount:g.states.length,sizes:g.states.map(x=>x.length),rootMask:r};},rowStateMask:()=>{throw Error("No row filtering in source-delta controls");}};
function expose(s){
 const a=" return {phaseCount:T,sizes:sizes.slice(),rootMask:roots,filter};";
 must(s.split(a).length===2,"Unique test-only exposure point");
 return new Function("return ("+s.replace(a," return {phaseCount:T,sizes:sizes.slice(),rootMask:roots,filter,_test_edges:edges};")+")")()(cycle,boundary);
}
const oldLib=expose(oldSource),newLib=expose(newSource);
function graph(states){return{states,adjacency:states.map((r,t)=>r.map(()=>((1n<<BigInt(states[(t+1)%states.length].length))-1n)))};}
function prep(lib,g,m,l,p){return lib.prepare(g,m,l,(1n<<BigInt(g.states[0].length))-1n,p);}
function edge(p,t,u,v){return p._test_edges[t][u].find(e=>e.v===v).relation;}
function same(a,b,m){must(a.length===b.length&&a.every((x,i)=>x===b[i]),m);}
{
 const g=graph([[{run:3,defect:5,carry:0}],[{run:1,defect:4,carry:0},{run:1,defect:14,carry:1}]]);
 const n=prep(newLib,g,[0,0],[0,1],[[2,3],[0,0]]);
 for(let u=0;u<2;u++){
  const c=g.states[1][u].carry,r=edge(n,1,u,0);
  counts.positive_tables++;
  for(let id=0;id<40;id++){
   const expect=id===2*(4+10*c)+(1-c)?ALL:0n;
   must(r[id]===expect,"Positive edge must retain its own actual carry in cache and predecessor");
   counts.positive_options++;
  }
 }
}
{
 const g=graph([[{run:19,defect:4,carry:0}],[{run:18,defect:14,carry:1}],
  [{run:19,defect:4,carry:0}],[{run:18,defect:14,carry:1}],
  [{run:19,defect:14,carry:1}],[{run:18,defect:4,carry:0}]]);
 const m=[0,0,0,0,0,0],l=[1,1,0,0,0,1],p=[[3,4],[0,0],[1,2],[0,0],[8,9],[0,0]];
 const n=prep(newLib,g,m,l,p),o=prep(oldLib,g,m,l,p),expected=[17,10,27];
 for(let i=0;i<3;i++){
  const t=2*i,r=edge(n,t,0,0),old=edge(o,t,0,0);
  for(let id=0;id<38;id++){must(r[id]===old[id],"Existing even nonempty predecessor relation changed");counts.unchanged_options++;}
  for(const id of [38,39])must(r[id]===(1n<<BigInt(expected[i])),"Actual phase high pad or next inlet was aliased");
  counts.entry_tables++;
 }
 for(const t of [1,3,5])for(let id=0;id<40;id++){must(edge(n,t,0,0)[id]===ALL,"Synthetic unit gain must retain old relaxation");counts.unit_gain_options++;}
 const before=n._test_edges.map(r=>r.map(es=>es.map(e=>e.relation.slice())));
 p[0][0]=9;p[2][1]=0;l[1]=0;m[0]=1;g.states[0][0].defect=18;g.adjacency[0][0]=0n;
 for(let t=0;t<before.length;t++)for(let u=0;u<before[t].length;u++)for(let e=0;e<before[t][u].length;e++){
  same(n._test_edges[t][u][e].relation,before[t][u][e],"Prepared relation changed through caller mutation");counts.mutation_controls++;
 }
}
for(const c of [0,1]){
 const g=graph([[{run:4,defect:c?2:11,carry:c}],[{run:4,defect:c?11:5,carry:c}]]);
 const n=prep(newLib,g,[1,0],[1,0],[[4,5],[0,0]]),o=prep(oldLib,g,[1,0],[1,0],[[4,5],[0,0]]);
 for(const t of [0,1])for(let id=0;id<40;id++){
  must(edge(n,t,0,0)[id]===edge(o,t,0,0)[id],"Existing moving-even or odd-zero relation changed");
  counts.unchanged_options++;
 }
}
{
 const g=graph([[{run:19,defect:4,carry:0}],[{run:18,defect:14,carry:1}]]),m=[0,0],l=[1,1];
 const holeOuter=Array(2);holeOuter[0]=[3,4];const holeInner=[[3,,],[0,0]];
 const invalid=[undefined,null,[],[[3,4]],[[3,4,5],[0,0]],[[10,4],[0,0]],[[-1,4],[0,0]],[[3.5,4],[0,0]],holeOuter,holeInner,[["3",4],[0,0]]];
 for(const p of invalid){let threw=false;try{prep(newLib,g,m,l,p);}catch(e){threw=true;}must(threw,"Malformed or unbound high-prefix heads accepted");counts.negative_controls++;}
}
return{status:"PASS_PURE_SOURCE_DELTA_CONTROLS",counts,original_graphs_constructed:0,physical_rows_evaluated:0,cycle_analysis_calls:0,production_instances:0,kernel_gate:"Entering still required before activation"};
}
