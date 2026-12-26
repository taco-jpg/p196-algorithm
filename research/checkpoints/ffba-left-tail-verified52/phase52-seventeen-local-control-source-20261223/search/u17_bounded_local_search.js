
function exitCarry(A,c){for(const a of A)c=Math.floor((a+c)/10);return c;}
function digits(A,c){const out=[];for(const a of A){out.push((a+c)%10);c=Math.floor((a+c)/10);}return out;}
const rev=A=>[...A].reverse();
const zip=(A,B)=>A.slice(0,Math.min(A.length,B.length)).map((a,i)=>a+B[i]);
const eq=(A,B)=>JSON.stringify(A)===JSON.stringify(B);
const bounded=A=>A.every(a=>Number.isInteger(a)&&0<=a&&a<=18);
const aligned=(A,l,h)=>zip(digits(A,l),rev(digits(rev(A),h)));
const wordOne=(A,p)=>zip([...digits(A,1),0],[p,...rev(digits(rev(A),0))]);
function residual(A,l,h,p,q){return zip([...digits(A,l),p+exitCarry(A,l)],[q+exitCarry(rev(A),h),...rev(digits(rev(A),h))]);}
const phase52=A=>residual(A,1,1,4,5);
const phase54=A=>residual(A,1,0,2,8);
const phase56=A=>residual(A,1,0,8,4);
const phase58=A=>residual(A,1,1,4,5);
const phase60=A=>residual(A,1,0,2,5);
function headRows(Q56,Q57,Q58,Q59,Q60){
 const [d,r,a,q,b,c,v,e,w]=[Q56[0]??0,exitCarry(rev(Q56.slice(1)),0),Q57[0]??0,exitCarry(rev(Q57.slice(1)),1),Q58[0]??0,Q59[0]??0,exitCarry(rev(Q59.slice(1)),1),Q60[0]??0,exitCarry(rev(Q60.slice(1)),0)];
 return (d===9&&r===0&&a===4&&q===0&&b===8&&c===14&&v===1&&e===9&&w===0)||
 ((d===1||d===10)&&a===6&&q===0&&b===12&&c===9&&v===1&&e===9&&w===0)||
 ((d===3||d===12)&&a===8&&q===1&&b===17&&c===14&&v===1&&e===9&&w===0);
}
function test(G,k){
 const high=k===3?1:0,d=k===3?9:4,g=k===1?3:13,j=k===1?12:16,y=k===1?5:14;
 if(exitCarry(G,0)!==(k===1?1:0)||exitCarry(rev(G),high)!==1)return {stage:0};
 const F=aligned(G,0,high);if(exitCarry(F,1)!==1)return {stage:1};
 const H=[...G,d],J=[...H,g,j],Y=[...F,9,7,y],P=wordOne(F,5+exitCarry(rev(F),0)),S=[...P,17,12];
 if(!eq(aligned(J,0,1),Y)||!eq(phase52(Y),[...S,10])||exitCarry(J,0)!==1||exitCarry(rev(J),1)!==1||exitCarry(P,0)!==0||exitCarry(rev(P),1)!==0||exitCarry(S,0)!==1||exitCarry(rev(S),1)!==0)return {stage:2};
 const V=aligned(S,0,1),Q54=[...V,2],Q55=phase54(V),Q56=aligned(Q55,1,0);
 if(![J,Y,P,S,V,Q54,Q55,Q56].every(bounded)||!eq(phase54(Q54),[...Q55,4])||exitCarry(Q54,1)!==0||exitCarry(Q55,1)!==0||exitCarry(rev(Q55),0)!==1||!eq(Q55.slice(-2),[12,8]))return {stage:3};
 const R56=phase56(Q56),Q57=R56.slice(0,-1),Q58=aligned(Q57,0,1);
 if(R56.at(-1)!==16||!bounded(Q57)||!bounded(Q58)||exitCarry(Q57,0)!==1||exitCarry(rev(Q57),1)!==0)return {stage:4};
 const R58=phase58(Q58),Q59=R58.slice(0,-1),Q60=aligned(Q59,0,1);
 if(R58.at(-1)!==10||!bounded(Q59)||!bounded(Q60)||exitCarry(Q59,0)!==1||exitCarry(rev(Q59),1)!==1)return {stage:5};
 const R60=phase60(Q60),Q61=R60.slice(1);
 if(R60[0]!==5||!bounded(Q61)||!headRows(Q56,Q57,Q58,Q59,Q60))return {stage:6};
 return {stage:7,control:{case:k,G,F,H,J,Y,P,S,V,Q54,Q55,Q56,Q57,Q58,Q59,Q60,Q61}};
}
function search(maxLength){
 const stages=Array.from({length:3},()=>Array(8).fill(0)),controls=[[],[],[]];let words=0;
 function examine(G){words++;for(let k=1;k<=3;k++){const r=test(G,k);stages[k-1][r.stage]++;if(r.stage===7&&controls[k-1].length<3)controls[k-1].push(r.control);}}
 function gen(n,A){if(n===0){examine(A);return;}for(let x=0;x<=18;x++)gen(n-1,[...A,x]);}
 for(let n=0;n<=maxLength;n++)gen(n,[]);
 return {schema:"p196-u17-exact-local-map-bounded-control-search/v1",bound:{max_G_length:maxLength,alphabet_min:0,alphabet_max:18,empty_included:true},words,tests:3*words,stage_index:["earlier_source_ports","F_forward1","phase52_and_same_prefix_ports","phase54_and_actual55_56_ports","phase56_terminal16_and_ports","phase58_terminal10_and_ports","phase60_and_universal_head_rows","survives_all_listed_local_conditions"],stage_counts:stages,retained_controls:controls,claim:"Finite local-word controls only. No ReturningLeftCap or First228 realization and no unbounded contradiction is claimed.",Lean_status:"CONTROL_FORMALIZATION_PENDING"};
}
console.log(JSON.stringify(search(3), null, 2));
