"use strict";
const Q_PREFIX=[7,4,9,9,9,1,9,9,9,17,9];
const FUTURE_BITS=[0,1,0,1,0,0,1,0,0];
const HEAD0=[7,14,5,11,2,5,11],HEAD1=[4,8,13,7,9,9,9];
function mod(n,k){return((n%k)+k)%k;}
function residueMaskStep(mask,x,positionParity,widthParity,outermost){
 let out=0;
 for(let r=0;r<11;r++)if(mask&(1<<r))
  for(let lo=Math.max(0,x-9);lo<=Math.min(9,x);lo++){
   const hi=x-lo;if(outermost&&hi===0)continue;
   const z=(positionParity?-1:1)*(widthParity?x:lo-hi);
   out|=1<<mod(r+z,11);
  }
 return out;
}
function initialState(g,widthParity){
 if(g.length!==18||g.some(x=>x!==0&&x!==1))throw Error("18 clock bits required");
 if(widthParity!==0&&widthParity!==1)throw Error("invalid width parity");
 if(g.slice(9).some((x,i)=>x!==FUTURE_BITS[i]))throw Error("wrong future clock");
 return{a:Array(18).fill(0),b:[...g],prev:Array(19).fill(null),layers:0,phase:0,
  positionParity:0,widthParity,rho9:0,residue11Mask:1,highMask:0,prefixColumns:[]};
}
function advanceColumn(g,s,x,y){
 if(x.length!==19||y.length!==18||x.some(v=>!Number.isInteger(v)||v<0||v>18)||
  y.some(v=>v!==0&&v!==1))return null;
 if(s.layers===0&&x.some(v=>v===0))return null;
 if(s.layers<11&&x[9]!==Q_PREFIX[s.layers])return null;
 if(s.layers<2)for(let k=0;k<7;k++)if(x[9+k]!==[HEAD0,HEAD1][s.layers][k])return null;
 if(x[18]>9)return null;
 const a=[];
 for(let t=0;t<18;t++){
  if(Math.floor((x[t]+y[t])/10)!==s.b[t])return null;
  const left=(x[t]+s.a[t])%10;
  const q=g[t]===0?left+(x[t]+y[t])%10:
   s.layers===0?x[t]%10+1:left+(s.prev[t]+s.b[t])%10;
  if(q!==x[t+1])return null;
  a.push(Math.floor((x[t]+s.a[t])/10));
 }
 if(s.layers+1===6&&y[9]!==1)return null;
 let highMask=s.highMask;for(let k=0;k<9;k++)if(x[9+k]>9)highMask|=1<<k;
 const residue11Mask=residueMaskStep(s.residue11Mask,x[0],s.positionParity,s.widthParity,s.layers===0);
 if(!residue11Mask)return null;
 return{a,b:[...y],prev:[...x],layers:s.layers+1,phase:Math.min(11,s.layers+1),
  positionParity:1-s.positionParity,widthParity:s.widthParity,rho9:(s.rho9+x[9])%9,
  residue11Mask,highMask,prefixColumns:s.layers<11?[...s.prefixColumns,[...x]]:s.prefixColumns};
}
function finiteStateKey(g,s){
 return[s.a.join(""),s.b.join(""),g.map((v,t)=>v?s.prev[t]:"").join(","),s.phase,
  s.positionParity,s.widthParity,s.rho9,s.residue11Mask,s.highMask,s.phase<11?JSON.stringify(s.prefixColumns):""].join("|");
}
function rowResidueNine(row){
 let z=0;for(let i=0;i<Math.floor(row.length/2);i++)z+=row[i];
 if(row.length%2)z+=row[Math.floor(row.length/2)]/2;return z%9;
}
function validResidual(row){
 return row.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===row[row.length-1-i])&&
  (row.length%2===0||row[Math.floor(row.length/2)]%2===0);
}

function finishCenter(g,s,center){
 const m=s.layers,eps=s.widthParity;
 if(m===0)return null;
 if(eps===0&&center!==null)return null;
 if(eps===1&&(!Number.isInteger(center)||center<0||center>18||center%2))return null;
 const residuals=[eps?[center]:[]],lengths=[eps];
 for(let t=0;t<18;t++){
  const u=residuals[t];if(u.length!==lengths[t]||!validResidual(u))return null;
  let c=s.a[t];const digits=[];
  for(const x of u){digits.push((x+c)%10);c=Math.floor((x+c)/10);}
  if(c!==s.b[t])return null;
  const e=g[t]?digits.concat((s.prev[t]+s.b[t])%10):digits;
  const v=e.map((x,j)=>x+e[e.length-1-j]);
  if(!validResidual(v))return null;
  residuals.push(v);lengths.push(lengths[t]+g[t]);
 }
 const width=t=>2*m+lengths[t];
 const entry=(t,i)=>{
  if(i<0||i>=width(t))throw Error("outside candidate row");
  if(i<m)return s.prefixColumns[i]?.[t];
  if(i<m+lengths[t])return residuals[t][i-m];
  return s.prefixColumns[width(t)-1-i]?.[t];
 };
 if(width(9)<11)return null;
 for(let i=0;i<11;i++)if(entry(9,i)!==Q_PREFIX[i])return null;
 for(let k=0;k<7;k++)if(entry(9+k,0)!==HEAD0[k]||entry(9+k,1)!==HEAD1[k])return null;
 if(m<6){let c=0;for(let i=0;i<width(9)-6;i++)c=Math.floor((entry(9,i)+c)/10);if(c!==1)return null;}
 if(residuals[18].some(x=>x>9))return null;
 let high=s.highMask;for(let k=0;k<9;k++)if(residuals[9+k].some(x=>x>9))high|=1<<k;
 if(high!==511)return null;
 if((s.rho9+rowResidueNine(residuals[9]))%9!==5)return null;
 const centerContribution=eps?(s.positionParity?-1:1)*(center/2):0;
 if(!(s.residue11Mask&(1<<mod(-centerContribution,11))))return null;
 return{residuals,widths:lengths.map(r=>2*m+r),initial_center:center,Q_residue_mod9:5,
  initial_mod11_realizable:true,terminal_low:true,no_earlier_future_low:true};
}
function centerClosures(g,s){
 const out=[];for(const c of s.widthParity?[0,2,4,6,8,10,12,14,16,18]:[null]){
  const z=finishCenter(g,s,c);if(z)out.push(z);
 }return out;
}
function zeroCompatible(g,s){
 return s.phase===11&&s.a.every(x=>x===0)&&s.b.every(x=>x===0)&&
  g.every((v,t)=>!v||s.prev[t]%10===0)&&s.rho9===5&&
  (s.residue11Mask&1)!==0&&s.highMask===511;
}
function enumerateNextColumns(g,s,budget,onSuccess){
 const x=[],y=[];
 function walk(t){
  if(budget.partial_states>=budget.partial_limit){budget.capped=true;return false;}
  budget.partial_states++;
  if(t===18){
   if(x[18]>9)return true;
   const z=advanceColumn(g,s,x,y);if(!z)return true;
   if(budget.edges>=budget.edge_limit){budget.capped=true;return false;}
   budget.edges++;return onSuccess(z,[...x],[...y])!==false;
  }
  const z=x[t];
  for(let bit=0;bit<=1;bit++){
   if(Math.floor((z+bit)/10)!==s.b[t])continue;
   y[t]=bit;const left=(z+s.a[t])%10;
   x[t+1]=g[t]===0?left+(z+bit)%10:
    s.layers===0?z%10+1:left+(s.prev[t]+s.b[t])%10;
   if(!walk(t+1))return false;
  }return true;
 }
 for(let first=s.layers===0?1:0;first<=18;first++){x[0]=first;if(!walk(0))return false;}
 return true;
}

function runBoundedZeroSearch(g,initials,limits){
 const nodes=[],seen=new Map(),budget={partial_states:0,edges:0,capped:false,
  partial_limit:limits.partial_limit,edge_limit:limits.edge_limit};
 const caps=[],prefixColumns=initials[0].state.prefixColumns;
 for(let j=0;j<initials.length;j++){
  const s={...initials[j].state};delete s.prefixColumns;
  const key=finiteStateKey(g,s);if(seen.has(key))continue;
  seen.set(key,nodes.length);nodes.push({state:s,parent:null,initial:j});
 }
 let cursor=0,goal=null,lastStoppedEdge=null;
 for(;cursor<nodes.length;cursor++){
  const node=nodes[cursor];
  const complete=enumerateNextColumns(g,node.state,budget,(s,column,nextRight)=>{
   delete s.prefixColumns;const key=finiteStateKey(g,s);
   if(seen.has(key))return true;
   if(nodes.length>=limits.state_limit){
    budget.capped=true;caps.push("unique_state_limit");
    lastStoppedEdge={parent:cursor,column,nextRight,state:s};return false;
   }
   const id=nodes.length;seen.set(key,id);
   nodes.push({state:s,parent:cursor,column,nextRight,initial:node.initial});
   if(zeroCompatible(g,s)){
    const closed=centerClosures(g,{...s,prefixColumns});
    if(!closed.length)throw Error("zero criterion has no checked closure");
    goal={node:id,closure:closed.find(x=>x.residuals.every(r=>r.every(v=>v===0)))};
    return false;
   }
   return true;
  });
  if(!complete)break;
 }
 if(budget.capped){
  if(budget.partial_states>=budget.partial_limit)caps.push("partial_transition_limit");
  if(budget.edges>=budget.edge_limit)caps.push("generated_edge_limit");
 }
 return{schema:"p196-r134-bounded-zero-boundary-state-search-v1",
  status:goal?"ZERO_BOUNDARY_REACHED":budget.capped?"CAPPED_NO_CONCLUSION":
   "FIXED_COLLAR_ZERO_BOUNDARY_UNREACHABLE_IN_EXHAUSTED_STATE_GRAPH",
  growth:[...g],initial_count:initials.length,unique_states:nodes.length,
  fully_expanded_states:cursor,partial_transition_states:budget.partial_states,
  generated_edges:budget.edges,limits,cap:budget.capped,cap_reasons:[...new Set(caps)],
  goal,last_stopped_edge:lastStoppedEdge,nodes,
  maximum_layers:Math.max(...nodes.map(x=>x.state.layers)),
  scope:"Only the fixed supplied nine-incoming collar and retained published future collar, both initial-width parities, all consistent cut carries, Q mod9=5 and initial mod11=0 realizability. No all-clock or all-prefix-history conclusion.",
  finite_width_census_invocations:0,inverse_history_search_invocations:0,native_invocations:0};
}
