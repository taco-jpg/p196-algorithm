function verifyRootThirdEightPure(spec,first,second) {
 const match=spec.match(/def leftRows : List \(List Nat\) := (\[[\s\S]*?\n\])/);
 if(!match)throw Error("leftRows");
 const leftRows=JSON.parse(match[1]);
 const norm=(q,c)=>{const a=[];for(const x of q){const z=x+c;a.push(z%10);c=Math.floor(z/10);}return [a,c];};
 const leftRow=t=>leftRows[t%8];
 const leftLow=(t,j)=>{const r=leftRow(t);return norm(r.slice(0,j%20),norm(r.concat(r),0)[1])[1];};
 const leftHigh=(t,j)=>{const r=leftRow(t),rrev=[...r].reverse();return norm(r.slice(j%20).reverse(),norm(rrev.concat(rrev),0)[1])[1];};
 const step=(t,q,c)=>{const k=Math.floor((t+3)/4),low=norm(q,leftLow(t,k))[0],high=norm([...q].reverse(),c)[0].reverse();
  const raw=q.map((_,i)=>low[i]+(t%2===1?high[i]:i===0?(leftRow(t)[(k+19)%20]+leftHigh(t,k+20))%10:high[i-1]));
  return raw.slice(t%4===0?1:0);};
 const eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 function gateBlock(text,name){const start=text.indexOf("def "+name+" ");if(start<0)throw Error(name);const end=text.indexOf("\nprivate instance",start);return text.slice(start,end);}
 function gates(text,name){return [...gateBlock(text,name).matchAll(/\((row|tail)(\d+) [^\n]*?\)\.take (\d+)=\[([^\]]*)\]/g)].map(m=>({phase:+m[2],length:+m[3],prefix:m[4].split(",").map(Number)}));}
 const g6=gates(first,"SixFourGate"),g7=gates(first,"SevenFourGate"),ge=gates(second,"EarlyGate"),gl=gates(second,"FutureGate");
 const seam=JSON.parse(second.match(/def seam13 : List \(List Nat\) :=\s*(\[[\s\S]*?\]\])\s*\n\n/)[1]);
 const cases=[],counterexamples=[],seamCounts=new Map(),earlyRows=[];
 function enumerate(start,begin,end,gateList,inputs,label,onLive){let count=0,live=0;const byStage=gateList.map(()=>0);
  for(let y=0;y<inputs;y++)for(let mask=0;mask<2**(end-begin);mask++){count++;let q=start(y),good=true;
   for(let t=begin;t<end;t++){q=step(t,q,(mask>>(t-begin))&1);const gi=gateList.findIndex(g=>g.phase===t+1);if(gi>=0){const g=gateList[gi];if(!eq(q.slice(0,g.length),g.prefix)){good=false;break;}byStage[gi]++;}}
   if(good){live++;if(onLive)onLive(y,mask,q);else counterexamples.push({label,y,mask,q});}}
  const out={label,inputs:count,qualifying_inputs:live,stage_survivor_counts:byStage,gate_list:gateList};cases.push(out);return out;}
 enumerate(y=>[7,10,8,6,4,y],5,14,g6,19,"fourth6_fifth4");
 enumerate(y=>[7,10,8,7,4,y],5,16,g7,19,"fourth7_fifth4");
 enumerate(y=>[7,10,8,7,2,y],5,13,ge,19,"seven_two_early",(y,mask,q)=>{const key=JSON.stringify(q);seamCounts.set(key,(seamCounts.get(key)||0)+1);if(!seam.some(x=>eq(x,q)))counterexamples.push({label:"uncovered_early",y,mask,q});earlyRows.push({y,mask,q});});
 enumerate(z=>seam[z],13,21,gl,26,"seven_two_late");
 const represented=seam.map(q=>({row:q,early_witness_count:seamCounts.get(JSON.stringify(q))||0}));
 const seamProposition=[...second.match(/def Seam13 \(q : List Nat\) : Prop :=([\s\S]*?)\n\nprivate instance/)[1].matchAll(/q=(\[[^\]]+\])/g)].map(x=>JSON.parse(x[1]));
 const branchMatches=[...second.matchAll(/exact seam_future_impossible \((\d+) : Fin 26\) i j k l m n o p late/g)].map(m=>+m[1]);
 const staticChecks=[
 {name:"first literal gates9/11",pass:g6.length===9&&g7.length===11},
 {name:"second literal gates8/8",pass:ge.length===8&&gl.length===8},
 {name:"26 list entries exact proposition order",pass:JSON.stringify(seam)===JSON.stringify(seamProposition)&&seam.length===26&&new Set(seam.map(JSON.stringify)).size===26},
 {name:"all26 seam branches retain one late object",pass:eq(branchMatches,Array.from({length:26},(_,i)=>i))},
 {name:"all26 seams occur in early image",pass:represented.every(x=>x.early_witness_count>0)},
 {name:"published counts",pass:cases[0].inputs===9728&&cases[1].inputs===38912&&cases[2].inputs===4864&&cases[2].qualifying_inputs===1280&&cases[3].inputs===6656},
 {name:"no finite counterexample",pass:counterexamples.length===0}
 ];
 return {schema:"P196_THIRD8_TWO_PURE_INDEPENDENT_FINITE_CHECK_V1",specification:"Exact norm/leftRows/leftLow/leftHigh/partialRaw/advance definitions; independent JS implementation",cases,seam_count:seamCounts.size,seam_fibres:represented,
 total_complete_inputs:cases.reduce((n,x)=>n+x.inputs,0),counterexamples,static_checks:staticChecks,
 Lean_execution:false,provider_execution:false,compatibility_filters:false,trap_filters:false,actual_caps_claim:false};
}