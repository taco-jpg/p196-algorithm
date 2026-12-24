"use strict";
  const cell=(t,s)=>input.phaseWords[t%114][s%3];
  const word=(t,s)=>[cell(t,s),cell(t,s+1),cell(t,s+2)];
  const digits=(a,carry)=>a.map(x=>{const z=x+carry;carry=Math.floor(z/10);return z%10;});
  const prefix=(s,t,a,b,c,e)=>{
    const w=word(t,s), p=w.concat([a,b,c]), f=input.frames[t%76];
    const lo=digits(p,Math.floor(w[2]/10));
    const hi=digits(p.slice().reverse(),e).reverse();
    if(f.highLeftLength)hi.unshift((w[2]+Math.floor(w[0]/10))%10);
    const out=lo.map((v,i)=>v+hi[i]);
    const target=word(t+1,s);
    if(f.targetLeftLength)target.unshift(cell(t+1,s+2));
    return target.every((v,i)=>v===out[i])?out.slice(target.length,target.length+2):null;
  };

const s=2,period=684,root=19*13+6;
if(support.cut!==s || !support.root_pairs.some(p=>p[0]===13&&p[1]===6))throw Error("Frozen root absent");
const possible=Array(period+1),choices=Array(period);
possible[period]=new Set([root]);
let evaluated=0;
for(let t=period-1;t>=0;t--){
  const accepted=new Set(),choice=new Map();
  for(const [a,b] of support.supported_pairs_by_actual_row[t]){
    const u=19*a+b;
    outer:for(let c=0;c<19;c++)for(let e=0;e<2;e++){
      evaluated++;
      const q=prefix(s,t,a,b,c,e);
      if(q && possible[t+1].has(19*q[0]+q[1])){
        choice.set(u,[19*q[0]+q[1],c,e]);accepted.add(u);break outer;
      }
    }
  }
  possible[t]=accepted;choices[t]=choice;
}
if(!possible[0].has(root))throw Error("Retained abstract support failed to materialize selected cycle");
const rows=[];let state=root;
for(let t=0;t<period;t++){
  const q=choices[t].get(state);if(!q)throw Error("Witness path missing");
  rows.push([Math.floor(state/19),state%19,q[1],q[2]]);state=q[0];
}
if(state!==root)throw Error("Actual684 closure failed");
for(let t=0;t<period;t++){
  const row=rows[t],next=rows[(t+1)%period],q=prefix(s,t,...row);
  if(!q||q[0]!==next[0]||q[1]!==next[1])throw Error("Final explicit witness validation failed");
}
return {schema:"p196-abstract684-pair-cycle-witness-v1",status:"EXPLICIT_ABSTRACT_CYCLE_NOT_PHYSICAL_CAP",cut:s,period,root_pair:[13,6],rows,row_fields:["first","second","third_witness","suffix_carry_witness"],witness_extraction_count:1,full_cycle_support_query_reexecuted:false,edge_evaluations:evaluated,explicit_final_edge_validations:684,Lean_compiled:false,P196_resolved:false,limitation:"Third coefficients and suffix carries witness only each abstract Edge. Their consistency as coefficients/carries of complete physical free words is not asserted."};
