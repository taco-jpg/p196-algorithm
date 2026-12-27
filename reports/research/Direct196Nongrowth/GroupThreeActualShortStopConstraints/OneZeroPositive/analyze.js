"use strict";
function analyze(I){
 const H=new Function(I.hash_helper+";return {utf8,sha256,gitBlob};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 for(const[k,x]of Object.entries(I.sources))if(JSON.stringify(pin(x.raw))!==JSON.stringify(x.pin))throw Error("pin "+k);
 const old=JSON.parse(I.sources.next_zero_report.raw).joint_states,states=[];
 for(let p=0;p<old.length;p++){
  const s=old[p];
  for(let m9=0;m9<=18;m9++)for(let bm10=0;bm10<=1;bm10++){
   if(Math.floor((m9+bm10)/10)!==s.eta)continue;
   const lm10=Math.floor((m9+s.cm)/10),k9=(m9+s.cm)%10+(s.m+s.eta)%10;
   if(k9+10*(lm10+s.bm)!==m9+s.m+s.cm+s.eta)throw Error("growing balance");
   for(let bits=0;bits<16;bits++){
    const back10=Array.from({length:4},(_,i)=>(bits>>i)&1),q=[k9],low10=[];let valid=true;
    for(let i=0;i<4;i++){
     if(Math.floor((q[i]+back10[i])/10)!==s.back9[i]){valid=false;break;}
     low10.push(Math.floor((q[i]+s.low9[i])/10));
     const y=(q[i]+s.low9[i])%10+(q[i]+back10[i])%10;
     if(y+10*(low10[i]+s.back9[i])!==2*q[i]+s.low9[i]+back10[i])throw Error("NG balance");
     q.push(y);
    }
    if(!valid||![6,15].includes(q[4]))continue;
    states.push({parent:p,m7:2+9*s.h,m8:s.m,m9,m_low8:s.h,m_low9:s.cm,m_low10:lm10,
     m_back8:s.bm,m_back9:s.eta,m_back10:bm10,row8:[s.k,s.j,s.c,s.b,s.f],row9:q,
     low9:s.low9,back9:s.back9,low10,back10});
   }
  }
 }
 const key=x=>[x.row8[0],x.m8,x.m9,...x.row9].join(",");
 const patterns=[...new Set(states.map(key))].sort().map(x=>x.split(",").map(Number));
 const f6=states.filter(x=>x.row9[4]===6),f15=states.filter(x=>x.row9[4]===15);
 if(!f6.length||!f15.length)throw Error("unexpected missing positive arm");
 return{schema:"p196-cut7-one-zero-column9-overapproximation-v1",
 scope:"One actual successor column of the nine already checked matched-two states; no graph, old census or finite symmetric model search.",
 original_parent_states:old.length,states_count:states.length,F9_six_count:f6.length,F9_fifteen_count:f15.length,
 exact_patterns_columns:["K8","M8","M9","K9","J9","C9","B9","F9"],patterns,states,
 genuine_actual_carry_correlations:true,finite_symmetric_realization_claim:false,actual196_occurrence_claim:false,native_stages:0};
}
