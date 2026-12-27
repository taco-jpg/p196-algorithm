"use strict";
function assess(I){
 const bits=[0,1],values=Array.from({length:19},(_,i)=>i);
 function ng(q,lo,b,bn){if(Math.floor((q+bn)/10)!==b)return null;return{q,lo,b,ln:Math.floor((q+lo)/10),bn,out:(q+lo)%10+(q+bn)%10};}
 const eighth=[],summary=new Map(),doubles=new Map(),bad=[],jointF=new Map([[10,new Set()],[11,new Set()]]);
 let total=0;
 for(const h of bits)for(const m8 of values)for(const bm9 of bits){
  const m7=3+9*h,bm8=Math.floor((m8+bm9)/10),lm9=Math.floor((m8+h)/10),k8=(m8+h)%10+(m7+bm8)%10;
  for(const bk9 of bits){const K8=ng(k8,0,0,bk9);if(!K8)continue;
   for(const bj9 of bits){const J8=ng(K8.out,1,1,bj9);if(!J8)continue;
    for(const bc9 of bits){const C8=ng(J8.out,0,0,bc9);if(!C8)continue;
     for(const f7 of I.frame.F7)for(const bb9 of bits){const B8=ng(C8.out,1,f7-10,bb9);if(!B8)continue;
      const e={f7,m7,m8,bm8,bm9,lm9,K8,J8,C8,B8,f8:B8.out};
      eighth.push(e);
      for(const m9 of values)for(const bm10 of bits){
       if(Math.floor((m9+bm10)/10)!==bm9)continue;
       const k9=(m9+lm9)%10+(m8+bm9)%10;
       for(const bk10 of bits){const K9=ng(k9,K8.ln,bk9,bk10);if(!K9)continue;
        for(const bj10 of bits){const J9=ng(K9.out,J8.ln,bj9,bj10);if(!J9)continue;
         for(const bc10 of bits){const C9=ng(J9.out,C8.ln,bc9,bc10);if(!C9)continue;
          for(const bb10 of bits){const B9=ng(C9.out,B8.ln,bb9,bb10);if(!B9)continue;
           total++;const v={e,m9,bm10,K9,J9,C9,B9,f9:B9.out};
           const base=k8-3;
           const goodBase=m8===base+9*bm8&&lm9===bm8&&k9<=14;
           const goodCase=f7===10?([4,5].includes(k8)&&(B8.out===1||(B8.out>=6&&B8.out<=17))&&(k8!==4||B8.out===1)):((k8===6&&[12,13].includes(J8.q)&&B8.out>=2&&B8.out<=13)||(k8===7&&J8.q===14&&C8.q===9&&B8.q===18&&B8.out===18&&K9.q===4&&J9.q===9&&C9.q===9&&B9.q===18&&[17,18].includes(B9.out)&&[4,13].includes(m8)&&[0,9].includes(m9)));
           if(!goodBase||!goodCase)bad.push({kind:"main",v});
           const key=JSON.stringify([f7,k8,J8.q,C8.q,B8.q,B8.out,bk9,bj9,bc9,bb9]);
           if(!summary.has(key))summary.set(key,{profile:JSON.parse(key),count:0,one:v});
           summary.get(key).count++;jointF.get(f7).add(B8.out);
           if(bk9===1&&bj9===1){
            const p=[f7,k8,J8.q,C8.q,B8.q,B8.out],allowed=[[10,4,9,0,0,1],[10,5,11,4,8,17],[11,6,13,8,16,13]];
            const i=allowed.findIndex(z=>JSON.stringify(z)===JSON.stringify(p));
            if(i<0||K9.q!==9||J9.q!==9||C9.q!==0||B9.q>1||B9.out>(f7===10?3:4))bad.push({kind:"double",v});
            const dk=JSON.stringify(p);if(!doubles.has(dk))doubles.set(dk,{profile:p,count:0,f9:[],one:v});const q=doubles.get(dk);q.count++;if(!q.f9.includes(B9.out))q.f9.push(B9.out);
           }
          }
         }
        }
       }
      }
     }
    }
   }
  }
 }
 const profiles=[...summary.values()].sort((a,b)=>JSON.stringify(a.profile).localeCompare(JSON.stringify(b.profile)));
 const both=[...doubles.values()].sort((a,b)=>JSON.stringify(a.profile).localeCompare(JSON.stringify(b.profile))).map(x=>({...x,f9:x.f9.sort((a,b)=>a-b)}));
 return {schema:"p196-low-matched-adjacent-assessment-v1",status:bad.length?"COUNTEREXAMPLE":"PASS_NECESSARY_LOCAL_CHECK",eighth_count:eighth.length,adjacent_count:total,distinct_eighth_count:profiles.length,profiles,both_reflected_ninth:both,counterexamples:bad,remaining_future_projection:I.existing_future_projection.groups.map(g=>({...g,after_necessary_older_F8:g.F8.filter(x=>jointF.get(g.F7).has(x))})),older_F8_sets:Object.fromEntries([...jointF].map(([k,v])=>[k,[...v].sort((a,b)=>a-b)])),history:I.history,limitations:I.limitations};
}
