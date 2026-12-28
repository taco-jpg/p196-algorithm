function exploreSixSevenJoint(input){
 const bit=[0,1],phys=(q,low,back,after)=>q>=0&&q<=18&&Math.floor((q+after)/10)===back;
 const possible=(q,back)=>bit.some(after=>phys(q,0,back,after));
 const ng=(q,low,back,after)=>phys(q,low,back,after)?2*q+low+after-10*(Math.floor((q+low)/10)+back):null;
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 function svFits(prevS,s){
  if(s<0||s>18)return[];
  const found=[];
  for(const sb of bit)for(const snb of bit){if(!phys(s,0,sb,snb))continue;
   const prevV=2*prevS+sb;
   for(const prevVL of bit)for(const vb of bit){
    if(!phys(prevV,prevVL,0,vb)||!guard(prevS,sb,prevVL+vb))continue;
    const vl=Math.floor((prevV+prevVL)/10),v=ng(s,0,sb,snb);
    if(v===null||v<0||v>18)continue;
    for(const vnb of bit)if(phys(v,vl,vb,vnb)&&guard(s,snb,vl+vnb))found.push({sb,snb,prevV,prevVL,vb,vl,v,vnb});
   }
  }
  return found;
 }
 const olderKeys=new Map;for(const r of input.olderRows){const key=r.fPrev+":"+r.f;if(!olderKeys.has(key))olderKeys.set(key,[]);olderKeys.get(key).push(r);}
 const projections=new Map,byFrame={},stageCounts={three_growth:0,DURQ:0,two_S_guards:0},svCache=new Map;
 for(const fr of input.frames){byFrame[fr.id]=new Set;
  for(let f=0;f<=18;f++){if(!olderKeys.has(fr.fPrev+":"+f))continue;
   for(const fb of bit){if(!possible(f,fb))continue;const fn=Math.floor(f/10),a=f+fr.fPrev+fb-10*fn;
    for(const ab of bit){if(!possible(a,ab))continue;const an=Math.floor(a/10),e=a+fr.aPrev+ab-10*an;
     for(const eb of bit){if(!possible(e,eb))continue;const en=Math.floor((e+1)/10),d=e+fr.ePrev+1+eb-10*(en+1);if(d<0||d>18)continue;stageCounts.three_growth++;
      for(const dnB of bit){const u=ng(d,0,fr.db,dnB);if(u===null)continue;
       for(const unB of bit){const r=ng(u,0,fr.ub,unB);if(r===null)continue;
        for(const rnB of bit){const q=ng(r,1,fr.rb,rnB);if(q===null)continue;
         for(const qnB of bit){if(!phys(q,fr.qn,fr.qbn,qnB))continue;
          const qn=Math.floor((q+fr.qn)/10),s=q+fr.q+fr.qn+fr.qbn-10*(qn+fr.qb);if(s<0||s>18)continue;stageCounts.DURQ++;
          const keySV=fr.s+":"+s;if(!svCache.has(keySV))svCache.set(keySV,svFits(fr.s,s));const sv=svCache.get(keySV);if(!sv.length)continue;stageCounts.two_S_guards+=sv.length;byFrame[fr.id].add(f);
          const p={frame:fr.id,fPrev:fr.fPrev,previousS:fr.s,f,a,e,d,u,r,q,s,fb,ab,eb,fn,an,en,dnB,unB,rnB,qnB,qn};
          const key=JSON.stringify(p);if(!projections.has(key))projections.set(key,{...p,svCases:sv,olderStateCount:olderKeys.get(fr.fPrev+":"+f).length});
         }
        }
       }
      }
     }
    }
   }
  }
 }
 const full=[...projections.values()],summary=[6,7].map(p=>({previousF:p,F:[...new Set(full.filter(x=>x.fPrev===p).map(x=>x.f))].sort((a,b)=>a-b),S:[...new Set(full.filter(x=>x.fPrev===p).map(x=>x.s))].sort((a,b)=>a-b),projections:full.filter(x=>x.fPrev===p).length}));
 return{schema:"p196-six-seven-two-coordinate-joint-exploration-v1",status:"FINITE_LOCAL_COMPUTATION_NOT_LEAN_VERIFIED",scope:input.provenance,stageCounts,summary,byFrame:Object.fromEntries(Object.entries(byFrame).map(([k,v])=>[k,[...v].sort((a,b)=>a-b)])),projectedStates:full,complete_old_rows_reused:true,global_realizability_claim:false,native_calls:0};
}