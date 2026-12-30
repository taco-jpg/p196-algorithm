function exploreSevenFourNext(input){
 const bits=[0,1],fits=(q,b,t)=>q>=0&&q<=18&&Math.floor((q+t)/10)===b;
 const possible=(q,b)=>bits.some(t=>fits(q,b,t));
 const ng=(q,l,b,t)=>fits(q,b,t)?2*q+l+t-10*(Math.floor((q+l)/10)+b):null;
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const frames=new Map(input.frames.map(f=>[f.id,f])),outerCache=new Map,rows=[],seen=new Map,counts={parents:0,outer:0,three_growth:0,future_DURQ:0,guard:0};
 function outer(o){
  const key=JSON.stringify(o);if(outerCache.has(key))return outerCache.get(key);const found=[];
  for(let m=0;m<=18;m++)for(const mbn of bits){if(!fits(m,o.mbAfter,mbn))continue;const mn=Math.floor((m+o.mn)/10),k=m+o.m+o.mn+o.mbAfter-10*(mn+o.mb);if(k<0||k>18)continue;
   const vals=[k],after=[];
   function rec(t,q){if(t===4){if(q>=0&&q<=18)found.push({m,mb:o.mbAfter,mn,mbn,k:vals[0],j:vals[1],c:vals[2],b:vals[3],f:q,backAfter:after.slice(),lowAfter:vals.map((v,j)=>Math.floor((v+o.lowAfter[j])/10))});return;}
    for(const bn of bits){const out=ng(q,o.lowAfter[t],o.backAfter[t],bn);if(out===null||out<0||out>18)continue;after.push(bn);if(t<3)vals.push(out);rec(t+1,out);if(t<3)vals.pop();after.pop();}
   }rec(0,k);
  }outerCache.set(key,found);return found;
 }
 for(let pi=0;pi<input.previous.length;pi++){const p=input.previous[pi],fr=frames.get(p.frame);if(p.fPrev!==7||p.previousS!==4)throw Error("scope");
  for(let oi=0;oi<input.olderRows.length;oi++){const o=input.olderRows[oi];if(o.fPrev!==7||o.f!==p.f)continue;
   for(let vi=0;vi<p.svCases.length;vi++){const sv=p.svCases[vi];counts.parents++;
    const dl=Math.floor(p.d/10),ul=Math.floor(p.u/10),rl=Math.floor((p.r+1)/10),ql=p.qn,sl=Math.floor(p.s/10),vl=Math.floor((sv.v+sv.vl)/10);
    for(const z of outer(o)){counts.outer++;const f=z.f;
     for(const fb of bits){if(!fits(p.f,p.fb,fb)||!possible(f,fb))continue;const fn=Math.floor((f+p.fn)/10),a=f+p.f+p.fn+fb-10*(fn+p.fb);if(a<0||a>18)continue;
      for(const ab of bits){if(!fits(p.a,p.ab,ab)||!possible(a,ab))continue;const an=Math.floor((a+p.an)/10),e=a+p.a+p.an+ab-10*(an+p.ab);if(e<0||e>18)continue;
       for(const eb of bits){if(!fits(p.e,p.eb,eb)||!possible(e,eb))continue;const en=Math.floor((e+p.en)/10),d=e+p.e+p.en+eb-10*(en+p.eb);if(d<0||d>18)continue;counts.three_growth++;
        for(const dbn of bits){const u=ng(d,dl,p.dnB,dbn);if(u===null||u<0||u>18)continue;
         for(const ubn of bits){const r=ng(u,ul,p.unB,ubn);if(r===null||r<0||r>18)continue;
          for(const rbn of bits){const q=ng(r,rl,p.rnB,rbn);if(q===null||q<0||q>18)continue;
           for(const qbn of bits){if(!fits(q,p.qnB,qbn))continue;const qn=Math.floor((q+ql)/10),s=q+p.q+ql+p.qnB-10*(qn+fr.qbn);if(s<0||s>18)continue;counts.future_DURQ++;
            for(const sbn of bits){const v=ng(s,sl,sv.snb,sbn);if(v===null||v<0||v>18)continue;
             for(const vbn of bits){if(!fits(v,sv.vnb,vbn)||!guard(s,sl+sbn,vl+vbn))continue;counts.guard++;
              const row=[pi,oi,vi,z.m,z.mb,z.mn,z.mbn,z.k,z.j,z.c,z.b,f,...z.lowAfter,...z.backAfter,fb,fn,a,ab,an,e,eb,en,d,dl,dbn,u,ul,ubn,r,rl,rbn,q,ql,qbn,qn,s,sl,sbn,v,vl,vbn];
              const key=JSON.stringify(row);if(!seen.has(key)){seen.set(key,rows.length);rows.push(row);}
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
  }
 }
 const columns=["previous_index","older_index","sv_index","M","Mback","Mlow_after","Mback_after","K","J","C","B","F","Klow_after","Jlow_after","Clow_after","Blow_after","Kback_after","Jback_after","Cback_after","Bback_after","Fback","Flow_after","A","Aback","Alow_after","E","Eback","Elow_after","D","Dlow","Dback_after","U","Ulow","Uback_after","R","Rlow","Rback_after","Q","Qlow","Qback_after","Qlow_after","S","Slow","Sback_after","V","Vlow","Vback_after"];
 if(rows.some(r=>r.length!==columns.length))throw Error("row shape");
 const ix=Object.fromEntries(columns.map((x,i)=>[x,i])),values=name=>[...new Set(rows.map(r=>r[ix[name]]))].sort((a,b)=>a-b),byPrevious=[];
 for(let pi=0;pi<input.previous.length;pi++){const rs=rows.filter(r=>r[0]===pi);byPrevious.push({previous_index:pi,previous_F:input.previous[pi].f,previous_Q:input.previous[pi].q,previous_S:input.previous[pi].s,rows:rs.length,F:[...new Set(rs.map(r=>r[ix.F]]))].sort((a,b)=>a-b),S:[...new Set(rs.map(r=>r[ix.S]]))].sort((a,b)=>a-b)});}
 return{schema:"p196-seven-four-next-exact-local-extension-v1",status:"FINITE_LOCAL_COMPUTATION_NOT_LEAN_VERIFIED",scope:input.provenance,counts,columns,rows,summary:{F:values("F"),D:values("D"),Q:values("Q"),S:values("S"),M:values("M")},byPrevious,global_realization_claim:false,native_calls:0};
}