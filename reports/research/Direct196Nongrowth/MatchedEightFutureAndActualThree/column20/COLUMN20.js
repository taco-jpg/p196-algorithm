function extendSevenFourColumn20(input){
 const parent=JSON.parse(input.parentRaw),ix=Object.fromEntries(parent.columns.map((n,i)=>[n,i])),bits=[0,1];
 if(parent.rows.length!==6982||parent.parent_state_count!==704)throw Error("exact saved column19 parent required");
 const fits=(q,b,t)=>0<=q&&q<=18&&Math.floor((q+t)/10)===b,possible=(q,b)=>bits.some(t=>fits(q,b,t));
 const ng=(q,l,b,t)=>fits(q,b,t)?2*q+l+t-10*(Math.floor((q+l)/10)+b):null;
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const names=["M","K","J","C","B","F","A","E","D","U","R","Q","S","V"],growers=new Set(["M","F","A","E","Q"]),states=[],stateMap=new Map;
 for(let ri=0;ri<parent.rows.length;ri++){
  const row=parent.rows[ri],v=n=>row[ix[n]],originF18=parent.states[v("parent_state")].value[5];
  const value=names.map(n=>v(n)),low=names.map(n=>v(n+"low_after")),back=names.map(n=>v(n+"back_after"));
  const previousBack=names.map(n=>growers.has(n)?v(n+"back"):null);
  if(low.some(x=>x!==0&&x!==1)||back.some((x,i)=>![5,6,7].includes(i)&&x!==0&&x!==1))throw Error("literal carry input");
  const key=JSON.stringify([originF18,value,low,back,previousBack]);
  if(stateMap.has(key))states[stateMap.get(key)].parent_rows.push(ri);
  else{stateMap.set(key,states.length);states.push({originF18,value,low,back,previousBack,parent_rows:[ri]});}
 }
 const outerCache=new Map,rows=[],seen=new Set,counts={parents:states.length,outer_cache_keys:0,outer_rows:0,future_candidates:0,guard_pass:0};
 function outer(p){
  const key=JSON.stringify([p.value[0],p.low.slice(0,5),p.back.slice(0,5),p.previousBack[0]]);
  if(outerCache.has(key))return outerCache.get(key);
  const found=[];
  for(let m=0;m<=18;m++)for(const mbn of bits){
   if(!fits(m,p.back[0],mbn))continue;
   const mn=Math.floor((m+p.low[0])/10),k=m+p.value[0]+p.low[0]+p.back[0]-10*(mn+p.previousBack[0]);
   if(k<0||k>18)continue;
   const values=[m,k],backs=[mbn];
   function rec(t,q){
    if(t===5){found.push({values:values.slice(),backNext:backs.slice()});return;}
    for(const bn of bits){const out=ng(q,p.low[t],p.back[t],bn);if(out===null||out<0||out>18)continue;backs.push(bn);values.push(out);rec(t+1,out);values.pop();backs.pop();}
   }
   rec(1,k);
  }
  outerCache.set(key,found);counts.outer_cache_keys++;counts.outer_rows+=found.length;return found;
 }
 for(let pi=0;pi<states.length;pi++){
  const p=states[pi],l=p.low,b=p.back,pv=p.value,pb=p.previousBack;
  for(const o of outer(p)){
   const f=o.values[5];
   for(const fb of bits){
    if(!fits(pv[5],pb[5],fb)||!possible(f,fb))continue;
    const fn=Math.floor((f+l[5])/10),a=f+pv[5]+l[5]+fb-10*(fn+pb[5]);
    if(a<0||a>18)continue;
    for(const ab of bits){
     if(!fits(pv[6],pb[6],ab)||!possible(a,ab))continue;
     const an=Math.floor((a+l[6])/10),e=a+pv[6]+l[6]+ab-10*(an+pb[6]);
     if(e<0||e>18)continue;
     for(const eb of bits){
      if(!fits(pv[7],pb[7],eb)||!possible(e,eb))continue;
      const en=Math.floor((e+l[7])/10),d=e+pv[7]+l[7]+eb-10*(en+pb[7]);
      if(d<0||d>18)continue;
      for(const dbn of bits){const u=ng(d,l[8],b[8],dbn);if(u===null||u<0||u>18)continue;
       for(const ubn of bits){const r=ng(u,l[9],b[9],ubn);if(r===null||r<0||r>18)continue;
        for(const rbn of bits){const q=ng(r,l[10],b[10],rbn);if(q===null||q<0||q>18)continue;
         for(const qbn of bits){if(!fits(q,b[11],qbn))continue;
          const qn=Math.floor((q+l[11])/10),s=q+pv[11]+l[11]+b[11]-10*(qn+pb[11]);
          if(s<0||s>18)continue;counts.future_candidates++;
          for(const sbn of bits){const v=ng(s,l[12],b[12],sbn);if(v===null||v<0||v>18)continue;
           for(const vbn of bits){if(!fits(v,b[13],vbn)||!guard(s,l[12]+sbn,l[13]+vbn))continue;counts.guard_pass++;
            const values=[...o.values,a,e,d,u,r,q,s,v],currentBack=b.slice();currentBack[5]=fb;currentBack[6]=ab;currentBack[7]=eb;
            const after=[...o.backNext,null,null,null,dbn,ubn,rbn,qbn,sbn,vbn];
            const lowerAfter=values.map((q,j)=>Math.floor((q+l[j])/10));
            if(values.length!==14||after.length!==14)throw Error("row shape");
            const row=[pi,...values,...lowerAfter,...currentBack,...after],key=JSON.stringify(row);
            if(!seen.has(key)){seen.add(key);rows.push(row);}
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
 const columns=["parent_state",...names,...names.map(n=>n+"low_after"),...names.map(n=>n+"back"),...names.map(n=>n+"back_after")];
 if(rows.some(r=>r.length!==columns.length))throw Error("final row shape");
 const id=Object.fromEntries(columns.map((n,i)=>[n,i])),summary=[],byF19=[];
 for(const f of [3,4,5,12,13,14]){
  const rs=rows.filter(r=>states[r[0]].originF18===f),vals=n=>[...new Set(rs.map(r=>r[id[n]]))].sort((a,b)=>a-b);
  summary.push({F18:f,rows:rs.length,F20:vals("F"),D20:vals("D"),S20:vals("S"),M20:vals("M"),K20:vals("K")});
 }
 for(let f=0;f<=18;f++){
  const ps=states.filter(p=>p.value[5]===f);if(!ps.length)continue;
  const rs=rows.filter(r=>states[r[0]].value[5]===f),vals=n=>[...new Set(rs.map(r=>r[id[n]]))].sort((a,b)=>a-b);
  byF19.push({F19:f,parent_states:ps.length,rows:rs.length,originF18:[...new Set(ps.map(p=>p.originF18))].sort((a,b)=>a-b),F20:vals("F"),D20:vals("D"),S20:vals("S")});
 }
 return{schema:"p196-seven-four-column20-exact-local-extension-v1",status:"FINITE_LOCAL_COMPUTATION_NOT_LEAN_VERIFIED",input_parent:input.parentPin,source_parent_rows:6982,parent_state_count:states.length,states,counts,columns,rows,byF18:summary,byF19,old_column18_or19_reruns:0,new_extension_runs:1,pre_filtered_cases:[],guard_scope:"SAME current S20 DoubleLowGuard; original24 transport via existing general all-guards supplier confirmed by386, still source-only actual chain",global_realization_claim:false,native_calls:0};
}
