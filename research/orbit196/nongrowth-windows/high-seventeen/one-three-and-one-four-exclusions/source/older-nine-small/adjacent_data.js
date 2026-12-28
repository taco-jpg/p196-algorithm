function enumerate(I){
 const rows=[],retained=[];let assignments=0;
 const floor=x=>Math.floor(x/10),out=(q,l)=>(q+l)%10;
 for(const profile of I.profiles){
  const delta=profile.delta;
  for(const mp of [5,14])for(let mn=0;mn<=18;mn++)
   for(let mb=0;mb<=1;mb++)for(let mbn=0;mbn<=1;mbn++)
    for(let mask=0;mask<16;mask++){
     assignments++;
     const ml=mp===5?0:1,mpback=ml;
     if(floor(mp+mb)!==mpback||floor(mn+mbn)!==mb)continue;
     const mln=floor(mn+ml),bs=[mask&1,(mask>>1)&1,(mask>>2)&1,(mask>>3)&1];
     const kl=1,jl=0,cl=0,bl=0,kb=0,jb=1,cb=delta,bb=1-delta;
     const kn=out(mn,ml)+out(mp,mb);
     if(kn>18||floor(kn+bs[0])!==kb)continue;
     const kln=floor(kn+kl),jn=out(kn,kl)+out(kn,bs[0]);
     if(jn>18||floor(jn+bs[1])!==jb)continue;
     const jln=floor(jn+jl),cn=out(jn,jl)+out(jn,bs[1]);
     if(cn>18||floor(cn+bs[2])!==cb)continue;
     const cln=floor(cn+cl),bn=out(cn,cl)+out(cn,bs[2]);
     if(bn>18||floor(bn+bs[3])!==bb)continue;
     const bln=floor(bn+bl),fn=out(bn,bl)+out(bn,bs[3]);
     const r={delta,f_previous:14+delta,m_previous:mp,m_next:mn,
      coefficients:{k:kn,j:jn,c:cn,b:bn,f:fn},
      low:{m:ml,k:kl,j:jl,c:cl,b:bl},
      back:{m:mb,k:kb,j:jb,c:cb,b:bb},
      after_low:{m:mln,k:kln,j:jln,c:cln,b:bln},
      after_back:{m:mbn,k:bs[0],j:bs[1],c:bs[2],b:bs[3]}};
     rows.push(r);if(I.future_sets[String(14+delta)].includes(fn))retained.push(r);
    }
 }
 return{assignments,compatible:rows.length,retained_count:retained.length,rows,retained};
}
function checkData(I){
 const data=enumerate(I),family_counts=Object.fromEntries(I.families.map(f=>[f.id,0]));
 for(const r of data.retained){
  const matches=I.families.filter(f=>f.f12===r.f_previous&&
   ["k","j","c","b"].every(k=>f[k]===r.coefficients[k])&&
   f.backs.every((v,i)=>v===null||v===r.after_back[["k","j","c","b"][i]])&&
   (f.fValue===undefined?r.coefficients.f===f.fOffset+r.after_back.b:r.coefficients.f===f.fValue));
  if(matches.length!==1)throw Error("family mismatch "+JSON.stringify(r));
  family_counts[matches[0].id]++;
  const ls=r.f_previous===14?[0,1,0,1]:[0,1,1,0];
  if(!["k","j","c","b"].every((q,i)=>r.after_low[q]===ls[i]))throw Error("low frame");
  if(r.after_low.m!==r.back.m||r.m_next+5!==r.coefficients.k+9*r.back.m)throw Error("M identity");
  if(r.m_next===9&&(r.m_previous!==14||r.after_back.m!==1))throw Error("M9 correlation");
 }
 if(Object.values(family_counts).some(x=>x===0))throw Error("empty advertised family");
 return{schema:"p196-high17-small-thirteenth-data-v1",status:"PASS_DATA_ONLY",assignments:data.assignments,compatible:data.compatible,retained:data.retained_count,family_counts,rows:data.retained,claim:"Necessary adjacent-carry states only; not finite symmetric realization or actual196 occurrence.",native:0};
}