function enumerate(I){
 const rows=[],retained=[];let assignments=0;
 const floor=x=>Math.floor(x/10),out=(q,l)=>(q+l)%10;
 for(const profile of I.profiles){
  const delta=profile.delta;
  for(const mp of [9,18])for(let mn=0;mn<=18;mn++)
   for(let mb=0;mb<=1;mb++)for(let mbn=0;mbn<=1;mbn++)
    for(let mask=0;mask<16;mask++){
     assignments++;
     const ml=mp===9?0:1,mpback=ml;
     if(floor(mp+mb)!==mpback||floor(mn+mbn)!==mb)continue;
     const mln=floor(mn+ml),bs=[mask&1,(mask>>1)&1,(mask>>2)&1,(mask>>3)&1];
     const kl=1,jl=1,cl=0,bl=0,kb=0,jb=delta,cb=1-delta,bb=1-delta;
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
     rows.push(r);if(I.future_union.includes(fn))retained.push(r);
    }
 }
 return{assignments,compatible:rows.length,retained_count:retained.length,rows,retained};
}