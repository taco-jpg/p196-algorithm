function enumerateHigh17OneFourteenth(input){
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const future=new Map();
 for(const p of input.forward13){
  const key=[p.mode,p.d,p.u,p.r,p.q,p.s,...p.after_low,...p.after_back.slice(0,3)].join(",");
  if(future.has(key))continue;
  const rows=[],[ld,lu,lr,lq,ls,lv]=p.after_low,[bd,bu,br]=p.after_back;
  for(let d=0;d<=18;d++)for(let da=0;da<=1;da++)for(let ua=0;ua<=1;ua++)for(let ra=0;ra<=1;ra++)for(let qa=0;qa<=1;qa++)for(let sa=0;sa<=1;sa++)for(let va=0;va<=1;va++){
   if(Math.floor((d+da)/10)!==bd)continue;
   const dl=Math.floor((d+ld)/10),u=2*d+ld+da-10*(dl+bd);
   if(u<0||u>18||Math.floor((u+ua)/10)!==bu)continue;
   const ul=Math.floor((u+lu)/10),r=2*u+lu+ua-10*(ul+bu);
   if(r<0||r>18||Math.floor((r+ra)/10)!==br)continue;
   const rl=Math.floor((r+lr)/10),q=2*r+lr+ra-10*(rl+br);
   if(q<0||q>18)continue;
   const qb=Math.floor((q+qa)/10),ql=Math.floor((q+lq)/10),s=q+p.q+lq+qb-10*(ql+p.qback);
   if(s<0||s>18||Math.floor((s+sa)/10)!==0)continue;
   const sl=Math.floor((s+ls)/10),v=2*s+ls+sa-10*sl;
   if(v<0||v>18||Math.floor((v+va)/10)!==0||!guard(s,ls+sa,lv+va))continue;
   rows.push({d,u,r,q,s,v,after_back:[da,ua,ra,qa,sa,va],after_low:[dl,ul,rl,ql,sl,Math.floor((v+lv)/10)]});
  }
  future.set(key,{previous:{...p,after_back:[...p.after_back.slice(0,3),null,...p.after_back.slice(4)],following_q_reflected:"not fixed by retained theorem"},rows});
 }
 const joins=[],older=new Map();
 for(const p of input.older13){
  const key=[p.f12,p.m,p.k,p.j,p.c,p.b,p.f,p.current_m_back,p.after_m_low,p.after_m_back,...p.after_back,...p.after_low].join(",");
  if(older.has(key))continue;
  const outputs=[],[lk,lj,lc,lb]=p.after_low,[bk,bj,bc,bb]=p.after_back;
  for(let k=0;k<=18;k++)for(let ka=0;ka<=1;ka++)for(let ja=0;ja<=1;ja++)for(let ca=0;ca<=1;ca++)for(let ba=0;ba<=1;ba++){
   if(Math.floor((k+ka)/10)!==bk)continue;
   const kl=Math.floor((k+lk)/10),j=2*k+lk+ka-10*(kl+bk);
   if(j<0||j>18||Math.floor((j+ja)/10)!==bj)continue;
   const jl=Math.floor((j+lj)/10),c=2*j+lj+ja-10*(jl+bj);
   if(c<0||c>18||Math.floor((c+ca)/10)!==bc)continue;
   const cl=Math.floor((c+lc)/10),b=2*c+lc+ca-10*(cl+bc);
   if(b<0||b>18||Math.floor((b+ba)/10)!==bb)continue;
   const bl=Math.floor((b+lb)/10),f=2*b+lb+ba-10*(bl+bb);if(f<0||f>18)continue;
   for(let m=0;m<=18;m++)for(let ma=0;ma<=1;ma++){
    const mb=Math.floor((m+ma)/10),ml=Math.floor((m+p.after_m_low)/10);
    if(mb!==p.after_m_back||k+10*(ml+p.current_m_back)!==m+p.m+p.after_m_low+mb)continue;
    outputs.push({m,k,j,c,b,f,after_m_back:ma,after_m_low:ml,after_back:[ka,ja,ca,ba],after_low:[kl,jl,cl,bl]});
   }
  }
  older.set(key,{previous:p,rows:outputs});
  const backF=p.f>=10?1:0,d13=p.f+(p.f12===3?3:6)-9*backF;
  const a13=p.f12===3?d13:d13-2,e13=p.f12===3?d13+4:d13+3;
  for(const fut of future.values()){
   if(fut.previous.mode!==(p.f12===3?5:6)||fut.previous.d!==d13)continue;
   for(const o of outputs)for(let fa=0;fa<=1;fa++)for(let aa=0;aa<=1;aa++)for(let ea=0;ea<=1;ea++){
    const fb=Math.floor((o.f+fa)/10),fl=Math.floor((o.f+backF)/10),a=o.f+p.f+backF+fb-10*(fl+backF);
    if(a<0||a>18)continue;
    const ab=Math.floor((a+aa)/10),al=Math.floor(a/10),e=a+a13+ab-10*al;if(e<0||e>18)continue;
    if(Math.floor((a13+ab)/10)!==0)continue;
    const eb=Math.floor((e+ea)/10),el=Math.floor((e+1)/10),d=e+e13+1+eb-10*(el+1);
    for(const n of fut.rows)if(n.d===d)joins.push({f12:p.f12,f13:p.f,m13:p.m,k13:p.k,m14:o.m,k14:o.k,j14:o.j,c14:o.c,b14:o.b,f14:o.f,a14:a,e14:e,future14:n,older_after_back:o.after_back,older_after_low:o.after_low,front_back14:[fb,ab,eb],front_after_back:[fa,aa,ea],front_after_low:[fl,al,el]});
   }
  }
 }
 const uniq=[...new Map(joins.map(r=>[JSON.stringify(r),r])).values()];
 return{schema:"p196-high17-one-fourteenth-local-v1",status:"DATA_ONLY_NOT_ORBIT_WITNESS",future_profiles:[...future.values()],older_profiles:[...older.values()],joins:uniq};
}