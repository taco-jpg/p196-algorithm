function advanceOneFourFiveFourteen15(input){
 const H=new Function(input.engine+"return H;")();
 const hp=H.textPin(input.held_raw);
 if(hp.git_blob!==input.held_pin.git_blob||hp.sha256!==input.held_pin.sha256||hp.bytes!==input.held_pin.bytes)throw Error("held14 identity");
 const held=JSON.parse(input.held_raw);
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const guard=(a,s,t)=>a%5===0||(a%5===1&&2*s+t<=5)||(a%5===2&&s===0&&t<=1)||(a%5===4&&(s===2||(s===1&&t>=1)));
 const chosen=held.joins.filter(p=>p.f12===4&&(p.f13===5||p.f13===14));
 const states=[];
 for(const j of chosen){
  let matched=0;
  for(const g of held.older_profiles){
   const p=g.previous;if(p.f12!==4||p.f!==j.f13||p.m!==j.m13||p.k!==j.k13)continue;
   for(const o of g.rows){
    if(o.m!==j.m14||o.k!==j.k14||o.j!==j.j14||o.c!==j.c14||o.b!==j.b14||o.f!==j.f14||!eq(o.after_back,j.older_after_back)||!eq(o.after_low,j.older_after_low))continue;
    matched++;states.push({join:j,m14_back:p.after_m_back,m15_low:o.after_m_low,m15_back:o.after_m_back});
   }
  }
  if(!matched)throw Error("held join lost older carry witness");
 }
 const distinct=[...new Map(states.map(s=>[JSON.stringify(s),s])).values()];
 const futureCache=new Map(),olderCache=new Map();
 function future(p){
  const key=JSON.stringify(p);if(futureCache.has(key))return futureCache.get(key);
  const [ld,lu,lr,lq,ls,lv]=p.after_low,[bd,bu,br,bq,bs,bv]=p.after_back;
  const qbPrev=Math.floor((p.q+bq)/10),rows=[];
  for(let d=0;d<=18;d++)for(let da=0;da<=1;da++)for(let ua=0;ua<=1;ua++)for(let ra=0;ra<=1;ra++)for(let qa=0;qa<=1;qa++)for(let sa=0;sa<=1;sa++)for(let va=0;va<=1;va++){
   if(Math.floor((d+da)/10)!==bd)continue;
   const dl=Math.floor((d+ld)/10),u=2*d+ld+da-10*(dl+bd);
   if(u<0||u>18||Math.floor((u+ua)/10)!==bu)continue;
   const ul=Math.floor((u+lu)/10),r=2*u+lu+ua-10*(ul+bu);
   if(r<0||r>18||Math.floor((r+ra)/10)!==br)continue;
   const rl=Math.floor((r+lr)/10),q=2*r+lr+ra-10*(rl+br);
   if(q<0||q>18||Math.floor((q+qa)/10)!==bq)continue;
   const ql=Math.floor((q+lq)/10),s=q+p.q+lq+bq-10*(ql+qbPrev);
   if(s<0||s>18||Math.floor((s+sa)/10)!==bs)continue;
   const sl=Math.floor((s+ls)/10),v=2*s+ls+sa-10*(sl+bs);
   if(v<0||v>18||Math.floor((v+va)/10)!==bv)continue;
   rows.push({d,u,r,q,s,v,after_back:[da,ua,ra,qa,sa,va],after_low:[dl,ul,rl,ql,sl,Math.floor((v+lv)/10)],guard15:guard(s,ls+sa,lv+va)});
  }
  const out={previous:p,rows};futureCache.set(key,out);return out;
 }
 function older(st){
  const j=st.join,profile={m:j.m14,mback:st.m14_back,mlow:st.m15_low,mnextback:st.m15_back,low:j.older_after_low,back:j.older_after_back};
  const key=JSON.stringify(profile);if(olderCache.has(key))return olderCache.get(key);
  const [lk,lj,lc,lb]=profile.low,[bk,bj,bc,bb]=profile.back,rows=[];
  for(let k=0;k<=18;k++)for(let ka=0;ka<=1;ka++)for(let ja=0;ja<=1;ja++)for(let ca=0;ca<=1;ca++)for(let ba=0;ba<=1;ba++){
   if(Math.floor((k+ka)/10)!==bk)continue;
   const kl=Math.floor((k+lk)/10),jv=2*k+lk+ka-10*(kl+bk);
   if(jv<0||jv>18||Math.floor((jv+ja)/10)!==bj)continue;
   const jl=Math.floor((jv+lj)/10),c=2*jv+lj+ja-10*(jl+bj);
   if(c<0||c>18||Math.floor((c+ca)/10)!==bc)continue;
   const cl=Math.floor((c+lc)/10),b=2*c+lc+ca-10*(cl+bc);
   if(b<0||b>18||Math.floor((b+ba)/10)!==bb)continue;
   const bl=Math.floor((b+lb)/10),f=2*b+lb+ba-10*(bl+bb);
   if(f<0||f>18)continue;
   for(let m=0;m<=18;m++)for(let ma=0;ma<=1;ma++){
    if(Math.floor((m+ma)/10)!==profile.mnextback)continue;
    const ml=Math.floor((m+profile.mlow)/10);
    if(k+10*(ml+profile.mback)!==m+profile.m+profile.mlow+profile.mnextback)continue;
    rows.push({m,k,j:jv,c,b,f,mnextback:ma,mnextlow:ml,after_back:[ka,ja,ca,ba],after_low:[kl,jl,cl,bl]});
   }
  }
  const out={previous:profile,rows};olderCache.set(key,out);return out;
 }
 const joins=[];
 for(let state=0;state<distinct.length;state++){
  const st=distinct[state],p=st.join,fs=future(p.future14),os=older(st);
  const [lf,la,le]=p.front_after_low,[bf,ba,be]=p.front_after_back;
  const [pfb,pab,peb]=p.front_back14;
  for(const o of os.rows)for(let fa=0;fa<=1;fa++)for(let aa=0;aa<=1;aa++)for(let ea=0;ea<=1;ea++){
   if(Math.floor((o.f+fa)/10)!==bf)continue;
   const fl=Math.floor((o.f+lf)/10),a=o.f+p.f14+lf+bf-10*(fl+pfb);
   if(a<0||a>18||Math.floor((a+aa)/10)!==ba)continue;
   const al=Math.floor((a+la)/10),e=a+p.a14+la+ba-10*(al+pab);
   if(e<0||e>18||Math.floor((e+ea)/10)!==be)continue;
   const el=Math.floor((e+le)/10),d=e+p.e14+le+be-10*(el+peb);
   for(const n of fs.rows)if(n.d===d)joins.push({state,f13:p.f13,f14:p.f14,a14:p.a14,d14:p.future14.d,older15:o,a15:a,e15:e,future15:n,front_back15:[bf,ba,be],front_after_back:[fa,aa,ea],front_after_low:[fl,al,el]});
  }
 }
 const summary={held_joins:chosen.length,linked_states:distinct.length,future_profiles:futureCache.size,older_profiles:olderCache.size,joins_before_guard15:joins.length,joins_after_guard15:joins.filter(x=>x.future15.guard15).length,branches:{}};
 for(const f13 of[5,14])for(const f14 of[2,3,11,12]){
  const rs=joins.filter(x=>x.f13===f13&&x.f14===f14),good=rs.filter(x=>x.future15.guard15);
  const vals=(ys,key)=>[...new Set(ys.map(key))].sort((a,b)=>a-b);
  summary.branches[f13+","+f14]={all:rs.length,guarded:good.length,f15:vals(good,x=>x.older15.f),a15:vals(good,x=>x.a15),e15:vals(good,x=>x.e15),d15:vals(good,x=>x.future15.d),k15:vals(good,x=>x.older15.k),m15:vals(good,x=>x.older15.m)};
 }
 return {schema:"p196-root370-one-four-five-fourteen-column15-local-v1",status:"NEW_COLUMN15_DATA_ONLY_NOT_GLOBAL_ORBIT_WITNESS",held14:input.held_pin,old_producer_replayed:false,summary,states:distinct,future_profiles:[...futureCache.values()],older_profiles:[...olderCache.values()],joins};
}