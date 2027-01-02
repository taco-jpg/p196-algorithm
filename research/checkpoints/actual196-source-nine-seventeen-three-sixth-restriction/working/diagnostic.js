function diagnostic(){
 const outgoing=[];
 for(let s=0;s<=18;s++)for(let shn=0;shn<2;shn++)for(let pn=0;pn<2;pn++)for(let rn=0;rn<2;rn++)for(let qn=0;qn<2;qn++){
 const sh=Math.floor((s+shn)/10),p=s%10+3+sh;
 if(Math.floor((p+pn)/10)!==0)continue;
 const r=(p+1)%10+(p+pn)%10;
 if(Math.floor((r+rn)/10)!==0)continue;
 const q=r+(r+rn)%10,qh=Math.floor((q+qn)/10),b=q%10+5+qh;
 if(q>18||!(b===9||b>=14))continue;
 outgoing.push({s,shn,sh,p,pn,r,rn,q,qn,qh,b});
 }
 const upstream=[];
 for(let u=0;u<=18;u++)for(let un=0;un<2;un++)for(let vn=0;vn<2;vn++)for(let xn=0;xn<2;xn++)for(let yn=0;yn<2;yn++){
 if(Math.floor((u+un)/10)!==1)continue;
 const v=u%10;
 if(Math.floor((v+vn)/10)!==0)continue;
 const x=(v+1)%10+(v+vn)%10;
 if(Math.floor((x+xn)/10)!==0)continue;
 const y=(x+1)%10+(x+xn)%10;
 if(Math.floor((y+yn)/10)!==1)continue;
 const s=y%10+(y+yn)%10;
 if(s>18)continue;
 upstream.push({u,un,v,vn,x,xn,y,yn,s});
 }
 return{qualification:"Necessary scalar assignments only; no physical rows, orbit witness, or Lean verification.",outgoing,upstream,shared:[...new Set(outgoing.map(x=>x.s))].filter(x=>upstream.some(y=>y.s===x))};
}