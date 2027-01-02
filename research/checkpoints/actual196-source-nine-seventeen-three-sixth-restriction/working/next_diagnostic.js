function nextColumn(){
const out=[];
for(const s5 of [1,6,10,15]){
 const p5=(s5===1||s5===10)?4:9,sl=Math.floor(s5/10),pl=Math.floor((p5+1)/10);
 for(let s=0;s<=18;s++)for(let sn=0;sn<2;sn++)for(let pn=0;pn<2;pn++)for(let rn=0;rn<2;rn++)for(let qn=0;qn<2;qn++){
 const sh=Math.floor((s+sn)/10),p=(s+sl)%10+(s5+sh)%10;
 if(Math.floor((p+pn)/10)!==0)continue;
 const r=(p+pl)%10+(p+pn)%10;
 if(Math.floor((r+rn)/10)!==0)continue;
 const q=r+(r+rn)%10,qh=Math.floor((q+qn)/10),b=(q+1)%10+(18+qh)%10;
 if(b<14||q>18)continue;
 for(let bn=0;bn<2;bn++)for(let cn=0;cn<2;cn++){
 if(Math.floor((b+bn)/10)!==1)continue;
 const c=(b+1)%10+(b+bn)%10;
 if(Math.floor((c+cn)/10)!==1)continue;
 const d=c%10+(c+cn)%10;if(d>9)continue;
 out.push({s5,s,sn,p,pn,r,rn,q,qn,qh,b,bn,c,cn,d});
 }}
}
return{qualification:"Necessary exact local carry/emission constraints only, not a physical row or Lean verification.",count:out.length,byCase:[1,6,10,15].map(s5=>({s5,count:out.filter(x=>x.s5===s5).length,s6:[...new Set(out.filter(x=>x.s5===s5).map(x=>x.s))]})),assignments:out};
}