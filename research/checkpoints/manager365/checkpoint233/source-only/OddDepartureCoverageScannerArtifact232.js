function scanOddDeparture(states) {
 const natSub=(x,y)=>Math.max(0,x-y), div=(x)=>Math.floor(x/10);
 const bounded=s=>s[0]<=18&&s.slice(1).every(x=>x===0||x===1);
 const safe=s=>!(s[0]===9&&s[2]===0&&s[3]===1&&s[4]===1&&s[5]===1)&&!(s[0]===9&&s[2]===1&&s[3]===0&&s[4]===0&&s[5]===0);
 const kept=[];let considered=0;
 for(const {index,tuple:s} of states)for(let bq=0;bq<2;bq++)for(let bz=0;bz<2;bz++)for(let by=0;by<2;by++){
  considered++;
  const p=9,bp=1,q=natSub(2*p+bp,10*s[1]),ql=div(q+s[2]);
  const z=natSub(q+s[0]+s[2]+s[3],10*(ql+div(s[0]+s[3]))),zl=div(z+s[4]);
  const y=natSub(2*z+s[4]+bz,10*(zl+s[5])),yl=div(y+s[6]);
  const a=natSub(2*y+s[6]+by,10*(yl+s[7]));
  const t=[q,bp,ql,bq,zl,bz,yl,by];
  const pass=s[0]%2===1&&bounded(s)&&bounded(t)&&q<=18&&z<=18&&y<=18&&safe(s)&&safe(t)&&
    s[1]===div(p+bp)&&s[3]===div(q+bq)&&s[5]===div(z+bz)&&s[7]===div(y+by)&&
    q+10*s[1]===2*p+bp&&z+10*(ql+div(s[0]+s[3]))===q+s[0]+s[2]+s[3]&&
    y+10*(zl+s[5])===2*z+s[4]+bz&&a+10*(yl+s[7])===2*y+s[6]+by&&a>=4&&a<=8;
  if(pass)kept.push({index,s,t,p,q,z,y,a});
 }
 return {considered,kept,source_indices:[...new Set(kept.map(r=>r.index))],status:"COMPUTATIONAL_EVIDENCE_ONLY_NOT_LEAN_PROOF"};
}