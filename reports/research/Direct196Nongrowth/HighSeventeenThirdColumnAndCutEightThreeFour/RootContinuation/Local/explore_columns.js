function enumerateHigh17Third(input) {
 const out=[];
 for(const mode of input.modes)
 for(const priorM of mode.mPrev)
 for(let m=0;m<=18;m++)
 for(let mb=0;mb<=1;mb++)
 for(let mba=0;mba<=1;mba++){
  const ml=+(priorM>=10), mpb=+(priorM>=10), mn=+(m+ml>=10);
  const k=m+priorM+ml+mb-10*(mn+mpb);
  if(k<0||k>18||Math.floor((priorM+mb)/10)!==mpb||Math.floor((m+mba)/10)!==mb) continue;
  // The reflected bit of M at the new column is mb; its predecessor bit is fixed by priorM.
  for(let kb2=0;kb2<=1;kb2++)
  for(let jb2=0;jb2<=1;jb2++)
  for(let cb2=0;cb2<=1;cb2++)
  for(let bb2=0;bb2<=1;bb2++){
   const values=[k], backs=[kb2,jb2,cb2,bb2]; let valid=true;
   for(let r=0;r<4;r++){
    const q=values[r], lo=mode.low[r], back=mode.back[r], after=backs[r];
    if(q<0||q>18||Math.floor((q+after)/10)!==back){valid=false;break;}
    values.push(2*q+lo+after-10*(Math.floor((q+lo)/10)+back));
   }
   if(valid&&input.allowed.includes(values[4])) out.push({branch:mode.name,priorM,m,mBack:mb,mAfterBack:mba,columns:values,afterBacks:backs});
  }
 }
 return {status:"COMPUTATIONAL_LOCAL_RELAXATION_ONLY",input,records:out,count:out.length};
}