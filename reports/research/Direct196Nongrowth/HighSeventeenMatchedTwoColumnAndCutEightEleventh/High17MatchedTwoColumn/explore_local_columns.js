function exploreHigh17MatchedTwoColumns(){
 const rows=[],stage={m:0,k:0,j:0,c:0,b:0,accepted:0};
 const ng=(v,l,br,bn)=>{const ln=Math.floor((v+l)/10);return {value:2*v+l+bn-10*(ln+br),lowNext:ln};};
 const inside=v=>v>=0&&v<=18;
 for(const mp of[6,15])for(let mi=0;mi<=18;mi++)for(let mn=0;mn<=18;mn++)for(let mb2=0;mb2<=1;mb2++){
  stage.m++;const ml=mp===6?0:1,mbp=ml,ml1=Math.floor((mi+ml)/10),ml2=Math.floor((mn+ml1)/10),mb1=Math.floor((mn+mb2)/10),mb0=Math.floor((mi+mb1)/10);
  const ki=mi+mp+ml+mb0-10*(ml1+mbp),kn=mn+mi+ml1+mb1-10*(ml2+mb0);if(!inside(ki)||!inside(kn))continue;
  for(let kb2=0;kb2<=1;kb2++){
   const kb1=Math.floor((kn+kb2)/10);if(Math.floor((ki+kb1)/10)!==1)continue;stage.k++;
   const ji=ng(ki,0,1,kb1),jn=ng(kn,ji.lowNext,kb1,kb2);if(!inside(ji.value)||!inside(jn.value))continue;
   for(let jb2=0;jb2<=1;jb2++){
    const jb1=Math.floor((jn.value+jb2)/10);if(Math.floor((ji.value+jb1)/10)!==0)continue;stage.j++;
    const ci=ng(ji.value,1,0,jb1),cn=ng(jn.value,ci.lowNext,jb1,jb2);if(!inside(ci.value)||!inside(cn.value))continue;
    for(let cb2=0;cb2<=1;cb2++){
     const cb1=Math.floor((cn.value+cb2)/10);if(Math.floor((ci.value+cb1)/10)!==1)continue;stage.c++;
     const bi=ng(ci.value,0,1,cb1),bn=ng(cn.value,bi.lowNext,cb1,cb2);if(!inside(bi.value)||!inside(bn.value))continue;
     for(let bb2=0;bb2<=1;bb2++){
      const bb1=Math.floor((bn.value+bb2)/10);if(Math.floor((bi.value+bb1)/10)!==1)continue;stage.b++;
      const fi=ng(bi.value,1,1,bb1),fn=ng(bn.value,fi.lowNext,bb1,bb2);
      if(fi.value!==0||![9,18].includes(fn.value))continue;
      stage.accepted++;rows.push({mp,mi,mn,mb2,mLow:[ml,ml1,ml2],mBack:[mbp,mb0,mb1,mb2],k:[ki,kn],j:[ji.value,jn.value],c:[ci.value,cn.value],b:[bi.value,bn.value],f:[fi.value,fn.value],lowNext:[ji.lowNext,ci.lowNext,bi.lowNext,fi.lowNext],backNext:[kb1,jb1,cb1,bb1],backSecond:[kb2,jb2,cb2,bb2]});
     }
    }
   }
  }
 }
 return {schema:"p196-high17-matched-two-column-local-data-v1",status:"DATA_ONLY",scope:"Two adjacent coefficient columns under the exact stated low/back/growth maps; no finite word or actual196 realization and no exhaustive global P196 claim.",stage,rows,globalConclusion:false,native:0};
}
