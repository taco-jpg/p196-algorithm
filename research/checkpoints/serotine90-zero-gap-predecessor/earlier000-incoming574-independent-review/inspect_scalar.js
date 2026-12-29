
function incoming574Scalar(){
 const out=[];
 for(let g=0;g<2;g++)for(let a=0;a<=18;a++)for(let b=0;b<=18;b++)for(let c=0;c<=18;c++)
 for(let B1=0;B1<2;B1++)for(let B2=0;B2<2;B2++)for(let B3=0;B3<2;B3++){
  const l1=Math.floor(a/10),l2=Math.floor((b+l1)/10),l3=Math.floor((c+l2)/10);
  if(g!==Math.floor((a+B1)/10)||B1!==Math.floor((b+B2)/10)||B2!==Math.floor((c+B3)/10))continue;
  const emitted=g?[a%10+1,(b+l1)%10+(a+B1)%10,(c+l2)%10+(b+B2)%10]:
    [a%10+(a+B1)%10,(b+l1)%10+(b+B2)%10,(c+l2)%10+(c+B3)%10];
  if(emitted.join(",")==="5,7,4")out.push({g,source:[a,b,c],low:[l1,l2,l3],back:[B1,B2,B3]});
 }
 return out;
}
