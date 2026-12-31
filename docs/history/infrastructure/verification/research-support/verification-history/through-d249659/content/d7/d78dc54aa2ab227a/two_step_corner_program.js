return function analyzeTwoStep(cornerData){
 function carries(q){const cs=[0];for(const x of q)cs.push(Math.floor((x+cs[cs.length-1])/10));return cs;}
 function next(q){const cs=carries(q),K=q.length;if(cs[K]===0)return q.map((x,i)=>(x+cs[i])%10+(x+cs[K-1-i])%10);
  const image=[q[0]%10+1];for(let i=1;i<K;i++)image.push((q[i]+cs[i])%10+(q[i-1]+cs[K-i])%10);image.push(q[K-1]%10+1);return image;}
 return [...cornerData.corners,...cornerData.free].map(row=>{const image=next(row.q),cs=carries(image),N=image.length;
  return {sourceWidth:row.R,b:row.b,c:row.c,f:row.f,image,imageLow:cs.slice(1,5),imageFar:[1,2,3,4].map(i=>cs[N-i]),requiredNgFar4Zero:cs[N-4]===0,ngMode:cs[N],ngFourHead:next(image).slice(0,4)};
 });
};