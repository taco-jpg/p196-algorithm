console.log(JSON.stringify((()=>{
const rev=(n,m=String(n).length)=>BigInt(String(n).padStart(m,'0').split('').reverse().join(''));
function build(k,j){
 let r=1,L=[];for(let i=0;i<20;i++){L.push([r,[-1,0,1]]);for(let a=1;a<j;a++)L.push([r+a*k,[-1,1]])}
 for(let i=0;i<9;i++)for(let a=1;a<j;a++)L.push([r+a*k,[0]]);
 for(let a=1;a<j;a++)L.push([a*k,[0]]);
 if(L.length!==30*j-10)throw Error("count");
 let P=4*j*k*(L.length+2),ones=new Set([0,P]),marks=new Set([0,P]),intervals=[[0,0],[P,P]];
 for(let t=0;t<L.length;t++){let[res,pat]=L[t],e=2*j*k*(t+1)+res,lo=Math.min(...pat),hi=Math.max(...pat);for(let a of pat){if(ones.has(e+a)||ones.has(P-e-a))throw Error("overlap");ones.add(e+a);ones.add(P-e-a)}
 marks.add(e+hi);marks.add(P-e-lo);intervals.push([e+lo,e+hi],[P-e-hi,P-e-lo]);}
 intervals.sort((a,b)=>a[0]-b[0]);for(let i=0;i<intervals.length;i++){if(intervals[i][1]-intervals[i][0]>=k||(i&&intervals[i][0]-intervals[i-1][1]<=k))throw Error("cluster separation")}
 const pow=e=>10n**BigInt(e),Q=pow(k),M=Q-1n,M2=pow(j*k)-1n,R=M2/M,W=[...ones].reduce((x,e)=>x+pow(e),0n),C=[...marks].reduce((x,e)=>x+pow(e),0n),D=W-C;
 const X=(9n*W+11n*C)/10n,N=M*W,V=M*X;
 if(W!==rev(W)||D%10n||X!==2n*C+9n*(D/10n)||!/^[029]+$/.test(String(X)))throw Error("bad quotient");
 if((10n*W-1111n)%R||W%R===0n||X%R||N%M2===0n||V%M2)throw Error("bad rank");
 if(N===rev(N)||V===rev(V)||N+rev(N)!==V||String(N).length!==P+k||String(V).length!==P+k+1)throw Error("literal");
 let borrow=0,bs="";for(let i=0;i<=P+k;i++){let ai=+ones.has(i-k)-+ones.has(i);borrow=+(ai-borrow<0);if(i<P+k)bs+=String(borrow);}
 if(borrow)throw Error("borrow final");let b=BigInt(bs);
 if(b!==(M/9n)*C)throw Error("borrow identity");
 const payload=V/M2;
 return{k,j,L:L.length,P,sourceWidth:String(N).length,targetWidth:String(V).length,sourceRem:(W%R).toString(),rankMultiplier:j,quotientWidth:String(payload).length,quotientHead:String(payload).slice(0,20),quotientTail:String(payload).slice(-20)};
}
 let checks=[];for(let [k,j]of [[4,2],[4,3],[4,5],[5,3],[7,2],[9,4],[17,3],[20,2]])checks.push(build(k,j));
 return{checks};
})(),null,2));
