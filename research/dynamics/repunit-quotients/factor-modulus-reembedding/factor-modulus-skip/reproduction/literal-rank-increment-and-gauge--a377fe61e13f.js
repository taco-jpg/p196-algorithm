// Exact independently verified compiler body: 54a3b1e890d460aa2a864cd04b38df65d3efac9e
const result = (() => {

const rv=(x,k=0)=>BigInt(String(x).padStart(k,"0").split("").reverse().join(""));
function test(p,a,b){
 let Q=10n**BigInt(p),J=10n*Q,r=p+1,u=r*a,w=r*b+1,X=Q**BigInt(u),Y=Q**BigInt(w),D=BigInt("2"+"4".repeat(p/2-1)+"5".repeat(p/2-1)+"8"),A=11n*(D-1n),B=11n*(Q-D),C=11n*D,N2=A*X*X*Y+B*X*Y+C*X-C,N3=N2+rv(N2),N4=N3+rv(N3),N5=N4+rv(N4),E=[A+rv(J-C,p+1)+1n,B+rv(C-1n,p+1)-J,C+rv(B,p+1),rv(A,p+1)-C],F=[E[0]+rv(E[3],p+1),E[1]+rv(E[2],p+1),E[2]+rv(E[1],p+1),E[3]+rv(E[0],p+1)];
 let [AA,BB,CC,DD]=F,S=k=>(J**BigInt(k)-1n)/(J-1n),H=Q*AA*S(p*(2*a+b))+Q*BB*S(p*(a+b))+CC*S(p*a)+(11n*Q/5n-1n);
 let chk=[N4===AA*X*X*Y+BB*X*Y+CC*X+DD,AA+BB===22n*(Q-1n),CC+DD===99n*Q/5n,N4%(J-1n)===0n,N4/(J-1n)-1n===H,String(N4).length%r===r-1,String(N5).length===String(N4).length+1,[N2,N3,N4,N5].every(x=>rv(x)!==x)];
 if(chk.some(x=>!x))throw Error(JSON.stringify({p,a,b,chk}));
 let d=Array.from(String(N5),Number),q=d.slice(0,d.length>>1).map((v,i)=>v+d[d.length-1-i]),t=p/2-3,Hraw;
 if(p===4)Hraw=[9,13,3,10,9,10,1];else if(p===6)Hraw=[9,11,3,0,18,10,11,10,1];else if(p===8)Hraw=[9,11,2,2,1,17,16,11,11,10,1];else Hraw=[9,11,2,1,...Array(t-2).fill(2),3,1,17,15,...Array(t-2).fill(16),17,11,11,10,1];
 let M=Hraw.slice().reverse();M[1]-=6;M[2]-=1;M[3]+=5;let offset=p*u-1,expected=Array(q.length).fill(0);Hraw.forEach((v,i)=>expected[i]=v);M.forEach((v,i)=>expected[offset+i]=v);
 if(d.length%2||d.length%r||q.some((v,i)=>v!==expected[i]))throw Error("raw caps");
 let V=[27,17,...Array(p-2).fill(18),28],T=Array(r).fill(0),low=Array(r).fill(0),high=Array(r).fill(0),P=[],phi=i=>p-i;
 for(let i=0;i<q.length;i++){let aa=i%r,bb=phi(aa),lo=Math.max(0,q[i]-9),hi=Math.min(9,q[i]-(i===0?1:0)),j=Math.min(aa,bb);
  if(aa===bb){T[j]+=q[i];P.push({i,aa,bb,lo,hi});continue}
  T[j]+=q[i];if(aa===j){low[j]+=lo;high[j]+=hi}else{low[j]+=q[i]-hi;high[j]+=q[i]-lo}
  P.push({i,aa,bb,lo,hi});
 }
 let rem=V.map((v,i)=>v-low[i]);
 for(let j=0;j<r;j++)if(j<=phi(j)){if(j===phi(j)){if(T[j]!==V[j])throw Error("fixed residue")}else if(T[j]!==V[j]+V[phi(j)]||V[j]<low[j]||V[j]>high[j])throw Error("pair feasibility")}
 let out=Array(d.length).fill(0);
 for(let {i,aa,bb,lo,hi} of P){let j=Math.min(aa,bb),x=lo;if(aa!==bb){let z=Math.min(rem[j],hi-lo);rem[j]-=z;x=aa===j?lo+z:hi-z}out[i]=q[i]-x;out[d.length-1-i]=x}
 let Ntilde=BigInt(out.join(""));
 let VV=Array(r).fill(0);out.slice().reverse().forEach((v,i)=>VV[i%r]+=v);
 if(VV.some((v,i)=>v!==V[i])||Ntilde%(J-1n)||rv(Ntilde)===Ntilde||String(Ntilde).length!==d.length||Ntilde+rv(Ntilde)!==N5+rv(N5))throw Error("gauge");
 return {p,a,b,u,w,width:d.length,H:Hraw,M,V,Ntilde:String(Ntilde),N5:String(N5)};
}
let out=[];for(let p=4;p<=20;p+=2)for(let a of [1,3])for(let b of [1,3])out.push(test(p,a,b));return {n:out.length,first:out[0],last:out.at(-1)};
})();
console.log(JSON.stringify(result, null, 2));
