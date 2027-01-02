(()=>{
const rev=(n,m=String(n).length)=>BigInt(String(n).padStart(m,'0').split('').reverse().join(''));
const p10=n=>10n**BigInt(n),assert=(x,m)=>{if(!x)throw Error(m)};
function trial(Pstr,k,t){
 const P=BigInt(Pstr),b=Pstr.length,T=p10(b),Q=p10(k),r=2*k+t,M=p10(r)-1n,n=r/b,d=+Pstr[0]-+Pstr.at(-1),H0=P-rev(P);
 assert(k%b===0&&t%b===0&&k>=2*t&&b>=2&&t>=b&&d>=2&&d<=7&&+Pstr.at(-1)>=1,'params');
 const Rgeo=M/(T-1n),c=p10(b-1)+1n,mid=n%2?T**BigInt((n-1)/2):T**BigInt(n/2)+T**BigInt(n/2-1),delta=c*mid;
 const A0=P*Rgeo-delta,N0=(Q*Q-1n)*A0,U=11n*Q*Q/10n+H0*(Q*Q-1n)/(T-1n),V=M*U;
 assert(A0-rev(A0)===H0*Rgeo&&N0%M!==0n&&N0+rev(N0)===V&&String(N0).length===4*k+t&&N0!==rev(N0)&&V!==rev(V)&&String(V).length===4*k+t+1,'minus/target');
 let ds=[...Pstr].reverse().map((v,i)=>+v-+Pstr[i]),dd=Array.from({length:k},(_,i)=>ds[i%b]);dd[0]--;dd[k-1]++;
 assert(dd.every((x,i)=>x+dd[k-1-i]===0&&Math.abs(x)<=9),'anti');
 let ref=dd.map(x=>9+x),q=ref.slice().reverse(),B0=Array(k),C0=Array(k);
 for(let i=0;i<k;i++){let a=Math.min(9,q[i]);if(i===0)a=q[i]-9;if(i===k-1)a=0;B0[k-1-i]=a;C0[i]=q[i]-a}
 let index=b-1,j=k-1-index,change=B0[j]>0&&C0[index]<9?-1:1,found=null;
 for(let f=0;f<2;f++)for(let g=0;g<2;g++){
   let bs=B0.slice(),cs=C0.slice();bs[k-1]+=f;cs[0]-=f;bs[j]+=g*change;cs[index]-=g*change;
   if([...bs,...cs].some(x=>x<0||x>9))continue;
   let B=BigInt(bs.slice().reverse().join('')),C=BigInt(cs.slice().reverse().join('')),A=B*p10(r)+(p10(r)-Q)+C,N=(Q+1n)*A;
   if(N%M===0n||N===N0)continue;
   assert(A+rev(A)===M*(11n*Q/10n+H0*(Q-1n)/(T-1n))&&N+rev(N)===V&&N!==rev(N)&&String(N).length===4*k+t,'plus');
   let digits=String(A).split('').reverse().map(Number),carry=0,bits="";
   for(let i=0;i<r+2*k;i++){carry=((digits[i]||0)+(digits[i-k]||0)+carry)/10|0;bits+=String(carry)}
   assert(carry===0&&bits==="0".repeat(k)+"1".repeat(r)+"0".repeat(k),'plus tape');
   let ad=String(A0).split('').reverse().map(Number),borrow=0,bb="";
   for(let i=0;i<r+2*k;i++){borrow=+((ad[i-2*k]||0)-(ad[i]||0)-borrow<0);bb+=String(borrow)}
   assert(borrow===0&&bb==="1".repeat(r)+"0".repeat(2*k),'minus tape');
   found={P:Pstr,b,k,t,r,n,parity:n%2,sourceWidth:String(N).length,targetWidth:String(V).length,V:String(V),N:String(N),N0:String(N0)};
 }
 assert(found!==null,'split');return found
}
const cases=[["31",8,4],["72",12,6],["624",18,6],["832",18,9],["7263",24,12],["81234",30,15],["741253",36,12],["31",36,8],["72",36,16],["31",36,18],["624",36,12],["31",100,32]];
const out=cases.map(([P,k,t])=>trial(P,k,t));return{checks:out.length,even:out.filter(x=>!x.parity).length,odd:out.filter(x=>x.parity).length,rows:out.map(({V,N,N0,...x})=>x),examples:out.slice(0,2)};
})()