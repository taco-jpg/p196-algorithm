console.log(JSON.stringify((()=>{
const rev=(n,m=String(n).length)=>BigInt(String(n).padStart(m,'0').split('').reverse().join(''));
function test(Pstr,k){
 const P0=BigInt(Pstr),t=Pstr.length,T=10n**BigInt(t),Q=10n**BigInt(k),s=2*k+t,M=10n**BigInt(s)-1n,m=2*k/t,d=+Pstr[0]-+Pstr.at(-1),H0=P0-rev(P0);
 if(k%t||k<2*t||d<2||d>7||+Pstr.at(-1)<1)throw Error("params");
 let R=M/(T-1n),A0=P0*R-(10n**BigInt(t-1)+1n)*T**BigInt(m/2),N0=(Q*Q-1n)*A0,U=11n*Q*Q/10n+H0*(Q*Q-1n)/(T-1n),V=M*U;
 if(A0-rev(A0)!==H0*R||N0%M===0n||N0+rev(N0)!==V||String(N0).length!==4*k+t||N0===rev(N0)||V===rev(V)||String(V).length!==4*k+t+1)throw Error("minus");
 let ds=[...Pstr].reverse().map((v,i)=>+v-+Pstr[i]),delta=Array.from({length:k},(_,i)=>ds[i%t]);delta[0]--;delta[k-1]++;
 if(delta.some((x,i)=>x+delta[k-1-i]!==0||Math.abs(x)>9))throw Error("outer anti");
 let ref=delta.map(x=>9+x),q=ref.slice().reverse(),Bout=Array(k),Cout=Array(k);
 for(let i=0;i<k;i++){let a=Math.min(9,q[i]);if(i===0)a=q[i]-9;if(i===k-1)a=0;Bout[k-1-i]=a;Cout[i]=q[i]-a}
 let index=t-1;if(!(q[index]>0&&q[index]<18)||index===0||index===k-1)throw Error("inner bit");
 let j=k-1-index,change=Bout[j]>0&&Cout[index]<9?-1:1;
 let found;
 for(let f=0;f<2;f++)for(let g=0;g<2;g++){
 let b=Bout.slice(),c=Cout.slice();b[k-1]+=f;c[0]-=f;b[j]+=g*change;c[index]-=g*change;
 if([...b,...c].some(x=>x<0||x>9))continue;
 let B=BigInt(b.slice().reverse().join('')),C=BigInt(c.slice().reverse().join(''));
 let A=B*10n**BigInt(s)+(10n**BigInt(s)-Q)+C,N=(Q+1n)*A;
 if(N%M===0n||N===N0)continue;
 let H=(A+rev(A))/M,expectedH=11n*Q/10n+H0*(Q-1n)/(T-1n);
 if(A+rev(A)!==M*expectedH||H!==expectedH||N+rev(N)!==V||N===rev(N)||String(N).length!==4*k+t)throw Error("plus");
 let digits=String(A).split('').reverse().map(Number),carry=0,bits="";
 for(let i=0;i<s+2*k;i++){carry=((digits[i]||0)+(digits[i-k]||0)+carry)/10|0;bits+=String(carry)}
 if(carry||bits!=="0".repeat(k)+"1".repeat(s)+"0".repeat(k))throw Error("plus carry");
 let ad=String(A0).split('').reverse().map(Number),borrow=0,bb="";
 for(let i=0;i<4*k+t;i++){borrow=+((ad[i-2*k]||0)-(ad[i]||0)-borrow<0);if(i<4*k+t-1)bb+=String(borrow)}
 if(borrow||bb!=="1".repeat(s)+"0".repeat(2*k-1))throw Error("minus borrow");
 found={P:Pstr,t,k,r:s,d,H0:String(H0),plusB:String(B),plusC:String(C).padStart(k,'0'),minusCoefficient:String(A0),sourceWidth:String(N).length,targetWidth:String(V).length,sharedU:String(U),plusRem:String(N%M),minusRem:String(N0%M)};
 break
 }
 if(!found)throw Error("no split");return found;
}
return{checks:[["31",4],["72",8],["624",6],["832",9],["7263",8],["81234",10],["741253",12]].map(([P,k])=>test(P,k))};
})()));
