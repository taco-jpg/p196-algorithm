console.log(JSON.stringify((()=>{
const rev=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+rev(n),P=n=>10n**BigInt(n),rep=(x,n)=>Array(n).fill(x),out=[];
function idq(n){let s=String(n);return [...s].map((v,i)=>+v+ +s[s.length-1-i])}
function stride(q,t){let p=[];for(let i=0;i<q.length;i++)p.push(q[i]-(p[i-t]||0));return p}
for(let [k,d,j,x]of[[3,1,1,1],[5,1,2,4],[5,2,2,3],[7,2,4,1],[11,5,3,4],[21,2,2,2],[21,10,3,1]]){let h=(k-1)/2,t=3*h+1,r=2*k,m=2*t*j+k,X=P(k),Z=P(t),Q=P(r-1),Y=P(m),R=(X-1n)/9n,a=BigInt(x)*R,b=BigInt(9-x)*R+P(k-1)-5n*P(h+d),cs='5'.repeat(d)+'0'.repeat(k-2*d)+'5'.repeat(d),C=BigInt(cs),v=-C,N=(10n*a*Q+v)*Y*Y/10n-(b*Q+a)*Y+b-v*Q;
let s=String(N),bs=String(b).padStart(k,'0'),comp=s=>[...s].map(x=>9- +x).join(''),as=String(a),am=String(a-1n).padStart(k,'0'),lit=am+'9'.repeat(k)+comp(cs)+'9'.repeat(m-3*k)+comp(bs)+'9'.repeat(k-1)+comp(am)+'0'.repeat(m-3*k+1)+cs+'0'.repeat(k-1)+bs;if(s!==lit||s.length!==2*(m+t)||N%(Z*Z-1n))throw Error('literal');
let q=idq(N),left=rep(9,m+k),cd=[0,...[...cs].map(Number),0];left[h+d]-=5;for(let i=0;i<=k;i++)left[r-1+i]+=cd[i+1]-cd[i];left[m+h-d]+=5;left.push(...rep(18,h));if(JSON.stringify(q)!==JSON.stringify([...left,...left.slice().reverse()]))throw Error('raw');
let p=stride(q,t);if(p.slice(-t).some(z=>z!==0))throw Error('poly');p=p.slice(0,-t);if(!p.every((z,i)=>z>=0&&z<=9&&z===p[p.length-i-1]))throw Error('pal');
let A=p.reduce((n,d)=>10n*n+BigInt(d),0n),M=Z*A,y=F(N),z=F(y),qs=idq(z),prefix=[9,...rep(18,h+d-1),8];if(N===rev(N)||M===rev(M)||A!==rev(A)||JSON.stringify(idq(M))!==JSON.stringify(q)||F(M)!==y||y===rev(y)||z===rev(z)||String(y).length!==s.length||String(z).length!==s.length+1||+String(z)[String(z).length>>1]!==9||JSON.stringify(qs.slice(0,prefix.length))!==JSON.stringify(prefix))throw Error('actual');
out.push({k,d,j,x,t,r,m,width:s.length,palWidth:String(A).length,clock:'FG',centerAfterFG:18,leadingHighLength:h+d-1,prefix,rank2PlusImpossible:qs[1]>9,rank1Failure:stride(qs,1).findIndex(x=>x<0),sameNumericFirstImage:true});}
return out;})(),null,2));
