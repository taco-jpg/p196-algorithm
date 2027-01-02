(()=>{const P=n=>10n**BigInt(n),R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n),out=[];
for(let s of[4,5,6,10,20,100]){let r=2*s,a=r-2,H=55n*(P(r)-1n),N=P(a)*H,Y=F(N),A=F(Y);if(A!==2n*N||N===R(N)||Y===R(Y)||A===R(A))throw Error('homothety');
let C=11n*(P(s)-1n),CS='10'+'9'.repeat(s-2)+'89',CR='98'+'9'.repeat(s-2)+'01',Q=C*(P(2*s-1)+9n),M=P(s)*Q,AS=String(A),MS=String(M),Z=F(A);if(String(C)!==CS||String(R(C))!==CR||R(C)!==9n*C||String(Q)!==CS+'0'.repeat(s-3)+CR||Q!==R(Q)||A!==11n*P(2*s-1)*(P(2*s)-1n)||Z!==F(M)||Z!==11n*(P(2*s)-1n)*(P(2*s-1)+9n)||M===R(M)||Z===R(Z)||AS.length!==4*s+1||MS.length!==AS.length||String(Z).length!==AS.length)throw Error('pal alias');
const raw=s=>[...s].map((d,i)=>+d+ +s[s.length-1-i]);if(JSON.stringify(raw(AS))!==JSON.stringify(raw(MS)))throw Error('raw');
out.push({s,sourceWidth:String(N).length,homothetyImageWidth:AS.length,palRank:s,palWidth:String(Q).length,sameNumericNext:true,clock:'F'});}
return out;})()