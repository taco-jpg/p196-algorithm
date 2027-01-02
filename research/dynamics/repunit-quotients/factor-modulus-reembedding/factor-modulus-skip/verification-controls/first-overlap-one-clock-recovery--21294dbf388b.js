const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+R(n);
function folded(n){let s=String(n),q=[];for(let i=0;i<s.length>>1;i++)q.push(+s[i]+ +s[s.length-1-i]);return [q,s.length%2?2*+s[s.length>>1]:null,s.length]}
function ranks(n,p){let [q,c,L]=folded(n),out=[];for(let r=p+1;r<L;r++){let a=L-r;if(a<1||a>q.length)continue;if(c!==null&&c!==18)continue;if(q.slice(a).some(x=>x!==18))continue;if(q.slice(0,a).every((x,i)=>x+q[a-1-i]===18))out.push(r)}return out}
let tested=0,recovered=0;
for(let p=2;p<=8;p++){const Q=10n**BigInt(p),k=p>>1;function rec(ds){if(ds.length<k){for(let x=-9;x<=9;x++)rec([...ds,x]);return}
let E=0n;for(let i=0;i<k;i++)E+=BigInt(ds[i])*(10n**BigInt(p-1-i)-10n**BigInt(i));if(E<=0n)return;let N=(Q-1n)*(Q+E+1n),Y=F(N);tested++;assert.deepEqual(ranks(N,p),[]);
let rs=ranks(Y,p);if(rs.length){recovered++;assert.deepEqual(rs,[p+1]);assert.equal(String(Y).length,String(N).length);let [q,c]=folded(Y);assert.deepEqual(q,[10,...Array(p-2).fill(9),8]);assert.equal(c,18);assert.equal(F(Y),11n*Q/10n*(10n*Q-1n));}
}rec([])}
console.log('PASS '+tested+' positive first-overlap skews; '+recovered+' canonical one-flat recoveries only.');
