const assert=require('node:assert/strict');
const data={"prefix":[5,4,6],"loop":[2,8,-9,0,9,1,7,3,5,5,3,7,1,9,0,-9,8,2,6,4,4,6],"suffix":[2,8,-9],"prefixH":[0,0],"loopH":[0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0],"suffixH":[0,-1,0],"head":[0,1,1,0,1],"terminal":[[0,1,1,0,8],[0,1,1,0,8],0,0,1,2],"prefixStates":[[[0,1,1,0,1],[0,0,1,1,9],0,-1,5,0],[[0,1,1,0,9],[0,0,1,1,8],0,-1,4,1],[[1,0,0,1,1],[1,0,0,1,1],0,-1,6,2]],"loopStates":[[[1,0,0,1,1],[1,0,0,1,1],0,-1,6,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,2,2],[[1,0,0,1,1],[1,0,0,1,1],-1,-1,7,2],[[0,1,1,0,8],[0,1,1,0,8],0,0,1,2],[[1,0,0,1,1],[1,0,0,1,1],0,0,0,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,9,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,1,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,7,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,3,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,5,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,5,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,3,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,7,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,1,2],[[1,0,0,1,1],[1,0,0,1,1],-1,-1,8,2],[[0,1,1,0,8],[0,1,1,0,8],-1,-1,9,2],[[1,0,0,1,1],[1,0,0,1,1],0,0,1,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,8,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,2,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,6,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,4,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,4,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,6,2]],"suffixStates":[[[1,0,0,1,1],[1,0,0,1,1],0,-1,6,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,2,2],[[1,0,0,1,1],[1,0,0,1,1],-1,-1,7,2],[[0,1,1,0,8],[0,1,1,0,8],0,0,1,2]],"p0":13,"pIncrement":44,"suffix2":[2,8,-9,0,9,1,7,3,5,5,3,7,1,9],"suffix2H":[0,-1,0,0,0,0,0,0,0,0,0,0,0,-1],"suffix2States":[[[1,0,0,1,1],[1,0,0,1,1],0,-1,6,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,2,2],[[1,0,0,1,1],[1,0,0,1,1],-1,-1,7,2],[[0,1,1,0,8],[0,1,1,0,8],0,0,1,2],[[1,0,0,1,1],[1,0,0,1,1],0,0,0,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,9,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,1,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,7,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,3,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,5,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,5,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,3,2],[[1,0,0,1,1],[1,0,0,1,1],0,-1,7,2],[[0,1,1,0,8],[0,1,1,0,8],0,-1,1,2],[[1,0,0,1,1],[1,0,0,1,1],-1,-1,8,2]],"terminal2":[[1,0,0,1,1],[1,0,0,1,1],-1,-1,8,2]};
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function physical(P,q,y,N){
 const [l,h,L,H,d]=P,[ll,j,LL,J,D]=N;
 const low=+(q+l>=10),high=+(q+j>=10);
 assert.equal(ll,low);assert.equal(h,high);
 const r=2*q+l+j-10*(ll+h);
 assert(r>=0&&r<=18);
 assert.equal(LL,+(r+L>=10));assert.equal(H,+(r+J>=10));
 assert.equal(y,d+r+L-10*LL);assert.equal(D,r+J-10*H);
}
function checkSegment(states,delta,borrow){
 assert.equal(states.length,delta.length+1);
 for(let i=0;i<delta.length;i++){
   const [left,right,h,l,a,s]=states[i],[L,R,H,B,A,S]=states[i+1],x=delta[i];
   assert.equal(H,borrow[i]);assert([0,-1].includes(h)&&[0,-1].includes(l)&&[0,-1].includes(H)&&[0,-1].includes(B));
   const e=x+H-10*h,f=-x+l-10*B;
   assert(e>=0&&e<=9&&f>=0&&f<=9);assert.equal(A,e);
   const q=9+a-f,y=s===0?1:s===1?10:9;
   assert(q>=0&&q<=18);if(s===0)assert.equal(q,9);if(s===1)assert.equal(q,10);
   assert.equal(S,Math.min(2,s+1));
   physical(left,q,y,L);physical(R,18-q,18-y,right);
 }
}
const first=data.prefixStates[0];
assert.deepEqual(first[1],[0,0,1,1,9]);
physical([0,0,0,1,1],5,2,first[0]);
assert.equal(first[2],0);assert.equal(first[3],-1);assert.equal(first[4],5);assert.equal(first[5],0);
// outer E signed pair delta5 with initial borrow0, high inner borrow0, low inner borrow-1, digits5,5.
checkSegment(data.prefixStates,data.prefix.slice(1),data.prefixH);
checkSegment(data.loopStates,data.loop,data.loopH);
checkSegment(data.suffixStates,data.suffix,data.suffixH);
checkSegment(data.suffix2States,data.suffix2,data.suffix2H);
const cut=data.prefixStates.at(-1);
assert(same(cut,data.loopStates[0])&&same(cut,data.loopStates.at(-1))&&same(cut,data.suffixStates[0])&&same(cut,data.suffix2States[0]));
function terminal(t){const [left,right,h,l,a,s]=t;assert.equal(h,l);assert.equal(s,2);
 const e=l-10*h;assert(e===0||e===9);const q=9+a-e;
 const mid= q===10?[1,0,0,1,1]:[0,1,1,0,8];
 physical(left,q,9,mid);physical(mid,18-q,9,right);
}
terminal(data.terminal);terminal(data.terminal2);
// True input center8, first F with lF_p=0,hF_p=0 gives c'=16;
// second G with lG_p=1,hG_p=1,dG=9 emits last ordinary16.
const [l,h,L,H,d]=first[1];assert.equal(h,+(8+l>=10));const c=2*((8+l)%10);assert.equal(H,+(c+L>=10));assert.equal(d+c+L-10*H,16);
const rev=n=>BigInt([...String(n)].reverse().join('')),F=n=>n+rev(n);
let rows=0;
for(let j=0;j<2;j++)for(let k=0;k<=12;k++){
 const suffix=j?data.suffix2:data.suffix,ds=[...data.prefix,...Array.from({length:k},()=>data.loop).flat(),...suffix],p=2*ds.length+1,Q=10n**BigInt(p);
 const E=ds.reduce((v,x,i)=>v+BigInt(x)*(10n**BigInt(p-1-i)-10n**BigInt(i)),0n);
 const D=BigInt(ds.map(x=>Math.max(0,x)).join('')+'0'+[...ds].reverse().map(x=>Math.max(0,-x)).join(''));
 assert.equal(p,13+22*j+44*k);assert.equal(D-rev(D),E);
 let n=(D+1n)*(Q-1n),N=F(n),Y=F(N),Z=F(Y),U=F(Z);
 assert.equal(N,(Q+E+1n)*(Q-1n));assert.equal(String(N).length,2*p+1);
 assert.equal(String(Y).length,2*p+1);assert.equal(String(Z).length,2*p+2);
 for(let x of [n,N,Y,Z,U])assert.notEqual(x,rev(x));
 const s=String(Z),q=[];for(let i=0;i<p+1;i++)q.push(+s[i]+ +s[s.length-1-i]);
 assert.deepEqual(q,[2,1,10,...Array(p-5).fill(9),8,17,16]);
 const P=10n**BigInt(p-2),Qr=10n*Q;assert.equal(U,(221n*P-12n)*(Qr-1n));
 let Dnew=221n*P-13n;
 for(let want of [431n*P+965n,862n*P+831n,1724n*P+563n]){Dnew=Dnew+Qr-rev(Dnew);assert.equal(Dnew,want)}
 rows+=4;
}
console.log('PASS exact pump certificate both phases; '+rows+' literal true transitions; next cap first overlap exact E=724P+563.');
