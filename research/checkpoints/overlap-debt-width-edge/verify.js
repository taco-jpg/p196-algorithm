const assert=require('node:assert/strict');
const R=n=>BigInt([...String(n)].reverse().join('')), F=n=>n+R(n);
const rep=(n,x)=>Array(n).fill(x), tile=[2,3,1,4,9,5,8,6,7,7,6,8,5,9,4,1,3,2];
const raw=n=>{const d=[...String(n)].map(Number),h=d.length>>1;return {q:Array.from({length:h},(_,i)=>d[i]+d[d.length-1-i]),c:d.length%2?2*d[h]:null};};
const trace=(w,g)=>{let l=[0];for(let x of w.q)l.push(Math.floor((x+l.at(-1))/10));let r=Array(w.q.length+1);r[w.q.length]=w.c===null?l.at(-1):Math.floor((w.c+l.at(-1))/10);for(let i=w.q.length-1;i>=0;i--)r[i]=Math.floor((w.q[i]+r[i+1])/10);assert.equal(r[0],g);let p=g?1:-1,a=[],z=[];for(let i=0;i<w.q.length;i++){a.push([l[i],r[i],p]);let d=w.q[i]+l[i]-10*l[i+1],e=w.q[i]+r[i+1]-10*r[i];z.push(g?p+d:d+e);p=g?e:-1;}a.push([l.at(-1),r.at(-1),p]);let center=null;if(g&&w.c===null)center=2*p;if(g&&w.c!==null)z.push(p+(w.c+l.at(-1))%10);if(!g&&w.c!==null)center=2*((w.c+l.at(-1))%10);return {a,out:{q:z,c:center}};};
let receipt=[];
for(const [s,j] of [[4,0],[5,0],[7,1],[4,2],[9,1],[10,3],[17,2],[28,4],[50,5],[123,12]]){
 const l=8+18*j,B=10n**BigInt(s),L=10n**BigInt(l),P=B*L,X=100n*B*L*L,T=B*X,c=17n*L+72n;
 const N=11n*(B-1n)*X+66n*(B-1n)+c*B*(100n*L-1n),Y=55n*(T-1n)-54n*B*(X/B-1n),Z=F(Y);
 assert.equal(N,11n*T+6n*X+7182n*P+(P-6n*B-66n));assert.equal(F(N),Y);
 const u=[...rep(s,9),7,6,8,5,0,4,1,3,2,...rep(j,tile).flat()],M=10n*BigInt(u.concat(u.slice().reverse()).join('')),U=F(M),V=F(U),common=F(V);
 const n={q:[5,4,...rep(s-2,9),3,15,...rep(l,9)],c:null},y={q:[10,8,...rep(s-2,18),7,11,...rep(l,0)],c:null},z={q:[1,9,17,...rep(s-3,18),16,9,2,...rep(l-1,0)],c:0};
 const m={q:u.map((v,i)=>v+(u[i-1]??0)),c:4},a={q:[10,8,...rep(s-2,18),16,11,...rep(l,9)],c:null};
 assert.deepEqual(raw(N),n);assert.deepEqual(raw(Y),y);assert.deepEqual(raw(Z),z);assert.deepEqual(raw(M),m);assert.deepEqual(raw(U),a);assert.deepEqual(raw(V),z);assert.equal(F(Z),common);
 let nt=trace(n,0),yt=trace(y,1),mt=trace(m,1),at=trace(a,1);
 assert.deepEqual(nt.out,y);assert.deepEqual(yt.out,z);assert.deepEqual(mt.out,a);assert.deepEqual(at.out,z);
 for(let k=0;k<=j;k++)assert.deepEqual(mt.a[s+9+18*k],[0,0,5]);
 for(let k=0;k<=s-2;k++){assert.deepEqual(nt.a[2+k],[0,0,-1]);assert.deepEqual(mt.a[2+k],[1,1,9]);if(k<s-2)assert.deepEqual(at.a[2+k+1],[1,1,9]);}
 for(let k=0;k<=l;k++)assert.deepEqual(nt.a[s+2+k],[1,1,-1]);
 for(let k=0;k<=l-1;k++){assert.deepEqual(yt.a[s+3+k],[0,0,0]);assert.deepEqual(at.a[s+3+k],[1,1,0]);}
 assert.deepEqual(mt.a.at(-1),[0,0,5]);assert.deepEqual(yt.a.at(-1),[0,0,0]);assert.deepEqual(at.a.at(-1),[1,1,0]);
 let W=2*(s+l+2);assert.deepEqual([String(M).length,String(U).length,String(V).length,String(N).length,String(Y).length,String(Z).length],[W-1,W,W+1,W,W,W+1]);
 for(let v of [M,U,V,N,Y,Z,common]){assert.notEqual(v,R(v));assert.ok(v>0n);}
 receipt.push({s,j,l,width:W,actualCommon:String(common).length});
}
console.log(JSON.stringify({status:'PASS',cases:receipt}));