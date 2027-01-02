
const assert=(v,m)=>{if(!v)throw Error(m)};
const rev=n=>BigInt([...String(n)].reverse().join('')),f=n=>n+rev(n);
const raw=n=>{let a=Array.from(String(n),Number),q=[];for(let i=0;i<a.length>>1;i++)q.push(a[i]+a[a.length-1-i]);return{q,c:a.length%2?2*a[a.length>>1]:null,width:a.length}};
const mirror=(a,whole)=>BigInt(a.join('')+(whole?a:a.slice(0,-1)).slice().reverse().join(''));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(payload,n,odd){
 assert(payload.length>=1&&payload[0]>0&&payload.every(d=>d>=0&&d<=2),'payload');
 assert(n>=2,'terminal stock');
 let ds=payload.concat([0,0,0,0,2,3,2]),u=ds.map((x,i)=>x+(ds[i-2]||0)),p=ds.map((x,i)=>x+(ds[i-1]||0)),b=ds.length;
 assert(u.at(-1)===4&&p.at(-1)===5&&p.at(-2)===5,'exact seeded port digits');
 u.push(5,5,4,0,7,2,0,9,0,4,5,4,5,9,...Array(n).fill(9));
 p.push(9,4,5,0,2,9,0,0,9,4,0,5,9,9,...Array(n).fill(9));
 let K=u.length,W=2*K+Number(odd);
 assert(p.length===K&&u.every(x=>0<=x&&x<=9)&&p.every(x=>0<=x&&x<=9),'literal digits');
 let M1=10n*mirror(u,odd),M2=100n*(odd?mirror(p,false):mirror(p.slice(0,-1),true)),Q1=raw(M1),Q2=raw(M2);
 assert(Q1.width===W&&Q2.width===W&&Q1.c=== (odd?18:null)&&Q2.c===Q1.c,'width/center');
 assert(eq(Q1.q.slice(0,b),Q2.q.slice(0,b))&&Q1.q.slice(0,b).every(x=>x<=8),'common low prefix');
 let suffix1=[9,10,9,4,7,9,2,9,9,4,9,9,9,14,...Array(n).fill(18)],suffix2=[14,9,14,4,7,9,2,9,9,4,9,9,9,14,...Array(n).fill(18)];
 assert(eq(Q1.q.slice(b),suffix1)&&eq(Q2.q.slice(b),suffix2),'mixed raw suffix');
 let Y1=f(M1),Y2=f(M2),T1=raw(Y1),T2=raw(Y2);
 let ex=[9,0,9,9,14,18,4,18,18,9,9,9,9,9,...Array(n).fill(18)];
 assert(eq(T1.q.slice(b),ex)&&eq(T2.q.slice(b),ex),'exact common suffix after F');
 assert(String(Y1).length===W&&String(Y2).length===W&&eq(T1,T2),'full actual F samefold');
 assert(Y1!==Y2&&f(Y1)===f(Y2),'distinct first, literal common second');
 for(let z of [M1,M2,Y1,Y2,f(Y1)])assert(z>0n&&z!==rev(z),'actual nonpal every row');
 return {prefix:payload.length,stock:n,odd,W,seeded:b,Fsuffix:ex.length,commonWidth:String(f(Y1)).length};
}
const cases=[];
for(let odd of [false,true])for(let [k,n] of [[1,2],[3,4],[7,2],[12,19],[35,8],[101,120]])cases.push([Array.from({length:k},(_,i)=>i===0?1+(k%2):(i*i+7*k+3*i)%3),n,odd]);
console.log(JSON.stringify(cases.map(x=>check(...x))));
