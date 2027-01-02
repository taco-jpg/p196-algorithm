(()=>{
const p10=n=>10n**BigInt(n),rev=n=>BigInt(String(n).split('').reverse().join('')),f=n=>n+rev(n),assert=(x,m)=>{if(!x)throw Error(m)};
function fold(n){let d=[...String(n)].map(Number),m=d.length>>1;return {q:d.slice(0,m).map((x,i)=>x+d.at(-1-i)),c:d.length%2?2*d[m]:null}}
function S(m,t,a){return {q:[a,...Array(m-2).fill(9),18-a,...Array(t>>1).fill(18)],c:t%2?18:null}}
function seed(m,t,a){
 let d=a-9,lead=d>=0?d+1:1,end=lead-d;assert(lead<=9&&end>=0&&end<=9,'split');
 let D=BigInt(String(lead)+'0'.repeat(m-2)+String(end)),R=p10(m+t),N=(R-1n)*(D+1n);
 assert(JSON.stringify(fold(N))===JSON.stringify(S(m,t,a)),'seed fold');return N
}
function path(n,k){let x=[n];for(let i=0;i<k;i++)x.push(f(x.at(-1)));assert(x.every(n=>n!==rev(n)),'pal');return x}
let rows=[];
for(const m of [4,5,8,17,40,101]){
 let X=seed(m,0,14),Y=seed(m-1,2,14),r0=p10(m)-1n,r1=p10(m+1)-1n,V=11n*p10(m-1)*r1;
 let A=path(X,3),B=path(Y,3);
 assert(X%r0===0n&&X%r1!==0n&&Y%r1===0n&&Y%r0!==0n,'rank separation');
 assert(JSON.stringify(fold(A[2]))===JSON.stringify(S(m,1,10)),'t0 intermediate');
 assert(A[3]===V&&B[3]===V,'common');
 assert(A.map(n=>String(n).length).join(',')===B.map(n=>String(n).length).join(',')&&String(V).length===2*m+2,'width');
 rows.push({m,sourceWidth:2*m,targetWidth:2*m+2,common:String(V),X:String(X),Y:String(Y)});
}
let bulk=0;
for(const m of [3,4,7,20])for(const t of [1,2,3,11,36]){
 let R=p10(m+t),Q=p10(m-1),a4=path(seed(m,t,4),3),a9=path(seed(m,t,9),2),a14=path(seed(m,t,14),3);
 assert(JSON.stringify(fold(a4[1]))===JSON.stringify(S(m,t,9)),'4→9');
 assert(JSON.stringify(fold(a9[1]))===JSON.stringify(S(m+1,t-1,10)),'9→10');
 assert(a4[3]===a9[2]&&a9[2]===a14[3]&&a14[3]===110n*Q*(R-1n),'bulk common');
 for(const a of [4,9,14]){
 let n=seed(m,t,a);assert(f(n)===(R-1n)*(BigInt(a+1)*Q+BigInt(10-a)),'raw formula')}
 bulk++;
}
return{crossRank:rows.length,bulk,rows:rows.map(({common,X,Y,...r})=>r),example:rows[0]};
})()