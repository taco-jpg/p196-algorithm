
const A=(x,n)=>Array.from({length:n},()=>x),assert=(b,m)=>{if(!b)throw Error(m)},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rev=n=>BigInt(n.toString().split('').reverse().join('')),f=n=>n+rev(n),safe=n=>n>0n&&n!==rev(n);
function lit(q,c){let hi=q.map(x=>Math.min(9,x)),lo=q.map((x,i)=>x-hi[i]).reverse();return BigInt([...hi,...(c===null?[]:[c/2]),...lo].join(''))}
function raw(n){let a=n.toString().split('').map(Number),m=a.length>>1;return[a.slice(0,m).map((x,i)=>x+a[a.length-1-i]),a.length%2?2*a[m]:null]}
function trace(n){let a=n.toString().split('').reverse().map(Number),C=[0];for(let i=0;i<a.length;i++)C.push(Math.floor((a[i]+a[a.length-1-i]+C[i])/10));return{g:C[a.length],cut:i=>[C[i],C[a.length-i]]}}
function palp(q,c){let p=[],a=0;for(let x of q){a=x-a;assert(a>=0&&a<=9,'pal inverse');p.push(a)}if(c!==null)assert(c===2*a,'pal true center');let P=[...p,...(c===null?p.slice(0,-1).reverse():p.slice().reverse())];return {p,n:10n*BigInt(P.join(''))}}
function rows(u,v,odd){let w=v-1+odd;return[
 [[11,...A(6,u),7,2,5,2,7,...A(6,v)],odd?6:null],
 [[2,8,...A(12,u-1),13,9,7,7,9,13,...A(12,w)],odd?null:12],
 [[4,17,5,...A(6,u-2),7,9,15,15,9,7,...A(6,w)],odd?null:6],
 [[9,14,11,...A(12,u-2),15,9,11,11,9,15,...A(12,w)],odd?null:12],
 [[10,4,7,5,...A(6,u-3),9,6,2,4,2,6,9,...A(6,v-1)],odd?6:null],
 [[1,5,11,12,11,...A(12,u-4),15,15,8,6,6,8,15,15,...A(12,v-2+odd)],odd?null:12]
]}
function check(u,v,odd){
 let p=rows(u,v,odd),n=lit(...p[0]),N=n,ports=[];
 let mp=[[1,4,...A(6,u),9,13,13,9,...A(6,v+odd)],odd?null:6],M=palp(...mp).n,m=M;
 assert(eq(raw(M),mp)&&safe(M)&&M.toString().length===N.toString().length+1,'Pal1 source geometry');
 assert((N%3n)==1n&&(M%3n)==1n,'unit sector');
 let q0=[1,3,...A(3,u),6,7,6,...A(3,v+odd+1)];assert(eq(palp(...mp).p,q0),'literal P0 half');
 for(let t=0;t<=5;t++){
  assert(eq(raw(n),p[t]),'N row '+[u,v,odd,t]);assert(safe(n)&&safe(m),'literal safety');
  if(t>=1)assert(eq(raw(m),raw(n)),'samefold paths');
  if(t>=2)assert(n===m,'literal common future');
  if(t===5)break;
  let tr=trace(n),trm=trace(m);assert(tr.g===[1,0,0,1,1][t]&&trm.g===[0,0,0,1,1][t],'true clocks');
  let i=6,j=p[t][0].length-2,b=t%2;
  for(let k of [i,i+1,j,j+1])assert(eq(tr.cut(k),[b,b]),'N pump port '+[t,k,tr.cut(k)]);
  ports.push([i,tr.cut(i),j,tr.cut(j)]);
  n=f(n);m=f(m);
 }
 const p5=palp(...p[5]);
 assert(eq(p5.p,[1,4,7,5,6,...A(6,u-4),9,6,2,4,2,6,9,...A(6,v-1+odd)]),'P5 half');
 assert(safe(p5.n)&&f(p5.n)===f(n)&&safe(f(n)),'actual Pal1 alias/common safe next');
 assert(n.toString().length===N.toString().length+3,'width drift');
 return{u,v,odd:!!odd,width:N.toString().length,ports}
}
let cases=[];for(let [u,v] of [[8,6],[8,4],[9,7],[15,21],[32,4],[10,70],[301,209]])for(let odd of [0,1])cases.push(check(u,v,odd));
console.log(JSON.stringify({result:'PASS',cases:cases.length,maxWidth:Math.max(...cases.map(x=>x.width)),sample:cases[0]}));
