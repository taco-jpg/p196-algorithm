
const assert=(x,msg)=>{if(!x)throw Error(msg)};
const rep=(x,n)=>Array.from({length:n},()=>x);
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
const f=n=>n+rev(n);
const safe=n=>n>0n&&rev(n)!==n;
function lit(q,c){
  const hi=q.map(x=>Math.min(9,x)),lo=q.map((x,i)=>x-hi[i]).reverse();
  return BigInt([...hi,...(c===null?[]:[c/2]),...lo].join(''));
}
function raw(n){let ds=n.toString().split('').map(Number),m=Math.floor(ds.length/2);return [ds.slice(0,m).map((x,i)=>x+ds[ds.length-1-i]),ds.length%2?2*ds[m]:null]}
function trace(n){
 let ds=n.toString().split('').reverse().map(Number),L=ds.length,C=[0];for(let i=0;i<L;i++)C.push(Math.floor((ds[i]+ds[L-1-i]+C[i])/10));
 return {g:C[L],cut:i=>[C[i],C[L-i]],C};
}
function plan(u,v,odd){
 const c12=odd?12:null,c6=odd?6:null,w=v-(odd?0:1);
 return [
 [[13,12,14,...rep(12,u),14,14,...rep(12,v)],c12],
 [[4,7,8,8,...rep(6,u-1),8,10,8,...rep(6,w)],odd?null:6],
 [[8,14,16,16,...rep(12,u-1),17,0,17,...rep(12,w)],odd?null:12],
 [[17,9,14,14,...rep(6,u-1),15,2,15,...rep(6,w)],odd?null:6],
 [[8,8,5,10,11,...rep(12,u-1),8,8,...rep(12,v)],c12],
 [[4,4,2,15,5,...rep(6,u-1),4,4,...rep(6,v)],c6]
 ];
}
function check(u,v,odd){
 const p=plan(u,v,odd);
 let n=lit(...p[0]), a=n, xs=[n], ports=[];
 for(let t=0;t<4;t++){
  assert(eq(raw(n),p[t]),'A row '+[u,v,odd,t]);
  assert(safe(n),'A source safe');
  const tr=trace(n);assert(tr.g===[1,0,0,1][t],'A calendar');
  // two separated ordinary pump blocks: cut in left scalar body and right scalar body.
  const left=6,right=p[t][0].length-2,bit=1-t%2;
  assert(eq(tr.cut(left),[bit,bit])&&eq(tr.cut(left+1),[bit,bit]),'left full port '+[u,v,t,tr.cut(left)]);
  assert(eq(tr.cut(right),[bit,bit])&&eq(tr.cut(right+1),[bit,bit]),'right full port');
  ports.push([left,tr.cut(left),right,tr.cut(right)]);
  n=f(n);xs.push(n);
 }
 assert(eq(raw(n),p[4]),'A final');
 const m=lit(...p[5]),mt=trace(m);
 assert(eq(raw(m),p[5])&&safe(m)&&mt.g===0,'B source');
 assert(eq(mt.cut(6),[0,0])&&eq(mt.cut(7),[0,0]),'B left port');
 const right=p[5][0].length-2;assert(eq(mt.cut(right),[0,0])&&eq(mt.cut(right+1),[0,0]),'B right port');
 const y=f(m);assert(eq(raw(y),p[4]),'B F image');
 assert(safe(n)&&safe(y)&&safe(f(n)),'end and common future safe');
 assert(f(n)===f(y),'literal shared successor');
 assert(m.toString().length===a.toString().length+2,'actual width drift');
 assert(a%3n===1n&&m%3n===2n,'unit sectors');
 return {u,v,odd,width:a.toString().length,ports};
}
const cases=[];for(const [u,v] of [[7,4],[7,7],[8,4],[11,19],[32,5],[9,64],[301,209]])for(const odd of [false,true])cases.push(check(u,v,odd));
console.log(JSON.stringify({result:'PASS',cases:cases.length,maxWidth:Math.max(...cases.map(x=>x.width)),sample:cases[0]}));
