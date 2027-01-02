const assert=require("node:assert/strict");
const p=n=>10n**BigInt(n),mod=(x,m)=>((x%m)+m)%m,rev=x=>BigInt([...String(x)].reverse().join(''));
function eg(a,b){if(b===0n)return[a,1n,0n];let[g,x,y]=eg(b,a%b);return[g,y,x-a/b*y]}
const gcd=(a,b)=>eg(a,b)[0];

// Construct the F predecessor with arbitrary trailing-zero rank a.
function trailingAncestor(gq,a){
 const tail=gq.slice(a),p=tail.length*2,K=10n**BigInt(a),B=10n**BigInt(p),X=55n*K/100n-1n;
 assert.ok(a>=2&&tail.length>=2&&tail.includes(9)&&gq.slice(0,a).every((v,i)=>v===(i===0?10:9)));
 let l=0,h=1,eh=[],el=[],ah=[],al=[],last=tail.lastIndexOf(9);
 for(let i=0;i<tail.length;i++){
  let t=tail[i],nl,nh;
  if(t%2===0){nl=h;nh=l;}
  else if(i===last){nl=h;nh=1-l;}
  else {assert.equal(t,9);assert.notEqual(l,h);nl=l;nh=h;}
  let diff=10*(h-nl)+l-nh;
  let e=(t+diff)/2,d=(t-diff)/2,q=e+10*nl-l;
  assert.equal(q,d+10*h-nh);assert.ok(Number.isInteger(e)&&Number.isInteger(d)&&0<=e&&e<=9&&0<=d&&d<=9&&0<=q&&q<=18);
  el.push(e);eh.push(d);ah.push(Math.min(9,q));al.push(q-Math.min(9,q));l=nl;h=nh;
 }
 assert.equal(l,h);assert.ok(ah[0]>0);
 let E=BigInt(eh.join('')+el.reverse().join('')),A=BigInt(ah.join('')+al.reverse().join(''));
 assert.equal(String(A).length,p);assert.equal(A+rev(A),B+E);
 let N0=K*(X*B+A),S=N0+rev(N0),T=S+rev(S),N=T+rev(T),V=N+rev(N);
 assert.equal(S,(X+1n)*B*K+E*K+rev(X));
 assert.equal(T%K,0n);assert.equal(String(T)[0],'1');
 assert.equal(String(N0).length,2*gq.length);assert.equal(String(S).length,2*gq.length);assert.equal(String(T).length,2*gq.length+1);assert.equal(String(N).length,String(T).length);assert.equal(String(V).length,String(T).length);
 let ss=String(S);for(let i=0;i<gq.length;i++)assert.equal(+ss[i]+ +ss.at(-1-i),gq[i]);
 for(let n of [N0,S,T,N,V])assert.notEqual(n,rev(n));
 return{N0,S,T,N,V,p};
}

function gadgets(r,parity,rhoSelector,j,x,a){
 const reserve0=a,reserve1=a+r,start=reserve1+5,count=110,baseStock=1000*r+start-2,pad=(r-2-(baseStock%r)+r)%r,stock=baseStock+pad,h=stock+3,L=2*h+parity,M=p(r)-1n;assert.equal(parity,1);assert.equal((h-1)%r,0);
 const q=Array(h).fill(9),gq=Array(h-1+parity).fill(9);q[0]=j+1;q[1]=j;q[h-1]=10+x;gq[0]=10+j;gq[1]=9;if(parity)gq[h-1]=x;
 function setGadget(i,sw){q.splice(i,5,...(sw?[9,14,14,4,4]:[14,14,9,4,4]));gq.splice(i,5,...(sw?[9,4,9,14,9]:[4,9,9,14,9]));}
 setGadget(reserve0,true);setGadget(reserve1,false);
 const starts=Array.from({length:r},()=>[]);let at=start;
 for(let batch=0;batch<count;batch++){
  let g=r%5===0?5:1;
  for(let j=0;j<g;j++){
   for(let k=0;k<r/g;k++){starts[at%r].push(at);q.splice(at,5,14,14,9,4,4);gq.splice(at,5,4,9,9,14,9);at+=5}
   if(j+1<g)at++;
  }
 }
 assert.ok(at<=h-1);assert.ok(starts.every(a=>a.length===count));
 function realize(q,c){
  let w=2*q.length+(c===null?0:1),d=Array(w).fill(0);
  for(let i=0;i<q.length;i++){let a=Math.min(9,q[i]),b=q[i]-a;d[i]=a;d[w-1-i]=b}
  if(c!==null)d[q.length]=c/2;return BigInt(d.join(''));
 }
 function folded(n){let s=String(n),m=Math.floor(s.length/2);return {q:Array.from({length:m},(_,i)=>+s[i]+ +s[s.length-1-i]),c:s.length%2?2*+s[m]:null}}
 function exactGF(){
  let ancestor=realize(gq,parity?null:x),source=ancestor+rev(ancestor),alias=source+rev(source);
  assert.equal(String(ancestor).length,L-1);assert.equal(String(source).length,L);assert.equal(String(alias).length,L);
  assert.deepEqual(folded(source),{q,c:parity?2*x:null});
  assert.deepEqual(folded(alias),{q:[2*j+2,2*j+1,...Array(stock).fill(9),2*x+1],c:parity?4*x-18:null});
  for(let n of [ancestor,source,alias])assert.notEqual(n,rev(n));
  return {ancestor,source,alias};
 }
 let baseGF=exactGF(),base=baseGF.alias;
 let g_v=L%2===1&&r%2===0?99n:9n,H=gcd(M,495n*g_v),G=gcd(M,49005n);
 let rho=rhoSelector(base,H,M),diff=mod(rho-base,M),fix=0n;
 assert.equal(diff%H,0n);
 let v_i=i=>mod(p(i%r)-p(((L-3-i)%r+r)%r),M);
 if(diff%G!==0n){
  for(let j=1n;j<=10n;j++)if((diff-495n*j*v_i(start))%G===0n){fix=j;break}
  assert.notEqual(fix,0n);
 }
 diff=mod(diff-495n*fix*v_i(start),M);assert.equal(diff%G,0n);
 let t=0n,reduced=M/G;if(reduced>1n){let [g,u]=eg(49005n/G,reduced);assert.equal(g,1n);t=mod(u*(diff/G),reduced)}
 let coeff=Array(r).fill(90);
 for(let j=0;j<r;j++){let d=Number(t/p(j)%10n),i=((L-4-j)%r+r)%r;coeff[i]-=10*d;coeff[(i+1)%r]+=d}
 coeff[start%r]+=Number(fix);assert.ok(coeff.every(x=>0<=x&&x<=109));
 for(let j=0;j<r;j++)for(let x of starts[j].slice(0,coeff[j])){q.splice(x,5,9,14,14,4,4);gq.splice(x,5,9,4,9,14,9)}
 let {ancestor,source,alias}=exactGF();
 assert.equal(String(alias).length,L);assert.equal(alias%M,mod(rho,M));assert.equal(alias%99n,0n);assert.equal(alias%99999n,0n);assert.equal(alias%9999n,0n);
 assert.notEqual(source,rev(source));assert.notEqual(alias,rev(alias));assert.equal(alias+rev(alias),base+rev(base));
 let A=String(base),B=String(alias);for(let i=0;i<h;i++)assert.equal(+A[i]+ +A[L-1-i],+B[i]+ +B[L-1-i]);
 if(parity)assert.equal(A[h],B[h]);
 let v=alias+rev(alias),Q=p(h-1),R=p(h),rank=R-1n;assert.equal(v,22n*rank*(BigInt(j+1)*Q+BigInt(4-j)));assert.notEqual(v,rev(v));assert.equal(v%M,990n);for(let old of [4,5,20])assert.equal(v%(p(old)-1n),990n);
 setGadget(reserve0,false);setGadget(reserve1,true);let other=exactGF().alias;assert.equal(other%M,0n);assert.equal(other+rev(other),v);assert.notEqual(other%rank,alias%rank);
 let chosen=alias%rank===0n?other:alias;assert.notEqual(chosen%rank,0n);assert.equal(chosen%M,0n);assert.notEqual(chosen,rev(chosen));
 if(chosen===alias){setGadget(reserve0,true);setGadget(reserve1,false);}
 let ext=trailingAncestor(gq,a),selected=exactGF();
 assert.equal(ext.T,selected.source);assert.equal(ext.N,chosen);assert.equal(ext.V,v);
 assert.equal(ext.N%M,0n);assert.notEqual(ext.N%rank,0n);assert.equal(ext.V%rank,0n);
 return {r,L,h,k:stock,j,x,a,p:ext.p,fix:Number(fix),H:String(H),allOldFactorsReleased:true,naturalRankNew:true,all5RowsNonpal:true,trailingRankRestored:true,otherNeeded:chosen===other};
}
let rows=[gadgets(20,1,()=>0n,0,8,2),gadgets(20,1,()=>0n,0,8,7)];
console.log(JSON.stringify({rows,allTrueFGFF:true,allNaturalRankGains:true,allOldReleases:true}));
