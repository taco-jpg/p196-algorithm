const assert=require("node:assert/strict");
const cal="1110000";
function ring(q,g){
 let n=q.length,ls=[],hs=[];
 for(let l0=0;l0<2;l0++){
  let l=l0,L=[],path=[];
  for(let x of q){path.push(l);L.push((x+l)%10);l=+(x+l>=10)}
  if(l===l0)ls.push({L,l:path})
 }
 for(let h0=0;h0<2;h0++){
  let h=h0,H=Array(n),path=Array(n);
  for(let i=n-1;i>=0;i--){H[i]=(q[i]+h)%10;h=+(q[i]+h>=10);path[i]=h}
  if(h===h0)hs.push({H,h:path})
 }
 return ls.flatMap(({L,l})=>hs.map(({H,h})=>({next:L.map((x,i)=>x+H[g?(i+n-1)%n:i]),L,H,l,h})));
}
function body(r){
 let q=Array.from({length:2*r+2},(_,i)=>i<2*r&&i%2===0?18:0),seen=new Map(),rows=[];
 for(let m=0;m<200;m++){
  let k=q.join(",");if(seen.has(k))return {start:seen.get(k),period:m-seen.get(k),rows};
  seen.set(k,m);
  for(let g of cal){let v=ring(q,+g);assert.equal(v.length,1);rows.push({g:+g,q,...v[0]});q=v[0].next}
 }
 throw Error("no repeat")
}
function terminal(rows,j,c){
 let n=rows[0].q.length,J=j,C=c;
 for(let {g,q,next,l,h,H} of rows){
  let i=(J+n-1)%n;
  if(C===-1){
   if(l[J]!==h[J])return false;
   if(g)C=2*H[i];
  }else{
   if(+(C+l[J]>=10)!==h[J])return false;
   let u=(C+l[J])%10;
   if(g){if(next[J]!==u+H[i])return false;J=(J+1)%n;C=-1}
   else C=2*u;
  }
 }
 return J===j&&C===c;
}
function get(r){
 let b=body(r),p=b.period*7,s=b.start*7,j=(56-s)%p;
 let period=b.rows.slice(s,s+p);let R=Array.from({length:112},(_,i)=>period[(i+j)%p]);
 assert.deepEqual(R[0].q,R.at(-1).next);
 for(let i=0;i<111;i++)assert.deepEqual(R[i].next,R[i+1].q);
 let roots=[];
 for(let j=0;j<2*r+2;j++)for(let c of [-1,0,2,4,6,8,10,12,14,16,18])if(terminal(R,j,c))roots.push({j,c});
 let safe=R.map(row=>row.g?row.q.some(x=>x!==0&&x!==11):row.q.some(x=>x>9));
 return {start:b.start,period:b.period,rows:R,roots,safe}
}
const a=get(2),b=get(3);
assert.equal(a.start,5);assert.equal(a.period,4);
assert.equal(b.start,8);assert.equal(b.period,16);
assert.equal(b.rows.length,112);assert.equal(b.rows.reduce((a,x)=>a+x.g,0),48);
assert.ok(b.safe.every(Boolean));assert.deepEqual(b.roots,[{j:2,c:12},{j:6,c:6}]);
const result={period:112,growth:48,newPairs:24,p8Root:b.rows[0].q,p8Centers:b.roots,p6Root:a.rows[0].q,p6Centers:a.roots,p6Unsafe:a.safe.flatMap((v,i)=>v?[]:[i]),jointUnsafe:a.safe.filter((x,i)=>!x&&!b.safe[i]).length};
console.log(JSON.stringify(result));

function comp(r){return {...r,q:r.q.map(x=>18-x),next:r.next.map(x=>18-x),L:r.L.map(x=>9-x),H:r.H.map(x=>9-x),l:r.l.map(x=>1-x),h:r.h.map(x=>1-x)}}
function seam(ra,rb,j,k,s){
 let n=ra.q.length,m=rb.q.length,R=n*2,S=m*2;
 let q=Array.from({length:R+S},(_,i)=>i<R?ra.q[(j+i-R+n*10)%n]:rb.q[(k+i-R)%m]),l=[ra.l[j]],h=Array(q.length+1);
 h[q.length]=rb.h[k];
 for(let i=q.length-1;i>=0;i--)h[i]=+(q[i]+h[i+1]>=10);
 if(h[0]!==ra.h[j])return false;
 let L=[],H=[];
 for(let i=0;i<q.length;i++){L.push((q[i]+l[i])%10);H.push((q[i]+h[i+1])%10);l.push(+(q[i]+l[i]>=10))}
 if(l[q.length]!==rb.l[k])return false;
 for(let i=0;i<q.length;i++){
  let out=L[i]+(ra.g?(i?H[i-1]:ra.H[(j+n-1)%n]):H[i]);
  let exp=i<R+s?ra.next[(j+i-R+n*10)%n]:rb.next[(k+i-R+m*10)%m];
  if(out!==exp)return false;
 }
 return true;
}
const joins=[];
for(let shift=0;shift<4;shift++)for(let cp=0;cp<2;cp++){
 let zeros=[],total=0;
 for(let t=0;t<112;t++){
  let ra=a.rows[t],rb=b.rows[(t+7*shift)%112];if(cp)rb=comp(rb);
  let n=0;
  for(let j=0;j<6;j++)for(let k=0;k<8;k++)for(let s of ra.g?[0,1]:[0])if(seam(ra,rb,j,k,s))n++;
  if(!n)zeros.push(t);total+=n;
 }
 assert.equal(zeros.length,16);assert.equal(total,shift%2?896:1136);joins.push({shift,cp,total,zeros});
}
console.log(JSON.stringify({joins}));

function adaptive(){
 const rot=(q,j)=>q.slice(j).concat(q.slice(0,j));
 let V=[],idx=new Map(),E=[],bad=[],root=[];
 function add(q,c){let key=q.join(",")+"/"+c;if(idx.has(key))return idx.get(key);let i=V.length;V.push({q,c});idx.set(key,i);E.push([[],[]]);bad.push([false,false]);return i}
 root.push(add(rot(b.rows[0].q,2),12),add(rot(b.rows[0].q,6),6));
 for(let i=0;i<V.length;i++){
  let {q,c}=V[i];
  for(let g=0;g<2;g++){
   const phys=ring(q,g).filter(z=>c===-1?z.l[0]===z.h[0]:+(c+z.l[0]>=10)===z.h[0]);
   if(!phys.length){bad[i][g]=true;continue}
   for(let z of phys){
    if(g?!q.some(x=>x!==0&&x!==11):!q.some(x=>x>9)){bad[i][g]=true;continue}
    let C=c,Q=z.next;
    if(c===-1){if(g)C=2*z.H.at(-1)}
    else{let u=(c+z.l[0])%10;if(g){if(Q[0]!==u+z.H.at(-1)){bad[i][g]=true;continue}C=-1;Q=rot(Q,1)}else C=2*u}
    let j=add(Q,C);if(!E[i][g].includes(j))E[i][g].push(j)
   }
  }
 }
 assert.equal(V.length,442);assert.equal(E.reduce((a,x)=>a+x.flat().length,0),882);
 let pred=Array.from({length:V.length},()=>[]);for(let i=0;i<V.length;i++)for(let j of E[i].flat())pred[j].push(i);
 let live=V.map((_,i)=>!bad[i][0]&&!bad[i][1]&&E[i][0].length>0&&E[i][1].length>0),q=live.flatMap((x,i)=>x?[]:[i]);
 for(let i=0;i<q.length;i++)for(let j of pred[q[i]])if(live[j]){live[j]=false;q.push(j)}
 assert.equal(live.filter(Boolean).length,2);for(let i=0;i<V.length;i++)if(live[i])assert.ok(V[i].q.every(x=>x===18));
 // Nonconstant, safe recurrent component.
 let use=V.map(v=>v.q.some(x=>x!==18)&&v.q.some(x=>x!==0)),I=Array(V.length).fill(-1),L=Array(V.length),stack=[],active=Array(V.length).fill(false),k=0,cs=[];
 function dfs(i){I[i]=L[i]=k++;stack.push(i);active[i]=true;for(let j of E[i].flat())if(use[j]){if(I[j]<0){dfs(j);L[i]=Math.min(L[i],L[j])}else if(active[j])L[i]=Math.min(L[i],I[j])}if(L[i]===I[i]){let a=[],j;do{j=stack.pop();active[j]=false;a.push(j)}while(j!==i);cs.push(a)}}
 for(let i=0;i<V.length;i++)if(use[i]&&I[i]<0)dfs(i);
 let rec=cs.filter(c=>c.length>1||E[c[0]].flat().includes(c[0]));assert.equal(rec.length,1);let ids=rec[0],S=new Set(ids);
 assert.equal(ids.length,438);assert.equal(ids.reduce((a,i)=>a+E[i].flat().filter(j=>S.has(j)).length,0),874);
 assert.equal(ids.filter(i=>E[i][0].some(j=>S.has(j))&&E[i][1].some(j=>S.has(j))).length,436);
 return {V,E,ids,root,bad}
}
const Z=adaptive();
function adapter(Z){
 let {V,E,ids}=Z,S=new Set(ids),pos=new Map(ids.map((x,i)=>[x,i])),total=ids.length*8*342,edges=new Int32Array(total);edges.fill(-1);
 let count=0,phaseCount=Array(8).fill(0),bodyCount=new Set(),fmt=(p,k,a,b)=>((p*8+k)*18+a-1)*19+b;
 for(let p=0;p<ids.length;p++){
  let i=ids[p],{q,c}=V[i],rs=[ring(q,0),ring(q,1)];assert.ok(rs.every(r=>r.length===1));
  for(let k=0;k<8;k++)for(let a=1;a<=18;a++)for(let b=0;b<=18;b++){
   let h2=rs[0][0].h[k],h1=+(b+h2>=10),g=+(a+h1>=10),target=E[i][g];
   if(target.length!==1||!S.has(target[0]))continue;
   let r=rs[g][0],l1=+(a>=10),l=+(b+l1>=10),H0=(a+h1)%10,H1=(b+h2)%10,L0=a%10,L1=(b+l1)%10,delay=H1,good=true;
   // Actual first body period; strict resets and matching outgoing port
   // make the check sufficient for every additional complete period.
   for(let j=0;j<8;j++){
    let u=(k+j)%8,lo=(q[u]+l)%10;l=+(q[u]+l>=10);let x=lo+(g?delay:r.H[u]);delay=r.H[u];
    if(x!==r.next[u]){good=false;break}
   }
   if(!good||l!==r.l[k])continue;
   let A=g?1+L0:L0+H0,B=g?L1+H0:L1+H1,K=(k+(g&&c!==-1?7:0))%8;
   edges[fmt(p,k,a,b)]=fmt(pos.get(target[0]),K,A,B);count++;phaseCount[k]++;bodyCount.add(i)
  }
 }
 let color=new Uint8Array(total),dist=new Int32Array(total),cycles=0,maxSteps=0;
 for(let i=0;i<total;i++)if(edges[i]>=0&&!color[i]){
  let path=[],x=i;while(x>=0&&edges[x]>=0&&!color[x]){color[x]=1;path.push(x);x=edges[x]}
  if(x>=0&&color[x]===1){cycles++;throw Error("nonempty actual adapter cycle")}
  let d=x>=0?dist[x]:0;for(let j=path.length-1;j>=0;j--){let y=path[j];dist[y]=++d;color[y]=2;maxSteps=Math.max(maxSteps,d)}
 }
 assert.equal(total,1198368);assert.equal(count,335380);assert.equal(cycles,0);
 return {total,edges:count,bodies:bodyCount.size,phaseCount,cycles,maxSteps};
}
let ar=adapter(Z);console.log(JSON.stringify({adaptiveStates:Z.V.length,controlled:Z.ids.length,adapter:ar}));
