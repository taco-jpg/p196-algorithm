'use strict';
function check(includeTable=false){
  const assert=(x,msg='assertion failed')=>{if(!x)throw Error(msg)};
  const N=18*18*19*19;
  const idx=(Q,x,y,z)=>(((Q-1)*18+x)*19+y)*19+z;
  const valid=(Q,x,y,z)=>Q>=1&&Q<=18&&x>=0&&x<=17&&y>=0&&y<=18&&z>=0&&z<=18;
  const decode=i=>{const z=i%19;i=Math.floor(i/19);const y=i%19;i=Math.floor(i/19);const x=i%18;return [Math.floor(i/18)+1,x,y,z]};
  function cuts(x,y,z,a){
    const lz=z+a,ly=y+Math.floor(lz/10),lx=x+Math.floor(ly/10);
    const hx=x+1,hy=y+Math.floor(hx/10),hz=z+Math.floor(hy/10);
    return {b:1-Math.floor(lx/10),L:[lx%10,ly%10,lz%10],H:[hx%10,hy%10,hz%10]};
  }
  function next(s,a,h,g){
    const [Q,x,y,z]=s,{b,L,H}=cuts(x,y,z,a);
    if(g)return {s:[1+Q%10,9-b+H[0],L[0]+H[1],L[1]+H[2]],e:'G'};
    if(b)return {s:[2*Q+h,17,L[0]+H[0],L[1]+H[1]],e:'B'};
    return {s:[2*Q+h,L[0]+H[0],L[1]+H[1],L[2]+H[2]],e:'F'};
  }
  const src=[],dst=[],wt=[],events=[];
  for(let i=0;i<N;i++){
    const s=decode(i),Q=s[0],es=new Map();
    for(let a=0;a<2;a++){
      for(let h=0;h<2;h++)if(2*Q+h<=18){let t=next(s,a,h,false);if(valid(...t.s))es.set(idx(...t.s)+'/'+t.e,t);}
      if(Q>=9){let t=next(s,a,0,true);if(valid(...t.s))es.set(idx(...t.s)+'/'+t.e,t);}
    }
    for(const t of es.values()){src.push(i);dst.push(idx(...t.s));wt.push(t.e==='B'?3:t.e==='G'?-2:0);events.push(t.e);}
  }
  assert(src.length===234099,'edge count');
  let p=new Int32Array(N),round=0;
  for(;round<100;round++){let q=p.slice(),changed=false;for(let e=0;e<src.length;e++){const a=p[src[e]]+wt[e];if(a>q[dst[e]]){q[dst[e]]=a;changed=true;}}p=q;if(!changed){round++;break;}}
  assert(round===31,'rounds');
  let min=6,max=0,terminal=[];
  for(const v of p){min=Math.min(min,v);max=Math.max(max,v);}
  assert(min===0&&max===6,'potential range');
  for(let e=0;e<src.length;e++)assert(p[dst[e]]>=p[src[e]]+wt[e],'edge certificate');
  for(let Q=2;Q<=8;Q++){const v=p[idx(Q,9,9,9)];assert(v<=2);terminal.push(v);}
  assert(p[idx(7,17,2,7)]===3);
  function step(n){return n+BigInt(n.toString().split('').reverse().join(''))}
  function stock(n){const d=n.toString(),m=Math.floor(d.length/2);if(d.length%2&&d[m]!=='9')return 0;let s=d.length%2;for(let i=0;i<m;i++){if(d[m-1-i]!=='9'||d[m+d.length%2+i]!=='9')break;s+=2;}return s}
  function palindrome(n){let d=n.toString();return d===d.split('').reverse().join('')}
  function project(n,s){
    let d=n.toString().split('').map(Number),m=(d.length-s)/2;
    assert(m>=3&&Number.isInteger(m),'actual width');
    const q=i=>d[i]+d[d.length-1-i];
    return [q(0),q(m-1),q(m-2),q(m-3)];
  }
  function physical(n){
    const d=n.toString().split('').map(Number).reverse(),L=d.length,s=stock(n),m=(L-s)/2;
    assert(s>0&&m>=3&&Number.isInteger(m));
    let c=[0];for(let i=0;i<L;i++)c.push(Math.floor((d[i]+d[L-1-i]+c[i])/10));
    assert(c[m+s]===1,'literal stock high carry');
    let v=step(n),s1=stock(v),g=+(v.toString().length>L),a=c[m-3],h=c[L-1],b=1-c[m],loss=g?1:b?2:0;
    assert(g===c[L]);
    if(s<loss)return {overshoot:true,v};
    assert(s1===s-loss,'stock normalization');
    const old=project(n,s),nxt=project(v,s1),pred=next(old,a,h,!!g);
    assert(valid(...old)&&valid(...nxt)&&pred.s.every((x,i)=>x===nxt[i]),'actual carry projection');
    assert(pred.e===(g?'G':b?'B':'F'),'calendar');
    const w=pred.e==='B'?3:pred.e==='G'?-2:0;
    assert(p[idx(...nxt)]>=p[idx(...old)]+w,'physical potential');
    assert(!palindrome(v),'epoch safety control');
    return {v,s1,e:pred.e};
  }
  let root=BigInt('929099999999999909999999909999999953719008264462800917355371900806'),n=root;
  const pre=[2,1,1,0,62],widths=[66,67,67,68,68],clock=['G','F','G','F'];
  assert(stock(root)===pre[0]&&root.toString().length===widths[0]);
  for(let i=0;i<4;i++){const old=n;n=step(n);assert(stock(n)===pre[i+1]);assert(n.toString().length===widths[i+1]);assert(!palindrome(n));assert((n.toString().length>old.toString().length?'G':'F')===clock[i]);}
  assert(n.toString()==='418'+'9'.repeat(62)+'913');
  const birth=n;let G=0,B=0,F=0,calendar='';
  while(stock(n)>0){const t=physical(n);assert(!t.overshoot);n=t.v;calendar+=t.e;if(t.e==='G')G++;else if(t.e==='B')B++;else F++;}
  assert(G===44&&B===9&&F===50&&n.toString().length===112);
  const post=step(n);assert(stock(post)===0&&!palindrome(post));
  // Independent literal controls from deterministic cap widths and stocks.
  let seed=123456789,controls=0,overshoots=0;
  function rnd(m){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%m;}
  for(let i=0;i<4096;i++){
    const m=3+rnd(5),P=10**m,A=P/10+rnd(P-P/10),C=rnd(P),s=1+rnd(16);
    let v=BigInt(String(A)+'9'.repeat(s)+String(C).padStart(m,'0'));
    if(stock(v)!==s)continue;
    const r=physical(v);if(r.overshoot)overshoots++;else controls++;
  }
  // Extract a cycle in the tight finite relaxation. It is NOT a physical recurrence.
  const adj=Array.from({length:N},()=>[]);
  for(let e=0;e<src.length;e++)if(p[dst[e]]===p[src[e]]+wt[e])adj[src[e]].push(e);
  let color=new Uint8Array(N),parent=new Int32Array(N).fill(-1),cyc=null;
  for(let r=0;r<N&&!cyc;r++)if(!color[r]){
    color[r]=1;const stack=[[r,0]];
    while(stack.length&&!cyc){const top=stack[stack.length-1],u=top[0];if(top[1]>=adj[u].length){color[u]=2;stack.pop();continue;}
      const e=adj[u][top[1]++],v=dst[e];
      if(!color[v]){color[v]=1;parent[v]=e;stack.push([v,0]);}
      else if(color[v]===1){let path=[e],w=u;while(w!==v){const a=parent[w];path.push(a);w=src[a];}path.reverse();cyc=path;}
    }
  }
  assert(cyc&&cyc.length>0,'tight cycle');
  const localCycle={start:decode(src[cyc[0]]),calendar:cyc.map(e=>events[e]).join(''),states:cyc.map(e=>decode(dst[e]))};
  const result={states:N,edges:src.length,rounds:round,range:[min,max],terminal,source:root.toString(),birth:birth.toString(),epoch:{G,B,F,calendar,contact:n.toString(),post:post.toString(),postStock:stock(post)},controls,overshoots,localCycle};
  if(includeTable){
    const groupHeads=[1,2,4,7,8,10,11,14,16],rows=[],seen=new Map(),maps=[];
    for(const Q of groupHeads)for(let x=0;x<18;x++){
      let code=0n,k=1n;
      for(let y=0;y<19;y++){
        let a=0n,b=1n;for(let z=0;z<19;z++){a+=BigInt(p[idx(Q,x,y,z)])*b;b*=7n;}
        let key=a.toString();if(!seen.has(key)){seen.set(key,rows.length);rows.push(key);}
        code+=BigInt(seen.get(key))*k;k*=512n;
      }maps.push(code.toString());
    }
    assert(rows.length===371&&maps.length===162);
    const group=Q=>Q===1?0:Q<=3?1:Q<=6?2:Q===7?3:Q<=9?4:Q===10?5:Q<=13?6:Q<=15?7:8;
    for(let i=0;i<N;i++){const [Q,x,y,z]=decode(i);const j=Number(BigInt(maps[group(Q)*18+x])/512n**BigInt(y)%512n);const v=Number(BigInt(rows[j])/7n**BigInt(z)%7n);assert(v===p[i],'encoded potential');}
    result.rows=rows;result.maps=maps;
  }
  return result;
}
const r=check(process.argv.includes('--table'));
console.log(JSON.stringify(r,null,2));
