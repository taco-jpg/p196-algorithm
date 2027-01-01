'use strict';
function inverseGame(A=[2,5,8],a0=2,cap=250000){
const cal=[1,0,0,0,1,0,0,0],base=cal.map(g=>g?40:4),fac=[1];for(let i=0;i<base.length;i++)fac.push(fac[i]*base[i]);const root=11*fac[0]+11*fac[4],H=[[10,4,6],[1,5,10],[2,11,1],[5,2,3],[10,4,6],[1,5,10],[2,11,1],[5,2,3],[10,4,6]];
function dec(s){return base.map((b,i)=>Math.floor(s/fac[i])%b)}
function one(v,q,g){let l=g?Math.floor(v/20):v>>1,h=g?Math.floor(v/10)%2:v&1,y=g?v%10:0,ln=Math.floor((q+l)/10),lo=q+l-10*ln,out=[];for(let hn=0;hn<=1;hn++){let hi=q+hn-10*h;if(hi<0||hi>9)continue;out.push([g?20*ln+10*hn+hi:2*ln+hn,g?y+lo:lo+hi])}return out}
function trans(s,q,expected,canon=false){let st=dec(s),rows=[[0,q,0]];for(let i=0;i<8;i++){let nxt=[];for(let [acc,r,mask] of rows)for(let [sn,v] of one(st[i],r,cal[i])){if(expected&&v!==expected[i])continue;if(canon&&i===0&&Math.floor(sn/10)%2!==0)continue;nxt.push([acc+sn*fac[i],v,mask|(i===3?v&1:0)])}rows=nxt;if(!rows.length)break}return rows}
function term(s){let d=dec(s),v=d[0],l=Math.floor(v/20),h=Math.floor(v/10)%2;if(l!==h)return false;let c=2*(v%10);for(let i=1;i<=3;i++){let q=c+(d[i]>>1)-10*(d[i]&1);if(q<0||q>9)return false;c=2*q}v=d[4];l=Math.floor(v/20);h=Math.floor(v/10)%2;let z=c+l-10*h;if(z<0||z>9)return false;let q=z+v%10,ls=[q];for(let i=5;i<8;i++){let nxt=[];for(let r of ls)for(let [sn,v] of one(d[i],r,0))if((sn>>1)===(sn&1))nxt.push(v);ls=nxt}return ls.includes(9)}
let pre=new Set([2*root]);for(let j=0;j<3;j++){let nxt=new Set;for(let k of pre)for(let [s,q,m] of trans(k>>1,H[0][j],H.slice(1).map(a=>a[j])))nxt.add(2*s+((k&1)|m));pre=nxt}
const label=q=>q>0&&q<9?q:q>9&&q<18?q-9:0,alpha=new Set(A);
function terminal(k,b){for(let [s,r,m] of trans(k>>1,a0,null,true))if(label(r)===b)for(let [sn,q,m2] of trans(s,9,null,true))if(q===a0&&((k&1)|m|m2)&&term(sn))return true;return false}

const pi=(r,t)=>{while(t--)r=4*r%9;return r};
const memo=new Map,tm=new Map;
function choices(k,r,t){let a=pi(r,t),b=pi(r,t+1),key=k*9+a;if(memo.has(key))return memo.get(key);let out=new Set;for(let [sn,v,m] of trans(k>>1,a,null,true))if(label(v)===b)out.add(2*sn+((k&1)|m));let z=[...out];memo.set(key,z);return z}
function can(k,b){let key=9*k+b;if(!tm.has(key))tm.set(key,terminal(k,b));return tm.get(key)}
let queue=[],seen=new Map,edges=[];
function push(q,parent=null){let key=q.join(',');if(seen.has(key))return seen.get(key);let n=queue.length;seen.set(key,n);queue.push({q,parent});return n}
let pp=[...pre];for(let a of pp)for(let b of pp)for(let c of pp)push([a,b,c]);let starts=queue.length,arcs=0;
for(let i=0;i<queue.length;i++){let {q}=queue[i],out=[];for(let r of A){let a=choices(q[0],r,0),b=choices(q[1],r,1),c=choices(q[2],r,2);if(!a.length||!b.length||!c.length)continue;let mask=0;for(let t=0;t<3;t++)if(can(q[t],pi(r,t+1)))mask|=1<<t;for(let x of a)for(let y of b)for(let z of c){let j=push([x,y,z],{i,r});out.push({j,r,mask});if(queue.length>cap)return{phase:'cap',states:queue.length,processed:i,starts,memo:memo.size,arcs}}}edges.push(out);arcs+=out.length}
let n=queue.length,live=new Uint8Array(3*n).fill(1),counts=[],appendArcs=0;for(let i=0;i<n;i++)for(let t=0;t<3;t++)for(let e of edges[i])if(e.mask>>t&1)appendArcs++;
while(true){let nxt=new Uint8Array(3*n),k=0;for(let i=0;i<n;i++)for(let t=0;t<3;t++)if(live[3*i+t]&&edges[i].some(e=>(e.mask>>t&1)&&live[3*e.j+(t+1)%3])){nxt[3*i+t]=1;k++}let old=live.reduce((a,b)=>a+b,0);counts.push(k);live=nxt;if(!k||k===old)break}
let v=live.findIndex(x=>x);if(v<0)return{phase:'done',states:n,arcs,appendArcs,starts,counts,live:0,memo:memo.size};
let path=[],u=Math.floor(v/3),at=v%3;while(queue[u].parent){let p=queue[u].parent;path.push(p.r);u=p.i}path.reverse();
let cyc=[],vis=new Map;while(!vis.has(v)){vis.set(v,cyc.length);let i=Math.floor(v/3),t=v%3,e=edges[i].find(e=>(e.mask>>t&1)&&live[3*e.j+(t+1)%3]);cyc.push({state:queue[i].q,t,r:e.r});v=3*e.j+(t+1)%3;}return {phase:'positive',states:n,arcs,appendArcs,starts,counts,path,initialPhase:at,cycleStart:vis.get(v),cyc,live:live.reduce((a,b)=>a+b,0)}
}
console.log(JSON.stringify(inverseGame([1,2,3,4,5,6,7,8],2)));
