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

function getterm(k){let mask=0;for(let [s,r,m] of trans(k>>1,a0,null,true)){let b=label(r);if(!alpha.has(b))continue;for(let [sn,q,m2] of trans(s,9,null,true))if(q===a0&&((k&1)|m|m2)&&term(sn))mask|=1<<b}return mask}
let queue=[...pre],ids=new Map(queue.map((k,i)=>[k,i])),edges=[],terms=[],rev=[],arcs=0,starts=queue.length;
for(let i=0;i<queue.length;i++){let k=queue[i],ar=[],dup=new Set;terms.push(getterm(k));for(let a of A)for(let [sn,r,m] of trans(k>>1,a,null,true)){let b=label(r);if(!alpha.has(b))continue;let t=2*sn+((k&1)|m),j=ids.get(t);if(j===undefined){j=queue.length;ids.set(t,j);queue.push(t);if(queue.length>cap)return{phase:'D1cap',states:queue.length,processed:i}}let key=81*j+9*a+b;if(dup.has(key))continue;dup.add(key);ar.push(j,a,b);if(!rev[j])rev[j]=[];rev[j].push(i);arcs++}edges.push(ar)}
let good=[],live=new Uint8Array(queue.length);for(let i=0;i<terms.length;i++)if(terms[i]){live[i]=1;good.push(i)}let termCount=good.length,multiTerm=terms.filter(m=>m&&(m&(m-1))).length;for(let i=0;i<good.length;i++)for(let j of rev[good[i]]||[])if(!live[j]){live[j]=1;good.push(j)}
let start=Array.from({length:starts},(_,i)=>i).filter(i=>live[i]),gcount=good.length,garcs=0;
for(let i=0;i<edges.length;i++){if(!live[i]){edges[i]=[];continue}let a=[];for(let j=0;j<edges[i].length;j+=3)if(live[edges[i][j]]){a.push(...edges[i].slice(j,j+3));garcs++}edges[i]=a}
let examples=[];function collect(i,path,n){if(n===0){if(terms[i])examples.push({word:path,terminal:terms[i]});return}let ar=edges[i];for(let j=0;j<ar.length;j+=3)collect(ar[j],[...path,ar[j+1]],n-1)}for(let i of start)collect(i,[],6);let receipt={examples,D1states:queue.length,D1arcs:arcs,D1term:termCount,D1live:gcount,D1liveArcs:garcs,D1roots:start.length,multiTerm};
function counts1(nmax){let out=[],v=new Map(start.map(i=>[i,1n]));for(let n=0;n<=nmax;n++){let acc=0n;for(let[i,c]of v)if(terms[i])acc+=c;out.push(acc.toString());let next=new Map;for(let [i,c]of v){let ar=edges[i];for(let j=0;j<ar.length;j+=3){let k=ar[j];next.set(k,(next.get(k)||0n)+c)}}v=next}return out}
receipt.counts1=counts1(20);if(!start.length)return{phase:'D1empty',...receipt};
/* If D1 is finite and nonempty, cannot be closed (output length+1). */
let gdegree=new Uint32Array(queue.length),rg=[];for(let i of good){let ar=edges[i];for(let j=0;j<ar.length;j+=3){gdegree[i]++;let k=ar[j];if(!rg[k])rg[k]=[];rg[k].push(i)}}let sinks=good.filter(i=>gdegree[i]===0);for(let i=0;i<sinks.length;i++)for(let j of rg[sinks[i]]||[])if(--gdegree[j]===0)sinks.push(j);receipt.D1cyclic=gcount-sinks.length;if(!receipt.D1cyclic)return{phase:'D1finite',...receipt};
/* D2 product: input x, first output y; second internal path reads y, then terminal-emitted body label b. */
let pqueue=[],pids=new Map,pedges=[],pterms=[],parcs=0;
function ppush(a,b){let key=a*queue.length+b,id=pids.get(key);if(id!==undefined)return id;id=pqueue.length;pids.set(key,id);pqueue.push([a,b]);return id}
for(let a of start)for(let b of start)ppush(a,b);let pst=pqueue.length;
function pterm(a,b){if(!terms[a])return false;let ar=edges[b];for(let j=0;j<ar.length;j+=3)if((terms[a]>>ar[j+1]&1)&&terms[ar[j]])return true;return false}
for(let i=0;i<pqueue.length;i++){let[a,b]=pqueue[i];pterms.push(pterm(a,b));let ea=edges[a],eb=edges[b],bucket=Array.from({length:9},()=>[]);for(let j=0;j<eb.length;j+=3)bucket[eb[j+1]].push(eb[j]);let ar=[],dup=new Set;for(let j=0;j<ea.length;j+=3)for(let z of bucket[ea[j+2]]){let k=ppush(ea[j],z),lab=ea[j+1],key=9*k+lab;if(dup.has(key))continue;dup.add(key);ar.push(k,lab);parcs++;if(pqueue.length>cap)return{phase:'D2cap',D2states:pqueue.length,processed:i,...receipt}}pedges.push(ar)}
let v=new Map(Array.from({length:pst},(_,i)=>[i,1n])),counts2=[];
for(let n=0;n<=20;n++){let acc=0n;for(let[i,c]of v)if(pterms[i])acc+=c;counts2.push(acc.toString());let next=new Map;for(let[i,c]of v){let ar=pedges[i];for(let j=0;j<ar.length;j+=2){let k=ar[j];next.set(k,(next.get(k)||0n)+c)}}v=next}
return{phase:'done',...receipt,D2states:pqueue.length,D2arcs:parcs,D2term:pterms.filter(Boolean).length,counts2,firstDiff:receipt.counts1.findIndex((x,i)=>x!==counts2[i])}
}
console.log(JSON.stringify(inverseGame([1,2,3,4,5,6,7,8],2)));
