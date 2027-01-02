'use strict';
const assert=require('node:assert/strict');
const H=[15,2,1,18,11,1,12,8,18,10,13,14,1,16,7,8,2,4,9,10,9,1,8,1,12,9,17,15,10,14,1,8,17,16,4,1,9,9,9,7,18],T=[1,7,6,3,13,7,16,2,18,2,0,17,14,12,7,4],W='GFGFFGFGFFFGFGFFGFFGF';
const rev=n=>BigInt([...String(n)].reverse().join(''));
function seed(L,M){let q=[...H,...Array(L).fill(0),...T,...Array(M).fill(9)],v=q.map(x=>Math.max(0,x-9)),u=q.map((x,i)=>x-v[i]);return BigInt(v.join('')+'8438'+u.reverse().join(''))}
function row(n){let d=[...String(n)].map(Number),N=d.length,p=d.map((x,i)=>x+d[N-1-i]),l=[0];for(let x of p)l.push(Math.floor((x+l.at(-1))/10));let q=p.slice(0,N>>1),best=[0,0];
 for(let i=0;i<q.length;){if(q[i]!==9){i++;continue}let e=i;while(e<q.length&&q[e]===9)e++;if(e-i>best[1]-best[0])best=[i,e];i=e;}
 let [a,b]=best;assert.ok(a>0&&b<q.length);assert.notEqual(l[a],l[N-a]);assert.equal(l[b],l[a]);assert.equal(l[N-b],l[N-a]);
 return {N,q,center:N%2?d[N>>1]:null,l,h:i=>l[N-i],a,b,ports:[l[a],l[N-a]]};
}
const wantLong=[[],[1,...Array(56).fill(0),1],[2,...Array(56).fill(0),2],[5,2,...Array(55).fill(0),2,4],[11,4,...Array(55).fill(0),4,9],[2,9,...Array(55).fill(0),9,9,9,7]];
const wantShort=[[],[2],[4],[7,6],[15,13],[11,8,0,8]];
const post=[[8,[4,11,8,0,8,0,7,18],[67,130],[0,1]],[17,[9,2,17,0,16,0,15,16],[67,130],[1,0]],[8,[7,12,10,8,7,7,6,13],[68,130],[0,1]]];
let base=[],rows=0,steps=0;
for(let M of [64,71]){
 let s=seed(7,M),b=seed(64,M),j=40,a=41+64,atContact=null;
 for(let t=0;t<=18;t++){
  const S=row(s);rows++;assert.notEqual(s,rev(s));assert.ok(S.b-S.a>=M-6);
  if(M===64)base.push(S);else{let q=S.q.slice();q.splice(S.a+1,M-64);assert.deepEqual(q,base[t].q);assert.equal(S.center,base[t].center);assert.equal(S.N,base[t].N+2*(M-64));}
  if(t<=16){const L=row(b);assert.equal(L.center,S.center);assert.equal(L.N-S.N,114);
   if(t<=11){let q=L.q.slice();q.splice(j+1,57);assert.deepEqual(q,S.q);}
   if(t===10){assert.equal(a-j-1,59);assert.equal(L.l[j+1],1);assert.equal(L.h(a),1);}
   if(t===11){atContact=S.N;assert.deepEqual(S.q.slice(46,48),[1,1]);assert.equal(S.l[47],0);assert.equal(S.h(47),0);}
   if(t>=12){let i=0,k=0;while(i<S.q.length&&S.q[i]===L.q[i])i++;while(k<S.q.length-i&&S.q[S.q.length-1-k]===L.q[L.q.length-1-k])k++;
    assert.deepEqual(L.q.slice(i,L.q.length-k),wantLong[t-11]);assert.deepEqual(S.q.slice(i,S.q.length-k),wantShort[t-11]);}
   if(t<16){let g=W[t]==='G';if(g)j++;else{j+=L.l[j+1];a-=L.h(a);}b+=rev(b);}
  }
  if(t===15){assert.deepEqual(S.q.slice(48,51),[13,9,13]);assert.equal(S.l[49],1);assert.equal(S.h(50),1);assert.equal(S.l[48],1);assert.equal(S.h(51),1);}
  if(t>=16){const [head,patch,gap,ports]=post[t-16];assert.equal(S.q[0],head);assert.deepEqual(S.q.slice(46,54),patch);assert.deepEqual([S.a,S.b],[gap[0],gap[1]+M-64]);assert.deepEqual(S.ports,ports);assert.equal(S.N-atContact,t===18?3:2);}
  if(t===16){assert.equal(S.l[49],0);assert.equal(S.h(50),0);}
  if(t===17){assert.equal(S.l[49],1);assert.equal(S.h(50),1);}
  if(t<18){const next=s+rev(s);const g=t<16?W[t]==='G':t===17;assert.equal(String(next).length-S.N,+g);steps++;s=next;}
 }
}
console.log('PASS',rows,'safe physical short rows;',steps,'literal original clocks; exact contact/rebirth/recontact, no steps beyond t18');
