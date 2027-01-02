// Exact FGF transition N=33T -> 33U, pal T,U over digits 0..3, outer1.
const assert=require('node:assert/strict');
const G=[0,1,0],S=[],E=[],T=[],I=new Map;
const init=[0,0,0,0,0,0,...G.flatMap(g=>[0,g,g?1:-1]),0,0];
const id=a=>{const k=a.join(',');if(!I.has(k)){I.set(k,S.length);S.push(a)}return I.get(k)};
id(init);
function mul(x,p,L,H){let r=3*(x+p),l=Math.floor((r+L)/10),a=(r+L)%10,A=[];for(let h=0;h<2;h++)if(Math.floor((r+h)/10)===H)A.push([l,h,a,(r+h)%10]);return A}
function change(P,i,vals){let R=P.slice();R.splice(i,3,...vals);return R}
function run(P,k,a,b,mask,out){mask|=(a!==b)<<k;if(k===3)return out.push({P,a,b,mask});let i=3*k,[l,h,d]=P.slice(i,i+3),q=a+b,ll=Math.floor((q+l)/10);for(let hh=0;hh<2;hh++)if(Math.floor((q+hh)/10)===h){let ah=(q+hh)%10;run(change(P,i,[ll,hh,G[k]?ah:-1]),k+1,(q+l)%10,G[k]?d:ah,mask,out)}}
function finish(P,k,A,C,mask,out){if(k===3)return out.push({A,C,mask});let i=3*k,[l,h,d]=P.slice(i,i+3);
function rec(j,l,h,d,B,mask){if(j<A.length){let [a,b]=A[j],q=a+b;mask|=(a!==b)<<k;for(let hh=0;hh<2;hh++)if(Math.floor((q+hh)/10)===h)rec(j+1,Math.floor((q+l)/10),hh,G[k]?(q+hh)%10:-1,[...B,[(q+l)%10,G[k]?d:(q+hh)%10]],mask);return}
if(C===null){if(l===h)finish(P,k+1,B,G[k]?d:null,mask,out)}else {let q=2*C;if(Math.floor((q+l)/10)!==h)return;let c=(q+l)%10;if(G[k])finish(P,k+1,[...B,[c,d]],null,mask,out);else finish(P,k+1,B,c,mask,out)}}
rec(0,l,h,d,[],mask)}
function ends(s){let [x,L,H,y,A,B,...P]=s,mask=P.pop(),start=P.pop(),out=[];if(!start)return out;
for(let odd of [0,1]){let C=null;if(odd){if(L!==H)continue}else{if(Math.floor((6*x+L)/10)!==H)continue;C=(6*x+L)%10}
let F=[];finish(P,0,[],C,mask,F);for(let f of F){let M=f.mask;for(let[a,b]of f.A)M|=(a!==b)<<3;if(M!==15)continue;
if(odd){if(f.A.length||f.C===null||Math.floor((6*y+A)/10)!==B||(6*y+A)%10!==f.C)continue;out.push({odd,tail:null})}
else {if(f.A.length!==1||f.C!==null)continue;for(let z=0;z<=3;z++)for(let [l,h,a,b]of mul(z,y,A,B))if(l===h&&a===f.A[0][0]&&b===f.A[0][1])out.push({odd,tail:z})}
}}return out}
for(let i=0;i<S.length;i++){let s=S[i],[xp,L,H,yp,A,B,...P]=s,mask=P.pop(),beg=P.pop(),edges=[];for(let x=0;x<=3;x++)if(beg||x===1)for(let [l,h,a,b]of mul(x,xp,L,H)){if(!beg&&b===0)continue;let R=[];run(P,0,a,b,mask,R);for(let r of R)for(let y=0;y<=3;y++)if(beg||y===1)for(let [al,bh,aa,bb]of mul(y,yp,A,B))if(aa===r.a&&bb===r.b&& (beg||bb!==0))edges.push({j:id([x,l,h,y,al,bh,...r.P,1,r.mask]),x,y})}E.push(edges);T.push(ends(s))}
const live=new Set(S.map((_,i)=>i).filter(i=>T[i].length));let ch=true;while(ch){ch=false;for(let i=0;i<E.length;i++)if(!live.has(i)&&E[i].some(r=>live.has(r.j))){live.add(i);ch=true}}
const stats={states:S.length,edges:E.reduce((a,b)=>a+b.length,0),terminal:T.filter(x=>x.length).length,live:live.size};
assert.deepEqual(stats,{states:161,edges:329,terminal:14,live:52});
assert(live.has(0));const first=E[0].filter(r=>live.has(r.j));assert.equal(first.length,1);assert.deepEqual([first[0].x,first[0].y],[1,1]);assert(E[first[0].j].filter(r=>live.has(r.j)).every(r=>r.x===0&&(r.y===1||r.y===2)));
const pal=(a,odd)=>a.concat(a.slice(0,a.length-odd).reverse()).join('');
const Q=[[0,[],[]]],seen=new Set([0]);let checked=0;
for(let i=0;i<Q.length;i++){let[s,x,y]=Q[i];for(let t of T[s]){let X=pal(x,t.odd),Y=pal(y.concat(t.tail===null?[]:[t.tail]),1-t.odd);let n=33n*BigInt(X);for(let j=0;j<3;j++){let b=n.toString();assert(b!==[...b].reverse().join(''));n+=BigInt([...b].reverse().join(''));assert.equal(n.toString().length-b.length,G[j])}assert.equal(n,33n*BigInt(Y));let b=n.toString();assert(b!==[...b].reverse().join(''));checked++}for(let r of E[s])if(live.has(r.j)&&!seen.has(r.j)){seen.add(r.j);Q.push([r.j,[...x,r.x],[...y,r.y]])}}
console.log(JSON.stringify({...stats,checked,headObstruction:"10 -> 11 or 12"}));
