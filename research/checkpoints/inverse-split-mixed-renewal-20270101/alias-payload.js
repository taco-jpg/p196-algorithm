function run(trials=1800,depth=42,beam=5){
let rng=270101196;function rand(n){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n}
const S={roots:0,forward:0,backAttempts:0,backViable:0,backward:0,splits:0,births:0,controls:0,joins:0,cycles:0,maxForward:0,maxBackward:0};
const key=JSON.stringify, count=s=>s.r.reduce((n,x)=>n+x[2],0);
function full(s,v=[]){let h=[],i=0;for(let [a,n,m] of s.r){let k=n+(m?(v[i++]||0):0);if(k<1)throw Error("negative");for(let j=0;j<k;j++)h.push(a)}return h.concat(s.c===null?[]:[s.c],h.slice().reverse())}
function norm(q){let d=[],c=0;for(let a of q){let x=a+c;d.push(x%10);c=x/10|0}if(c)d.push(c);return {d,g:c,q:d.map((x,i)=>x+d[d.length-1-i])}}
function safe(s){let q=full(s);return q[0]>0&&q.some(x=>x>=10)&&q.some(x=>x!==0&&x!==11)}
function groups(h){let r=[];for(let a of h){let x=r.at(-1);if(x&&x[0]===a)x[1]++;else r.push([a,1,0])}return r}
const tab=[[],[]];for(let g=0;g<2;g++)for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let z=0;z<(g?10:1);z++){let p=(2*l+h)*10+z;tab[g][p]=Array.from({length:19},()=>[]);for(let q=0;q<19;q++)for(let v=0;v<2;v++){if(((q+v)/10|0)!==h)continue;let A=(q+l)%10,B=(q+v)%10,u=(q+l)/10|0,y=A+(g?z:B),n=(2*u+v)*10+(g?B:0);tab[g][p][y].push([q,n])}}
function apply(e,v){if(v.some((x,i)=>x<e.min[i]))return null;let w=e.b.slice();v.forEach((x,i)=>w[e.f[i]]+=x);return w.some(x=>x<0)?null:w}
function control(e){if((S.forward+S.backward)%13)return;let v=e.min.map(x=>x+rand(6)+8),w=apply(e,v);if(!w)return;let Q=full(e.s,v),Y=norm(Q),R=full(e.t,w);if(Y.g!==e.g||key(Y.q)!==key(R))throw Error("coefficient control");let X=BigInt(Y.d.slice().reverse().join("")),rev=x=>BigInt(x.toString().split("").reverse().join("")),W=X+rev(X);if(W!==BigInt(norm(R).d.slice().reverse().join(""))||X===rev(X)||W===rev(W))throw Error("integer control");S.controls++}
function back(t,g){S.backAttempts++;let odd=g?t.c===null:t.c!==null,extra=null,tokens=[],id=0,nt=count(t),base=[],tags=0;
for(let j=0;j<t.r.length;j++){let [y,n,m]=t.r[j];if(!m){for(let k=0;k<n;k++)tokens.push([y,-1]);continue}
let b=rand(5),k=rand(4)===0?0:1+Number(rand(3)===0);if(j===0)b=Math.max(1,b);if(!k)b=Math.max(2,b);let cuts=Array.from({length:k},()=>rand(b+1)).sort((a,b)=>a-b);if(j===0)cuts=cuts.map(x=>Math.max(1,x));base.push(b-2);for(let l=0;l<=b;l++){for(let c of cuts)if(c===l){tokens.push([y,id]);tags++}if(l<b)tokens.push([y,-1])}id++}
if(g&&odd){let a=tokens.pop();if(!a||a[1]!==-1||t.r.at(-1)[2])return null;extra=a[0]}
if(!tokens.length||tokens[0][1]>=0||tags===0||tags>6)return null;
function terminal(p){let l=p>=20?1:0,h=(p/10|0)%2,z=p%10;if(!odd)return l===h&&(!g||t.c===2*z)?[null]:[];let c=[];for(let x=0;x<=18;x+=2)if(((x+l)/10|0)===h&&(g?(x+l)%10+z===extra:2*((x+l)%10)===t.c))c.push(x);return c}
let memo=Array.from({length:tokens.length+1},()=>new Int8Array(40).fill(-1));
function opts(i,p){let [y,tag]=tokens[i];return tab[g][p][y].filter(([q,n])=>(i||q>0)&&(tag<0||p===n))}
function good(i,p){if(memo[i][p]>=0)return !!memo[i][p];let x=i===tokens.length?terminal(p).length>0:opts(i,p).some(([,n])=>good(i+1,n));memo[i][p]=+x;return x}
let p=g?11:0;if(!good(0,p))return null;S.backViable++;
let a=[];for(let i=0;i<tokens.length;i++){let o=opts(i,p).filter(([,n])=>good(i+1,n));let [q,n]=o[rand(o.length)],tag=tokens[i][1],x=a.at(-1);if(!x||x.q!==q){x={q,n:0,ids:[]};a.push(x)}if(tag<0)x.n++;else x.ids.push(tag);p=n}
let c=terminal(p),r=[],f=[],b=base.slice(),min=[];for(let x of a){if(!x.ids.length){r.push([x.q,x.n,0]);continue}if(x.ids.some(i=>i!==x.ids[0]))return null;let j=x.ids[0];r.push([x.q,2,1]);f.push(j);b[j]+=2-x.n;min.push(Math.max(0,x.n-2))}
let s={r,c:c[rand(c.length)]};if(!f.length||!safe(s)||full(s).length>150)return null;
if(full(s).length+g!==full(t).length+2*b.reduce((x,y)=>x+y,0))throw Error("width");
let e={s,t,g,f,b,min};S.backward++;S.splits+=f.length-new Set(f).size;S.births+=nt-new Set(f).size;control(e);return e}
function forward(s){let Q=full(s),Y=norm(Q),g=Y.g,h=Q.length>>1,c=s.c,port=g?11:0,tokens=[],i=0,ix=0;
for(let [a,n,m] of s.r){for(let j=0;j<n;j++){let low=port>=20?1:0,hi=(port/10|0)%2,z=port%10,v=0;
 // Actual high carry independently computed from full row.
 let k=Q.length-i-1,C=0;for(let u=0;u<k;u++)C=(Q[u]+C)/10|0;v=C;
 let next=(2*((a+low)/10|0)+v)*10+(g?(a+v)%10:0),y=(a+low)%10+(g?z:(a+v)%10);
 if(((a+v)/10|0)!==hi)throw Error("port");
 tokens.push([y,-1]);port=next;i++;
 if(m&&j===0){let o=[];for(let y=0;y<19;y++)if(tab[g][port][y].some(([q,n])=>q===a&&n===port))o.push(y);if(o.length!==1)return null;tokens.push([o[0],ix++])}
}}
if(g&&c!==null)tokens.push([Y.q[h],-1]);
let a=[];for(let [y,tag] of tokens){let x=a.at(-1);if(!x||x.y!==y){x={y,n:0,ids:[]};a.push(x)}if(tag<0)x.n++;else x.ids.push(tag)}
let r=[],b=[],f=Array(ix),min=Array(ix).fill(0);for(let x of a){let birth=!x.ids.length&&x.n>=2&&rand(11)===0;if(x.ids.length||birth){let j=b.length;r.push([x.y,2,1]);b.push(x.n-2);for(let k of x.ids)f[k]=j}else r.push([x.y,x.n,0])}
let t={r,c:Y.q.length%2?Y.q[Y.q.length>>1]:null};if(!safe(t)||full(t).length>150||b.length>6)return null;
let e={s,t,g,f,b,min};if(full(s).length+g!==full(t).length+2*b.reduce((x,y)=>x+y,0))throw Error("forward width");S.forward++;control(e);return e}
function certify(es){S.cycles++;let n=count(es[0].s),f=Array.from({length:n},(_,i)=>i),b=Array(n).fill(0);for(let e of es){let w=e.b.slice();b.forEach((x,i)=>w[e.f[i]]+=x);f=f.map(i=>e.f[i]);b=w}if(b.length!==n||b.reduce((a,x)=>a+x,0)<=0)return null;
let ind=Array(n).fill(0),v=Array(n).fill(0),z=b.slice(),queue=[];f.forEach(i=>ind[i]++);ind.forEach((x,i)=>{if(!x)queue.push(i)});for(let i of queue){v[i]=z[i];if(v[i]<0)return null;let j=f[i];z[j]+=v[i];if(!--ind[j])queue.push(j)}
let seen=new Set();for(let i=0;i<n;i++){if(!ind[i]||seen.has(i))continue;let cyc=[],j=i;do{cyc.push(j);seen.add(j);j=f[j]}while(j!==i);if(cyc.reduce((a,k)=>a+z[k],0)<0)return null;v[i]=10000;for(let k of cyc.slice(1)){let p=cyc[cyc.indexOf(k)-1];v[k]=v[p]+z[k]}}
let w=v.slice();for(let e of es){w=apply(e,w);if(!w)return null}if(w.some((x,i)=>x<v[i]))return null;return {v,w,es}}
let witness=null;
for(let trial=0;trial<trials&&!witness;trial++){
// Plant an exact growth alias payload between genuine initial and terminal ports.
let alpha=1+rand(8),first=rand(2),nr=2+rand(5),h=[],goal=first?30+alpha:alpha;
function edges(p){let a=[];for(let y=0;y<19;y++)for(let [q,n] of tab[1][p][y])a.push({q,n,y});return a}
let queue=[{p:11,w:[]}],seenP=new Set([11]),prefix=null;
for(let a of queue){if(a.p===goal&&a.w.length){prefix=a.w;break}for(let e of edges(a.p)){if(!a.w.length&&!e.q)continue;if(seenP.has(e.n))continue;seenP.add(e.n);queue.push({p:e.n,w:[...a.w,e.q]})}}
if(!prefix)continue;
h.push(...prefix);let payload=[];
for(let i=0;i<nr;i++){let q=alpha+9*((first+i)%2);payload.push(...Array(2+rand(7)).fill(q))}
h.push(...payload);let last=(first+nr-1)%2,port=(last?30:0)+alpha;
// Either stop at the real even center, or add random real columns and terminate.
let tail=[];for(let i=0,n=rand(8);i<n;i++){let o=edges(port),e=o[rand(o.length)];tail.push(e.q);port=e.n}
let l=port>=20?1:0,H=(port/10|0)%2,cs=[];if(l===H)cs.push(null);for(let c=0;c<=18;c+=2)if(((c+l)/10|0)===H)cs.push(c);
if(!cs.length)continue;let center=cs[rand(cs.length)];h.push(...tail);
let Q=h.concat(center===null?[]:[center],h.slice().reverse()),Y=norm(Q);
if(Y.g!==1||Y.q.slice(prefix.length,prefix.length+payload.length).some(q=>q!==2*alpha))throw Error("alias payload");
S.payloadControls=(S.payloadControls||0)+1;
if(rand(3)===0)Q=Y.q;
let r=groups(Q.slice(0,Q.length>>1)),can=r.filter(x=>x[1]>=2);if(!can.length)continue;
for(let j=0,n=1+rand(Math.min(can.length,5));j<n;j++){let x=can.splice(rand(can.length),1)[0];x[1]=2;x[2]=1}
let root={r,c:Q.length%2?Q[Q.length>>1]:null};if(!safe(root))continue;S.roots++;
let path=[],fmap=new Map([[key(root),0]]),t=root;for(let d=0;d<depth;d++){let e=forward(t);if(!e)break;path.push(e);t=e.t;S.maxForward=Math.max(S.maxForward,d+1);let k=key(t);if(fmap.has(k)){witness=certify(path.slice(fmap.get(k)));if(witness)break}else fmap.set(k,path.length)}
if(witness)break;let front=[{t:root,es:[]}];for(let d=0;d<12&&front.length&&!witness;d++){let nxt=[],seen=new Set();for(let p of front){for(let j=0;j<10;j++){let e=back(p.t,j%2);if(!e)continue;let k=key(e.s),es=[e,...p.es];S.maxBackward=Math.max(S.maxBackward,d+1);if(fmap.has(k)){S.joins++;witness=certify([...path.slice(0,fmap.get(k)),...es]);if(witness)break}if(!seen.has(k)){seen.add(k);nxt.push({t:e.s,es})}}if(witness)break}nxt.sort((a,b)=>full(a.t).length-full(b.t).length);front=nxt.slice(0,beam)}
}
return {trials,depth,beam,rng:rng>>>0,stats:S,witness}
}
console.log(JSON.stringify(run(...process.argv.slice(2).map(Number)),null,2));
