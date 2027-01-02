// Actual P53 prefix, immortal-leading-defect no-go, and positive relaxed cycle audit.
const A=(x,m)=>{if(!x)throw Error(JSON.stringify(m))},R=n=>BigInt(String(n).split('').reverse().join(''));
const raw=":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<",q0=[...raw].map(x=>x.charCodeAt(0)-48).concat([9,9,9,9]),ds=q0.map(x=>x-9);
let D=BigInt(ds.map(x=>Math.max(x,0)).join('')+ds.map(x=>Math.max(-x,0)).reverse().join('')),rows=[];
for(let t=0;t<=12;t++){let d=String(D).split('').reverse().map(Number),L=d.length,C=[1];for(let i=0;i<L;i++)C.push(Math.floor((d[i]+9-d[L-1-i]+C[i])/10));let q=Array.from({length:L>>1},(_,i)=>9+d[L-1-i]-d[i]),l=Array.from({length:q.length+1},(_,i)=>1-C[i]),h=Array.from({length:q.length+1},(_,i)=>C[L-i]);rows.push({q,l,h,g:C[L]});D=10n**BigInt(L)+D-R(D)}
let J=54,c=rows.slice(0,12).map(r=>r.l[J]),g=rows.slice(0,12).map(r=>r.g);
A(c.join(',')==='1,0,0,1,0,1,0,1,1,0,1,0'&&g.join('')==='100010001000','actual P53 waveform');
for(let t=0;t<=12;t++){let r=rows[t];A(r.q[J-1]===9&&r.q[J]===9&&r.l[J]===r.l[J+1]&&r.h[J]===r.h[J+1]&&r.l[J]+r.h[J]===1,'actual Opp9 pump');A(r.q.slice(0,J).some(x=>x%2),'nonpal witness');if(t===12)break;
 let pending=1;for(let i=0;i<=J;i++){let q=r.q[i],l=r.l[i],h=r.h[i],ln=r.l[i+1],hn=r.h[i+1],a=(q+l)%10,b=(q+hn)%10,y=r.g?a+pending:a+b;A(Math.floor((q+l)/10)===ln&&Math.floor((q+hn)/10)===h&&y===rows[t+1].q[i],'original physical prefix');pending=b}}
A(rows[0].q.slice(0,J).join(',')===rows[12].q.slice(0,J).join(',')&&rows[0].l[J]===rows[12].l[J],'head period');
function gfp(E,all){let live=new Set(E.map((_,i)=>i)),counts=[];for(;;){let n=new Set([...live].filter(i=>all?E[i].every(j=>live.has(j)):E[i].some(j=>live.has(j))));counts.push(n.size);if(n.size===live.size)return {live:[...n],counts};live=n}}
let E=Array.from({length:108},(_,i)=>{let t=Math.floor(i/9),x=i%9,nt=(t+1)%12;
 if(g[t])return [nt*9+x];let out=[];for(let f of [0,1]){let y=2*x+c[t]+f;if(y!==9&&c[nt]===1-Number(y>=10))out.push(nt*9+y%10)}return out});
let G=gfp(E,false),xi=G.live.map(i=>i%9);A(G.live.length===12&&xi.join(',')==='6,6,3,6,4,4,0,1,3,3,6,3','unique immortal cycle');
let f=xi.map((x,t)=>g[t]?-1:xi[(t+1)%12]+10*(1-c[(t+1)%12])-2*x-c[t]);
let I=Array.from({length:1200},(_,i)=>{let t=Math.floor(i/100),a=Math.floor(i/10)%10,u=i%10,nt=(t+1)%12,l=1-c[t];return [0,1].map(k=>{let x=a+u+k,h=+(x>=10);if(!g[t]&&h!==f[t])return -1;return nt*100+10*(g[t]?xi[t]+h:x%10)+(a+u+l)%10})});
let I0=gfp(I,false),I1=gfp(I,true);A(I0.live.length===0&&I1.live.length===0,'no inner endpoint path for immortal leading defect');
// The two positive relaxed debt witnesses differ only at reset 0/2 vs 1/1.
// Exact first column q and all possible second column profiles are audited.
let xx=[6,6,3,6,4,4,0,0,2,2,4,3],ff=[0,1,0,1,0,1,0,1,0,0,0,0],qFirst=[6,12,6,13,7,12,4,10,0,2,6,13,6];
function step(q,t,l,h,d,k){if(Math.floor((q+k)/10)!==h)return null;let ln=Math.floor((q+l)/10),a=(q+l)%10,b=(q+k)%10,y=a+(g[t]?d:b);return {ln,a,b,y}}
let first=[];
function go(t,L,H,P){if(t===12){first.push({L,H,P});return}let l=t===11?c[t]:1-c[t],h=t===11?1-c[t]:ff[t],d=g[t]?xx[t]+ff[t]:0;
 for(let k=0;k<=1;k++){let a=step(qFirst[t],t,l,h,d,k);if(a&&a.y===qFirst[t+1])go(t+1,L.concat(a.ln),H.concat(k),P.concat(g[t]?a.b:0))}}
go(0,[],[],[]);A(first.length===8,'exact 8 first cut states');
let audit=[];
for(let {L,H,P} of first){let paths=Array.from({length:19},(_,q)=>({q,qs:[q],digits:[]})),counts=[];for(let t=0;t<12;t++){let next=[];for(let a of paths)for(let k=0;k<=1;k++){let r=step(a.q,t,L[t],H[t],P[t],k);if(r)next.push({q:r.y,qs:a.qs.concat(r.y),digits:a.digits.concat([[r.a,r.b]])})}paths=next;counts.push(paths.length)}
 A(paths.every(a=>a.qs.slice(5).every(q=>q===9)&&a.digits[10].join(',')==='9,0'),'all surviving second columns force extra erase');audit.push({L,H,P,counts,final:paths.length,sourceQ:[...new Set(paths.map(a=>a.qs[0]))]})}
A(audit.filter(a=>a.final===4).length===4&&audit.filter(a=>a.final===0).length===4,'four four / four dead');
console.log(JSON.stringify({status:'PASS',c,g,immortal:xi,leadingRounds:G.counts,innerExistRounds:I0.counts,innerRobustRounds:I1.counts,audit,scope:'true Opp9 exterior, first strict defect; no immortal fixed defect; exact two supplied relaxed drift1 cycles impossible'}));
