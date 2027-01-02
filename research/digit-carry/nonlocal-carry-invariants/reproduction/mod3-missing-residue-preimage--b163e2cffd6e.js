const K=30,cap=30000,mod=x=>(x%3+3)%3;
function choices(s,q){let [g,l,h,d]=s,lo=q+l,l1=+(lo>=10),a=lo%10,res=[];for(let h1=0;h1<=1;h1++){let b=q+h1;if(+(b>=10)===h)res.push([[g,l1,h1,g?b%10:0],a+(g?d:b%10),l1,h1,h]);}return res;}
const roots=[[0,0,0,0],[1,0,1,1]];
function finish(s,t){let [g,l,h,d]=s;if(t===19)return l===h?(g?[20+d]:[19]):null;let c=2*(t-20),u=c+l;if(+(u>=10)!==h)return null;return g?[d+u%10,19]:[20+u%10];}
function dfa(initial,next,accept){let ids=new Map(),states=[],rows=[],a=[];function id(set){let vals=[...new Map(set.map(v=>[v.join(','),v])).values()].sort((a,b)=>a.join(',').localeCompare(b.join(',')));let key=vals.map(v=>v.join(',')).join(';');if(!ids.has(key)){ids.set(key,states.length);states.push(vals);}return ids.get(key);}
id(initial);for(let i=0;i<states.length;i++){if(states.length>cap)return {unknown:true,n:states.length};let st=states[i];a[i]=st.some(accept)?1:0;let row=[];for(let x=0;x<K;x++){let out=[];for(let z of st)out.push(...next(z,x));row.push(id(out));}rows.push(row);}return minimize({rows,a});}
function minimize({rows,a}){let n=a.length,p=a.slice(),k=2,iterations=0;for(;;){let map=new Map(),v=new Array(n);for(let i=0;i<n;i++){let key=a[i]+':'+rows[i].map(x=>p[x]).join(',');if(!map.has(key))map.set(key,map.size);v[i]=map.get(key);}p=v;iterations++;if(map.size===k)break;k=map.size;}let r=[],f=[];for(let i=0;i<n;i++){if(!r[p[i]]){r[p[i]]=rows[i].map(x=>p[x]);f[p[i]]=a[i];}}
let ids=new Map([[p[0],0]]),st=[p[0]],rr=[],aa=[];for(let i=0;i<st.length;i++){aa[i]=f[st[i]];rr.push(r[st[i]].map(x=>{if(!ids.has(x)){ids.set(x,st.length);st.push(x);}return ids.get(x);}));}return {rows:rr,a:aa,raw:n,min:aa.length,iterations};}
function base(){// [g,l,h,d,started,delta,mask,carry_sum]
return dfa(roots.map(s=>[...s,0,0,0,0]),(v,x)=>{if(v[0]===2)return [];let [g,l,h,d,st,delta,mask,C]=v;if(x<19){if(!st&&x===0)return [];let D=mod(delta-x);return choices(v,x).map(([s,_,l1,h1,ho])=>[...s,1,D,mask|(1<<mod(D+l1))|(1<<mod(-D+h1)),mod(C+l1+ho)]);}
if(!st||!finish(v,x))return [];let massOK=mod(-delta+(x===19?0:x-20))===0;let CC=mod(C+(x===19?0:h));let mm=mask|(g?2:0);return massOK&&CC!==0&&mm!==7?[[2]]:[];},v=>v[0]===2);}
function pre(d){return dfa(roots.map(s=>[...s,0,0,0]),(v,x)=>{if(v[0]===2)return [];let [g,l,h,p,st,u,w]=v;let u1=d.rows[u][x];if(x<19){if(!st&&x===0)return [];return choices(v,x).map(([s,y])=>[...s,1,u1,d.rows[w][y]]);}if(!st||!d.a[u1])return [];let a=finish(v,x);if(!a)return [];for(let y of a)w=d.rows[w][y];return d.a[w]?[[2]]:[];},v=>v[0]===2);}
function word(n){let s=n.toString(),a=[];for(let i=0;i<Math.floor(s.length/2);i++)a.push(+s[i]+ +s[s.length-1-i]);a.push(s.length%2?20+ +s[Math.floor(s.length/2)]:19);return a;}
const rev=n=>BigInt(n.toString().split('').reverse().join(''));
function direct(n){let t=n+rev(n),s=t.toString().split('').reverse().map(Number),p=0,A=0,mask=0;for(let i=0;i<s.length-1;i++){p=mod(p+s[i]);let v=mod(-p);A=mod(A+v);mask|=1<<v;}let mass=mod(p+s.at(-1));return n.toString().length>=2&&mass===0&&A!==0&&mask!==7;}
function accepts(d,w){let p=0;for(let x of w)p=d.rows[p][x];return !!d.a[p];}
function witness(d){let q=[0],par=new Map([[0,null]]);for(let i=0;i<q.length;i++){let v=q[i];if(d.a[v]){let w=[];while(par.get(v)!==null){let [u,x]=par.get(v);w.push(x);v=u;}return w.reverse();}for(let x=0;x<K;x++){let w=d.rows[v][x];if(!par.has(w)){par.set(w,[v,x]);q.push(w);}}}return null;}
function run(){let d=base();let rec=[{raw:d.raw,min:d.min,w:witness(d)}];for(let n=10n;n<10000n;n++){if(accepts(d,word(n))!==direct(n))throw Error('bad base '+n);}
for(let step=1;step<=12;step++){let e=pre(d);if(e.unknown){rec.push(e);break;}rec.push({raw:e.raw,min:e.min,w:witness(e)});for(let n=10n;n<10000n;n++){if(accepts(e,word(n))!==(accepts(d,word(n))&&accepts(d,word(n+rev(n)))))throw Error('bad pre '+step+' '+n);}
if(JSON.stringify([d.rows,d.a])===JSON.stringify([e.rows,e.a])){rec.at(-1).stable=true;break;}if(!rec.at(-1).w)break;d=e;}
return rec;}
if(typeof module!=='undefined')console.log(JSON.stringify(run()));