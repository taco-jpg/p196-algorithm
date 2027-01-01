'use strict';
const r=(()=>{function paths(a,b,A,B){let out=new Set(),seen=new Set();function go(a,b,G,w){let k=a+','+b+','+G+','+w;if(seen.has(k))return;seen.add(k);if(G===1&&a===A&&b===B)out.add(w);for(let h2=0;h2<2;h2++){let h1=+(b+h2>=10),g=+(a+h1>=10);if(G+g>1)continue;let a1=g?a%10+1:2*a+h1,b1=(b+ +(a>=10))%10+(g?(a+h1)%10:(b+h2)%10);go(a1,b1,G+g,w+g)}}go(a,b,0,'');return [...out]}
let pairs=[];for(let u=2;u<=10;u++)for(let w=2;w<=10;w++)for(let d=0;d<=9;d++)for(let e=0;e<=9;e++){let X=[w-1+d,10-u+e],Y=[u+8-d,19-w-e];let a=paths(...X,...Y),b=paths(...Y,...X);if(a.length&&b.length)pairs.push({u,w,d,e,X,Y,a,b})}
function trans(x,par,g){let q=x.map((v,i)=>v+x[(par?i:1-i)]),out=[];for(let c=0;c<=1;c++){let z=[],cs=[c];for(let i=0;i<2;i++){let s=q[i]+cs[i];z.push(s%10);cs.push(+(s>=10))}if(cs[2]===c)out.push({z,par:par^(+g)})}return out}
function pathsB(x,par,clk){let s=[{x,par}];for(let g of clk){let n=[];for(let a of s)for(let b of trans(a.x,a.par,g))n.push({x:b.z,par:b.par});s=n}return s}
let ok=[],bulk=0;for(let P of pairs)for(let par=0;par<2;par++)for(let A of P.a)for(let B of P.b){let x=[10-P.u,P.w-1],y=x.map(v=>9-v);bulk++;for(let z of pathsB(x,par,A))if(z.x.join()===y.join())for(let f of pathsB(y,z.par,B))if(f.x.join()===x.join())ok.push({...P,A,B,x,par})}
return {pairs,bulk,ok}})();console.log(JSON.stringify(r));
function variablePrefix(){
 let T=new Map();
 function get(a,b){let key=a*19+b;if(T.has(key))return T.get(key);let out=new Set(),seen=new Set();function go(a,b,G){let k=a*19+b+400*G;if(seen.has(k))return;seen.add(k);if(G===1)out.add(a*19+b);for(let h2=0;h2<2;h2++){let h1=+(b+h2>=10),g=+(a+h1>=10);if(G+g>1)continue;let na=g?a%10+1:2*a+h1,nb=(b+ +(a>=10))%10+(g?(a+h1)%10:(b+h2)%10);go(na,nb,G+g)}}go(a,b,0);T.set(key,out);return out}
 let all=[],states=[];for(let a=1;a<=9;a++)for(let b=0;b<=8;b++)states.push([a,b]);
 for(let d=0;d<=9;d++)for(let e=0;e<=9;e++){let E=states.map(([a,b])=>{let out=[],X=[a+d,b+e];for(let i=0;i<states.length;i++){let [A,B]=states[i],u=10-B,Y=[u+8-d,18-a-e],XP=[A+d,B+e];if(get(...X).has(Y[0]*19+Y[1])&&get(...Y).has(XP[0]*19+XP[1]))out.push(i)}return out});
 let live=new Set(states.map((_,i)=>i));while(true){let L=new Set([...live].filter(i=>E[i].some(j=>live.has(j))&&E.some((a,k)=>live.has(k)&&a.includes(i))));if(L.size===live.size)break;live=L}
 if(live.size){let ed=[...live].flatMap(i=>E[i].filter(j=>live.has(j)).map(j=>[states[i].join(''),states[j].join('')]));all.push({d,e,v:live.size,ed})}}
 return all
}
const vv=variablePrefix();console.log(JSON.stringify({variable:vv,nonconstant:vv.filter(z=>z.ed.some(e=>e[0]!==e[1])).length}));
