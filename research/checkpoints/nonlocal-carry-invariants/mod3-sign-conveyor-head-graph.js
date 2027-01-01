const mod=x=>(x%3+3)%3;
let st=[],ids=new Map();for(let q=1;q<=18;q++)for(let a=0;a<3;a++)for(let S=1;S<3;S++){let t=mod(q+a);ids.set([q,a,S].join(),st.length);st.push([q,a,S,t]);}
let ed=st.map(([q,a,S,t])=>{let out=[];if(q<10)for(let e of [1,-1])if(mod((e+1)*t-a)===0)for(let h=0;h<=+(q<9);h++){let qp=2*q+h,b=mod(e*t),Sp=mod(e*S);if(qp<=18)out.push([ids.get([qp,b,Sp].join()),0,e,b]);}
if(q>=9){let e=t===1?1:t===2?-1:0;if(e){let b=mod(a+(q>9?1:0)-t),qp=1+q%10,Sp=mod(e*S+b);if(Sp&&mod(qp+b)===1)out.push([ids.get([qp,b,Sp].join()),1,e,b]);}}return out;});
let reach=st.map((_,i)=>{let seen=new Set(),q=ed[i].map(x=>x[0]);for(let j=0;j<q.length;j++){let u=q[j];if(seen.has(u))continue;seen.add(u);q.push(...ed[u].map(x=>x[0]));}return seen;});
let scc=[],used=new Set();for(let i=0;i<st.length;i++)if(reach[i].has(i)&&!used.has(i)){let block=st.map((_,j)=>j).filter(j=>reach[i].has(j)&&reach[j].has(i));block.forEach(j=>used.add(j));scc.push(block.map(j=>[st[j],ed[j].filter(([k])=>block.includes(k)).map(([k,...rest])=>[st[k],rest])]));}
const receipt={nodes:st.length,arcs:ed.reduce((a,b)=>a+b.length,0),scc};
if(typeof module!=='undefined')console.log(JSON.stringify(receipt));