let mod=x=>(x%10+10)%10,mod9=x=>(x%9+9)%9,st=[],ids=new Map();
for(let r of [1,2])for(let h=1;h<=9;h++)for(let u=0;u<=9;u++){ids.set([r,h,u].join(),st.length);st.push([r,h,u]);}
let ed=st.map(([r,h,u])=>{let q=h+u,out=[];if(q<=9&&h<9){let c=1,ell=mod9(c-3*r),v=mod(u+ell-1),hh=9-h,uu=9-v;for(let z=0;z<=+(q<9);z++)if(hh+uu===2*q+z)out.push([ids.get([3-r,hh,uu].join()),0,c,ell,z]);}
 if(q>=9){for(let c=2;c<=10;c++){let ell=mod9(c-3*r),v=mod(u+ell-1),hh=c-1,uu=9-v;if(hh+uu===1+q%10)out.push([ids.get([3-r,hh,uu].join()),1,c,ell,null]);}}return out;});
let live=st.map(()=>true);for(;;){let v=live.map((x,i)=>x&&ed[i].some(([j])=>live[j]));if(v.every((x,i)=>x===live[i]))break;live=v;}let receipt={nodes:st.length,arcs:ed.reduce((a,b)=>a+b.length,0),live:live.reduce((a,b)=>a+ +b,0)};console.log(JSON.stringify(receipt));if(receipt.live)throw Error('cycle');
