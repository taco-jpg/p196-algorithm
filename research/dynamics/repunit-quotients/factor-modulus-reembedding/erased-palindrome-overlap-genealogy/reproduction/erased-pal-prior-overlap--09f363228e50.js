'use strict';const A=(x,m)=>{if(!x)throw Error(m)};
const pow=n=>10n**BigInt(n),R=(x,w=null)=>BigInt(String(x).padStart(w||String(x).length,"0").split("").reverse().join(""));
const F=x=>x+R(x),phi=x=>x+pow(String(x).length)-R(x);
let tests=0,steps=0,ancestry=0;
for(let k=0;k<=40;k++)for(let mode of [5,9]){
 let r=(mode===5?5:7)+4*k,Q=pow(r),B=pow(r-1),H=pow(r-2);
 let D=BigInt(mode===5?"39"+"09".repeat(2*k)+"00":"522"+"02".repeat(2*k)+"000");
 let E=D-R(D),expect=BigInt(mode===5?"38"+"18".repeat(2*k)+"07":"521"+"81".repeat(2*k)+"775");
 A(E===expect,"old skew");
 let X=E/10n,n=(Q-1n)*(D+1n),start=n,prior=mode===5?3:2;
 let x=D;
 for(let j=0;j<prior;j++){A(x<Q&&n===(Q-1n)*(x+1n)&&n!==R(n),"disjoint source");x=phi(x);n=F(n);A(n===(Q-1n)*(x+1n),"disjoint actual Phi");ancestry++;steps++}
 let P=BigInt("5"+"0".repeat(mode===5?r-4:r-6)+"5");
 let want=BigInt(mode===5?"7"+String(P)+"2":"57"+String(P)+"24");
 A(x===want,"lifted cap");
 if(mode===5){let Y=X-R(X,r-2);A(Y===BigInt("2"+"9".repeat(r-4)+"7"),"positive RS");A(H+Y-R(Y,r-2)===P,"negative RS")}
 else{A(H+X-R(X,r-2)===BigInt("7"+String(P)+"2"),"nested negative RS")}
 let skew=x-R(x),expected=mode===5?5n*(B-1n):15n*pow(r-2)-51n;
 A(skew===expected,"target skew");
 let target=(10n*Q-1n)*(Q-1n)/9n;
 let times=mode===5?3:5;
 for(let j=0;j<times;j++){A(n!==R(n),"contact safe");n=F(n);steps++}
 A(n===F(target)&&n!==R(n)&&target!==R(target),"true rank gain common next");
 // Coefficient family has exact rank one larger in literal target, not a recursive return.
 A(target%(10n*Q-1n)===0n,"rank+1");
 tests++;
 if(k===0)console.log("base",mode,"r",r,"source",String(start),"target",String(target),"common",String(n));
}
console.log("PASS",tests,"independent rank cases",steps,"actual safe steps",ancestry,"actual disjoint predecessor steps");

function inverse(signs,d0,near=false){
 const mod=x=>((x%10)+10)%10;
 const sub=(lo,hi,L,H)=>{
  let delta=lo-hi,raw=delta-L,l=Number(raw<0),u=mod(raw),out=[];
  for(let s=0;s<2;s++){let v=-delta-s;if(Number(v<0)!==H)continue;out.push([l,s,u,mod(v)])}return out};
 const Eedges=(L,H)=>{let out=[];for(let delta=-9;delta<=9;delta++)for(let z of sub(delta,0,L,H))out.push({delta,L:z[0],H:z[1],u:z[2],v:z[3]});return out};
 function xstep(P,lo,hi){let states=[{P:[],lo,hi,cols:[]}];for(let j=0;j<signs.length;j++){let ns=[];for(let st of states)for(let z of sub(st.lo,st.hi,P[2*j],P[2*j+1]))ns.push({P:[...st.P,z[0],z[1]],lo:z[2],hi:z[3],cols:[...st.cols,[st.lo,st.hi,z[2],z[3]]]});states=ns}return states}
 // state [EL,EH,previousEhigh, ...X ports, seen first T pair]
 let initX=signs.flatMap(h=>[0,h]),V=new Map(),Q=[],parents=new Map(),entries=[];
 const key=s=>s.join(",");
 for(let e of Eedges(0,0))if(e.u===d0&&e.delta<0){let s=[e.L,e.H,e.v,...initX,0],k=key(s);if(!V.has(k)){V.set(k,s);Q.push(k);parents.set(k,null);entries.push([k,e.delta,e.u,e.v])}}
 let E=[],terminal=[];
 function xterm(P,center){let D=center,arr=[];for(let j=0;j<signs.length;j++){let l=P[2*j],h=P[2*j+1];if(l!==h)return null;D=l?9:0;arr.push(D)}return arr}
 for(let k of Q){let s=V.get(k),EL=s[0],EH=s[1],prev=s[2],P=s.slice(3,-1),started=s.at(-1);
 // E even -> X odd center. E terminal carry equality; X center input prev.
 if(EL===EH&&started){let z=xterm(P,prev);if(z)terminal.push({k,type:"Eeven",Tcenter:z.at(-1)})}
 // E odd -> X even: E center subtraction delta=0, outgoing borrow equal incoming.
 if(EL===EH){let eC=EL?9:0;for(let z of xstep(P,eC,prev))if(z.P.every((v,i)=>i%2===0?v===z.P[i+1]:true)&& (started?z.lo===z.hi:near?z.lo===2&&z.hi===7:z.lo===z.hi&&z.lo>0))terminal.push({k,type:"Eodd",eC,cols:z.cols})}
 for(let e of Eedges(EL,EH))for(let z of xstep(P,e.u,prev)){
  if(started?z.lo!==z.hi:near?z.lo!==2||z.hi!==7:z.lo!==z.hi||z.lo===0)continue;let t=[e.L,e.H,e.v,...z.P,1],v=key(t);E.push({k,v,e,z});if(!V.has(v)){V.set(v,t);Q.push(v);parents.set(v,E.at(-1))}
 }
 }
 let live=new Set(terminal.map(x=>x.k)),change=true;while(change){change=false;for(let e of E)if(live.has(e.v)&&!live.has(e.k)){live.add(e.k);change=true}}
 let tm=terminal[0],path=[];if(tm){let k=tm.k;while(parents.get(k)){let e=parents.get(k);path.push(e);k=e.k}path.reverse();path.unshift(entries.find(x=>x[0]===k))}
 return{signs,d0,states:V.size,arcs:E.length,terminals:terminal.length,types:[...new Set(terminal.map(x=>x.type))],live:live.size,roots:entries.filter(x=>live.has(x[0])).length,example:tm?{tm,path}:null,data:{V:[...V.entries()],E,terminal,entries}}
}
for(let [signs,d,near,V,E,T,S] of [
[[1],5,false,8,9,7,5],[[0,1],8,false,2,0,0,0],[[1,0,1],9,false,132,236,30,59],
[[1],3,false,2,0,0,0],[[0,1],7,false,66,142,8,47],[[0,0,1],9,false,2,0,0,0],
[[1],5,true,26,68,8,26],[[0,1],8,true,2,0,0,0],[[1,0,1],9,true,7,5,0,0]
]){let z=inverse(signs,d,near);A(z.states===V&&z.arcs===E&&z.terminals===T&&z.live===S,"inverse graph counts "+[signs,d,near]);console.log("inverse",signs.join(""),d,near?"near":"pal",V,E,T,S);}
