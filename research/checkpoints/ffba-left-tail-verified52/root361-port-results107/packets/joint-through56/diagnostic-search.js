function runJointC14H56Depth(limit,depthLimit){
const N=40, trans=Array.from({length:N},()=>Array.from({length:19},()=>0n)),edges=Array.from({length:N},()=>Array.from({length:19},()=>[]));
for(let i=0;i<2;i++)for(let p=0;p<10;p++)for(let q=0;q<2;q++){let s=20*i+2*p+q;for(let g=0;g<=18;g++)for(let r=0;r<2;r++){if(Math.floor((g+r)/10)!==q)continue;let y=(g+i)%10+p;if(y>18)continue;let z=20*Math.floor((g+i)/10)+2*((g+r)%10)+r;trans[s][y]|=1n<<BigInt(z);edges[s][y].push({next:z,g});}}
const masks=[0n],byMask=new Map([["0",0]]),cache=[];function intern(m){let k=m.toString();if(byMask.has(k))return byMask.get(k);let n=masks.length;masks.push(m);byMask.set(k,n);return n;}
function initial(b){let m=0n;for(let i=0;i<2;i++)for(let q=0;q<2;q++){let p=b+q-i;if(p>=0&&p<10)m|=1n<<BigInt(20*i+2*p+q);}return intern(m);}
function step(k,y){if(y<0||y>18)return 0;let ck=19*k+y;if(cache[ck]!==undefined)return cache[ck];let m=masks[k],out=0n;for(let s=0;s<N;s++)if(m&(1n<<BigInt(s)))out|=trans[s][y];return cache[ck]=intern(out);}
let finalMask=0n;for(let i=0;i<2;i++)for(let p=0;p<10;p++)if(i+p===8)finalMask|=1n<<BigInt(20*i+2*p);
const finish=(k,suffix)=>{for(const a of suffix)k=step(k,a);return (masks[k]&finalMask)!==0n;};
const v0=initial(3),w0=initial(1),c0=initial(0),d0=initial(7),nodes=[],seen=new Map();let inspected=0,generated=0;
function key(s,v,w,c,d){return s.join(",")+"|"+v+","+w+","+c+","+d;}
for(let q=0;q<2;q++)for(let z=0;z<2;z++)for(let r54=0;r54<2;r54++){if(z===0&&r54!==1)continue;const s=[0,0,1,q,q,1,0,0,z,(9+z)%10,1-z,z,r54,1-z,z?r54:0,0,0],c=step(c0,9+z),d=step(d0,7),k=key(s,v0,w0,c,d);seen.set(k,nodes.length);nodes.push({s,v:v0,w:w0,c,d,prev:-1,depth:0,Chead:9+z});}
let found=-1,cap=false;
const work=nodes.map((_,i)=>i);outer:while(work.length){const ni=work.pop(),node=nodes[ni],s=node.s,[l,r,i,q,p,m,n,u,z,p2,cr,cl,r54,i54,p54,df,dr]=s;inspected++;const dlast=2+i54+p54;
if(node.depth>0&&l===0&&r===0&&q===0&&m===1&&n===1&&z===1&&cr===1&&r54===0&&i+p===8&&u+p2===6&&finish(node.v,[4,10])&&finish(node.w,[16,16])&&finish(node.c,[10,13])&&((dlast===4&&df===0)||(dlast===8&&df===1))&&dr===0&&finish(step(node.d,dlast),[10])){found=ni;break;}
if(node.depth>=depthLimit)continue;
for(let a=0;a<=18;a++){const av=step(node.v,a);if(!av)continue;for(let rr=0;rr<2;rr++){if(Math.floor((a+rr)/10)!==r)continue;const b=(a+l)%10+(a+rr)%10,lp=Math.floor((a+l)/10);
for(let qq=0;qq<2;qq++){if(Math.floor((b+qq)/10)!==q)continue;const w=(b+i)%10+p,aw=step(node.w,w);if(!aw)continue;
for(let nn=0;nn<2;nn++){if(Math.floor((w+nn)/10)!==n)continue;const t=(w+m)%10+(w+nn)%10;
for(let zz=0;zz<2;zz++){if(Math.floor((t+zz)/10)!==z)continue;const c=(t+u)%10+p2,ac=step(node.c,c);if(!ac)continue;
for(let cc=0;cc<2;cc++){if(Math.floor((c+cc)/10)!==cr)continue;const g54=(c+cl)%10+(c+cc)%10;for(let s54=0;s54<2;s54++){if(Math.floor((g54+s54)/10)!==r54)continue;const dout=(g54+i54)%10+p54,ad=step(node.d,dout);if(!ad)continue;for(let dd=0;dd<2;dd++){if(Math.floor((dout+dd)/10)!==dr)continue;const ns=[lp,rr,Math.floor((b+i)/10),qq,(b+qq)%10,Math.floor((w+m)/10),nn,Math.floor((t+u)/10),zz,(t+zz)%10,cc,Math.floor((c+cl)/10),s54,Math.floor((g54+i54)/10),(g54+s54)%10,Math.floor((dout+df)/10),dd];generated++;const k=key(ns,av,aw,ac,ad)+"|depth="+(node.depth+1);if(seen.has(k))continue;seen.set(k,nodes.length);work.push(nodes.length);nodes.push({s:ns,v:av,w:aw,c:ac,d:ad,prev:ni,a,wout:w,cout:c,dout,depth:node.depth+1,Chead:node.Chead});if(nodes.length>=limit){cap=true;break outer;}
}}}}}}}}
}
function witness(U,b){let curr=new Map();for(let i=0;i<2;i++)for(let q=0;q<2;q++){let p=b+q-i;if(p>=0&&p<10)curr.set(20*i+2*p+q,{F:[],i,p});}for(const y of U){let next=new Map();for(const [s,v]of curr)for(const e of edges[s][y]??[])if(!next.has(e.next))next.set(e.next,{...v,F:[...v.F,e.g]});curr=next;}for(const [s,v]of curr)if((1n<<BigInt(s))&finalMask)return v;return null;}
let result=null;if(found>=0){let V=[],W=[],C=[],D=[];for(let k=found;nodes[k].prev>=0;k=nodes[k].prev){V.push(nodes[k].a);W.push(nodes[k].wout);C.push(nodes[k].cout);D.push(nodes[k].dout);}V.reverse();W.reverse();C.reverse();D.reverse();D.unshift(7);D.push(2+nodes[found].s[13]+nodes[found].s[14]);C.unshift(nodes[found].Chead);result={V,W,C2:C,D2:D,Dstate:witness([...D,10],7),Vstate:witness([...V,4,10],3),Wstate:witness([...W,16,16],1),Cstate:witness([...C,10,13],0)};}
return{search_method:"DEPTH_FIRST_FINITE_PRODUCT_WITH_DEPTH_KEY",depthLimit,status:found>=0?"DIAGNOSTIC_WITNESS":cap?"DIAGNOSTIC_STATE_CAP":"DIAGNOSTIC_EXHAUSTED",nodes:nodes.length,inspected,generated,terminalDFAStates:masks.length,maxDepth:nodes.reduce((a,n)=>Math.max(a,n.depth),0),result,definition_scope:"Exact full50/full52/full54 maps, four terminal states, original54 head7 and reverse-tail port, and original56 terminal16. Full56 target state and full58 not imposed; no fullD504/actual196 occurrence claim."};
}
