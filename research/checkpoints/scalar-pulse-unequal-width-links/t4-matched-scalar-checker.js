
const assert=(x,m)=>{if(!x)throw Error(m)};
const L=x=>x>>1,H=x=>x&1;
const pack=(cuts,p,mask)=>cuts.reduce((a,c,i)=>a+(c<<(2*i)),0)+256*(p+1)+3072*mask;
const unpack=x=>({cuts:Array.from({length:4},(_,i)=>(x>>(2*i))&3),p:Math.floor(x/256)%12-1,mask:Math.floor(x/3072)});
const head=pack([1,0,0,0],0,0);
function transitions(key,first){
 let {cuts,p,mask}=unpack(key),nc=[0,0,0,0],qs=[],o=[];
 for(let q0=first?1:0;q0<=18;q0++){
  function walk(t,q,delta,mm){
   if(q<0||q>18||(first&&q===0))return;
   if(t===4){
    if(q!==q0)return;
    o.push({key:pack(nc,delta,mm),qs:qs.slice()});return;
   }
   let c=cuts[t],l=L(c),h=H(c),ll=Math.floor((q+l)/10);
   qs[t]=q;
   for(let hh=0;hh<2;hh++){
    if(Math.floor((q+hh)/10)!==h)continue;
    nc[t]=2*ll+hh;
    let out;
    if(t===0){let s=q-10*ll+h;out=s+(first?0:p);walk(t+1,out,q+ll-10*h,mm);}
    else{out=2*q+l+hh-10*(ll+h);walk(t+1,out,delta,mm|((q>=10)?1<<(t-1):0));}
   }
  }
  walk(0,q0,0,mask);
 }
 return o;
}
function goal(key,b){
 let {cuts,p,mask}=unpack(key),need=0;
 for(let t=0;t<4;t++){let q=t%2?18-b:b,bit=+(q>=10);if(cuts[t]!==3*bit)return false;if(t>0&&q===6)need|=1<<(t-1);}
 return p===b-9*(b>=10)&&(mask&need)===need;
}
function solve(){
 let Q=[],seen=new Map(),edgeCount=0,phaseCuts=[0,0],goals=[];
 for(let x of transitions(head,true)){edgeCount++;if(!seen.has(x.key)){seen.set(x.key,{prev:null,qs:x.qs});Q.push(x.key)}}
 let first=Q.length;
 for(let i=0;i<Q.length;i++){
  let u=Q[i];
  for(let b of [6,12])if(goal(u,b)){let path=[],k=u;for(;;){let r=seen.get(k);path.push(r.qs);if(r.prev===null)break;k=r.prev;}path.reverse();goals.push({b,path,key:u});}
  for(let v of transitions(u,false)){edgeCount++;if(!seen.has(v.key)){seen.set(v.key,{prev:u,qs:v.qs});Q.push(v.key)}}
 }
 return{starts:first,states:Q.length,edgeCount,goals,projected:new Set(Q.map(x=>x%3072)).size};
}

function audit(){
 let Q=[],S=new Set(),ed=[];for(let x of transitions(head,true)){if(!S.has(x.key)){S.add(x.key);Q.push(x.key)}ed.push([head,x.key]);}let starts=Q.length;
 for(let i=0;i<Q.length;i++)for(let x of transitions(Q[i],false)){ed.push([Q[i],x.key]);if(!S.has(x.key)){S.add(x.key);Q.push(x.key)}}
 let I=new Map(Q.map(x=>[x,0]));for(let[u,v]of ed)if(u!==head)I.set(v,I.get(v)+1);
 let order=Q.filter(x=>I.get(x)===0),len=new Map(Q.map(x=>[x,1]));for(let i=0;i<order.length;i++)for(let[u,v]of ed)if(u===order[i]){len.set(v,Math.max(len.get(v),len.get(u)+1));I.set(v,I.get(v)-1);if(I.get(v)===0)order.push(v)}
 let targets=[6,12].map(b=>{let key=pack([0,1,2,3].map(t=>3*+((t%2?18-b:b)>=10)),b-9*(b>=10),0);return{b,key,reachable:Q.some(x=>x%3072===key)}});
 return{starts,reachable:Q.length,edges:ed.length,removed:order.length,maxColumns:Math.max(...len.values()),targets};
}
let r=audit();assert(r.starts===2&&r.reachable===29&&r.edges===29&&r.removed===29&&r.maxColumns===5&&!r.targets.some(t=>t.reachable),'exact result');
console.log(JSON.stringify({result:'PASS',...r}));
