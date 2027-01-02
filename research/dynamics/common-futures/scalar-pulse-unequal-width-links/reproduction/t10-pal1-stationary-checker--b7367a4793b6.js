
const G=[0,0,0,1,1,0,0,0,1,1],gidx=[-1,-1,-1,0,1,-1,-1,-1,2,3],headQ=[1,2,4,9,10,1,2,4,9,10],pow4=4**10,pow12=12**4;
const pack=(cuts,d,p,m)=>cuts.reduce((a,x,i)=>a+x*4**i,0)+pow4*(d.reduce((a,x,i)=>a+(x+1)*12**i,0)+pow12*(p[0]+10*p[1]+100*m));
function unpack(k){let c=k%pow4;k=Math.floor(k/pow4);let d=k%pow12;k=Math.floor(k/pow12);return {cuts:Array.from({length:10},(_,i)=>(c>>(2*i))&3),d:Array.from({length:4},(_,i)=>Math.floor(d/12**i)%12-1),p:[k%10,Math.floor(k/10)%10],m:Math.floor(k/100)}}
const start=pack(G,[0,0,0,0],[0,0],0),cap=150000;
function trans(key,first){
 const {cuts,d,p,m}=unpack(key),nc=[],nd=[],np=[],qs=[],out=[];
 for(let q0=first?1:0;q0<=(first?1:18);q0++){
  function walk(t,q,mask){
   if(q<0||q>18||first&&t<10&&q!==headQ[t])return;
   if(t===10){if(q===q0)out.push({key:pack(nc,nd,np,mask),qs:qs.slice()});return}
   qs[t]=q;
   if(t===0||t===5){let j=t/5,x=q-p[j];if(x<0||x>9)return;np[j]=x;}
   let l=cuts[t]>>1,h=cuts[t]&1,ll=Math.floor((q+l)/10);
   for(let hh=0;hh<2;hh++){
    if(Math.floor((q+hh)/10)!==h)continue;
    nc[t]=2*ll+hh;
    if(G[t]){let j=gidx[t];nd[j]=q+ll-10*h;walk(t+1,q-10*ll+h+(first?0:d[j]),mask)}
    else walk(t+1,2*q+l+hh-10*(ll+h),mask|(q>=10?1<<t:0))
   }
  }
  walk(0,q0,m)
 }
 return out;
}
function goal(key,b){
 const {cuts,d,p,m}=unpack(key);let need=0;
 for(let t=0;t<10;t++){let q=t%2?18-b:b,bit=+(q>=10);if(cuts[t]!==3*bit)return false;if(G[t]){if(d[gidx[t]]!==q-9*bit)return false}else if(q===6)need|=1<<t;}
 return p[0]===b/2&&p[1]===(18-b)/2&&(m&need)===need
}
function solve(){
 const Q=[],seen=new Map(),depth={},goals=[];let edges=0;
 function add(v,u,dep){edges++;if(!seen.has(v.key)){seen.set(v.key,{prev:u,qs:v.qs,dep});Q.push(v.key);depth[dep]=(depth[dep]||0)+1}}
 for(let v of trans(start,true))add(v,null,1);
 const starts=Q.length;
 for(let i=0;i<Q.length;i++){
  const u=Q[i];
  for(let b of [6,12])if(goal(u,b)){let path=[],k=u;while(k!==null){let r=seen.get(k);path.push(r.qs);k=r.prev}path.reverse();return{status:'WITNESS',starts,states:Q.length,edges,depth,b,path}}
  for(let v of trans(u,false))add(v,u,seen.get(u).dep+1);
  if(Q.length>cap)return{status:'UNKNOWN',starts,states:Q.length,edges,depth}
 }
 return{status:'EMPTY',starts,states:Q.length,edges,depth}
}

console.log(JSON.stringify(solve()));
