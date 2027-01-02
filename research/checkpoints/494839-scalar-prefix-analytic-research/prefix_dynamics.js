function scalarPrefixStep(A,q,g){
 const l=q===6?0:1,lo=[0];for(const a of A)lo.push(Math.floor((a+lo[lo.length-1])/10));
 const hi=Array(A.length+1);hi[A.length]=l;for(let i=A.length-1;i>=0;i--)hi[i]=Math.floor((A[i]+hi[i+1])/10);
 if(hi[0]!==g||lo[A.length]!==l||A.length===0||A[0]===0)return null;
 let delay=g?1:-1;const states=[],out=[];
 for(let i=0;i<A.length;i++){states.push([g,lo[i],hi[i],delay,i>0]);out.push(g?(A[i]+lo[i])%10+delay:(A[i]+lo[i])%10+(A[i]+hi[i+1])%10);delay=g?(A[i]+hi[i+1])%10:-1;}
 states.push([g,l,l,delay,true]);if(g&&delay!==(q+l)%10)return null;
 return{out,states};
}

function scalarPrefixSuccessor(A,q){
 const hi=Array(A.length+1);hi[A.length]=q===6?0:1;
 for(let i=A.length-1;i>=0;i--)hi[i]=Math.floor((A[i]+hi[i+1])/10);
 const s=scalarPrefixStep(A,q,hi[0]);return s?{q:18-q,A:s.out,g:hi[0],states:s.states}:null;
}
function scalarPrefixEnumerate(maxLength){
 const trials=[],hits=[];
 for(let L=1;L<=maxLength;L++){
  const N=19**L,done=new Uint8Array(2*N);let roots=0,visited=0,edges=0,maximumPath=0;
  const encode=(A,q)=>A.reduce((v,a)=>v*19+a,0)+(q===12?N:0);
  for(let id=0;id<2*N;id++){
   if(done[id])continue;let code=id%N;const A=Array(L);for(let i=L-1;i>=0;i--){A[i]=code%19;code=Math.floor(code/19)}
   if(A[0]===0){done[id]=1;continue;}roots++;
   let node={A,q:id<N?6:12},trail=[],local=new Map();
   while(node){
    const k=encode(node.A,node.q);if(done[k])break;
    if(local.has(k)){const cyc=trail.slice(local.get(k));hits.push({L,cycle:cyc});return{trials:[...trials,{L,roots,visited,edges,maximumPath,stoppedOnHit:true}],hits};}
    local.set(k,trail.length);const next=scalarPrefixSuccessor(node.A,node.q);
    trail.push({...node,g:next?.g??null,states:next?.states??null});visited++;
    if(next)edges++;node=next;
   }
   maximumPath=Math.max(maximumPath,trail.length);for(const n of trail)done[encode(n.A,n.q)]=1;
  }
  trials.push({L,roots,visited,edges,maximumPath,stoppedOnHit:false});
 }
 return{trials,hits};
}