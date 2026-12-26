function advanceOriginal18BoundaryStates(frontier,options={}){
 const maxStates=options.maxStates||200000,maxEdges=options.maxEdges||5000000,out=new Map(),parents=new Map();let edges=0;
 for(const item of frontier){
  const[key,origin]=Array.isArray(item)?item:[item.key,item.origins],low=key&255,high=(key>>>8)&255,prevV=(key>>>16)&31,prevA=(key>>>21)&31;
  const walk=(r,value,lout,hout,values)=>{
   if(value<0||value>18)return;
   const l=(low>>>r)&1,h=(high>>>r)&1;
   for(let bit=0;bit<2;bit++){
    if(Math.floor((value+bit)/10)!==h)continue;
    const nl=Math.floor((value+l)/10),lv=lout|(nl<<r),hv=hout|(bit<<r),v=[...values,value];
    const next=(r===0||r===4)?((value+l)%10)+(((r===0?prevV:prevA)+h)%10):2*value+l+bit-10*(nl+h);
    if(next<0||next>18)continue;
    if(r===7){
     const to=lv|(hv<<8)|(v[0]<<16)|(v[4]<<21);
     out.set(to,(out.get(to)||0)|origin);edges++;
     if(!parents.has(to))parents.set(to,{from:key,values:v,low_out:lv,high_out:hv,x13:next});
     if(out.size>maxStates||edges>maxEdges)throw Error("bounded diagnostic exceeded explicit limit");
    }else walk(r+1,next,lv,hv,v);
   }
  };
  for(let v=0;v<=18;v++)walk(0,v,0,0,[]);
 }
 const states=[...out].sort((a,b)=>a[0]-b[0]),masks={};
 for(const[,m]of states)masks[m]=(masks[m]||0)+1;
 return{schema:"p196-original18-boundary-state-necessary-transition-v1",status:"COMPUTATIONAL_NOT_LEAN",input_states:frontier.length,output_states:states.length,edges,origin_masks:masks,states,parents:[...parents].map(([to,p])=>({to,...p})),limits:{maxStates,maxEdges},global_realizability:false,lean_executed:false};
}
