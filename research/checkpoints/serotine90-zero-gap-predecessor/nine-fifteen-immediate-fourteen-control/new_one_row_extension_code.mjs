function advanceIncomingGrowth(states,out,index,last,allowed){
 const found=new Map(),clocks=[1,0,1,0,0,0];
 for(const e of states){
  const st=e.state,old=st.slice(4),cols=[],ports=[];
  function layer(k,x){
   if(x<0||x>18)return;
   if(index===0&&x!==[14,5,10,1,2,4][k])return;
   if(index===1&&k===5&&x!==9)return;
   const lo=k===0?st[2]:old[4+2*(k-1)],hi=k===0?st[3]:old[5+2*(k-1)];
   for(let nh=0;nh<=1;nh++){
    if(hi!==Math.floor((x+nh)/10))continue;
    const nl=Math.floor((x+lo)/10),prev=k===0?st[0]:old[1];
    const y=clocks[k]?(x+lo)%10+(index===0?1:(prev+hi)%10):(x+lo)%10+(x+nh)%10;
    ports[2*k]=nl;ports[2*k+1]=nh;cols[k]=x;
    if(k<5){layer(k+1,y);continue;}if(y!==out)continue;
    if(last){
     if(cols[0]!==st[0]||st[2]!==st[3]||ports[1]!==st[1])continue;
     if(cols[1]%2!==0||ports[2]!==old[5]||ports[3]!==old[4])continue;
     if(cols[2]%2!==0||ports[4]!==old[7]||ports[5]!==old[6])continue;
     let ok=true;for(let z=3;z<6;z++)if(ports[2*z]!==ports[2*z+1])ok=false;
     if(!ok)continue;
    }
    const no=[cols[1],cols[2],old[4],old[6],...ports.slice(2)];
    if(allowed&&!allowed.has(no.join(",")))throw Error("Old saved projection mismatch");
    const n=[cols[0],st[2],ports[0],ports[1],...no],key=n.join(",");
    if(!found.has(key))found.set(key,{state:n,path:[...e.path,cols[0]],rpath:[...e.rpath,cols[1]]});
   }
  }
  for(let x=index===0?14:0;x<=18;x++)layer(0,x);
 }
 return [...found.values()];
}
function testIncomingGrowthAt17(saved){
 const j=17,old=saved.outputs.find(x=>x.rg===0);
 let states=[{state:[0,0,0,1,0,0,0,0,...[0,1,0,0,0].flatMap(x=>[0,x])],path:[],rpath:[]}],counts=[];
 for(let i=0;i<=j+6;i++){
  const output=i<j?(i===2?10:9):[4,17,16,5,9,13,2][i-j];
  const prior=i<j?(i+1<=14?old.prefix[i].states:old.invariant):old.suffix[i-j].states;
  states=advanceIncomingGrowth(states,output,i,i===j+6,new Set(prior.map(x=>x.join(","))));
  counts.push({cut:i+1,output,count:states.length});
  if(states.length>50000)throw Error("Explicit new-join state cap reached");
  if(states.length===0)break;
 }
 return {scope:"NEW immediate growing s-to-r join over saved rNG branch; fixed j17 only. Old five-row census is not rerun.",j,clocks:[1,0,1,0,0,0],widths:[46,47,47,48,48,48],counts,states,old_projection_data:"191435832f2e77d6b0ffac82c3b731198a26042e"};
}
