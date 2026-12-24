function predecessors(target) {
 const result=[];
 for(const g of [0,1]){
  function rec(i,a,u,v,delay,states){
   if(i===target.length){result.push({growth:g,source:a,inner:{low:u,high:v,delay},states});return;}
   for(let x=i===0?1:0;x<=18;x++)for(let w=0;w<=1;w++){
    if(Math.floor((x+w)/10)!==v)continue;
    const low=(x+u)%10, high=(x+w)%10;
    const emitted=low+(g?delay:high);
    if(emitted!==target[i])continue;
    rec(i+1,a.concat(x),Math.floor((x+u)/10),w,high,states.concat({x,lowIn:u,highOut:v,highIn:w,emitted}));
   }
  }
  rec(0,[],0,g,g,[]);
 }
 return result;
}
const targets = [[9,9,0],[9,9,5]];
console.log(JSON.stringify(targets.map(target=>({target,localPredecessors:predecessors(target)})),null,2));
