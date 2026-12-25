function pairAdvance(states,out){
 const map=new Map();
 for(const s of states)for(let x=0;x<=18;x++)for(let bn=0;bn<=1;bn++){
  if(s[2]!==Math.floor((x+bn)/10))continue;
  const p=(x+s[1])%10+(s[0]+s[2])%10;
  for(let pn=0;pn<=1;pn++){
   if(s[4]!==Math.floor((p+pn)/10)||(p+s[3])%10+(p+pn)%10!==out)continue;
   const n=[x,Math.floor((x+s[1])/10),bn,Math.floor((p+s[3])/10),pn];
   map.set(n.join(","),n);
  }
 }
 return [...map.values()].sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
}
function inspectPair(start){
 return [[0,1],[1,0],[1,1]].map(([u,t])=>{
  let states=start;const stages=[];
  for(const out of [4,8+9*u,7+9*t,5,9,13]){states=pairAdvance(states,out);stages.push({out,states});}
  const central=states.flatMap(s=>pairAdvance([s],11).filter(n=>n[3]===n[4]).map(n=>({from:s,to:n,bMeeting:n[2]===s[1]&&n[1]===s[2],bEven:n[0]%2===0})));
  return {u,t,stages,central};
 });
}
const start=[[14,1,0,0,0],[14,1,1,0,0],[9,0,1,1,0],[9,1,0,0,1],[4,0,0,1,1],[4,0,1,1,1]];
console.log(JSON.stringify(inspectPair(start),null,2));
