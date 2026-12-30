function checkClosedInverseTables(){
function noOverflow(p,x,y){
 if(!p.length)return[[]];
 const out=[];
 for(let a=0;a<19;a++)for(let z=0;z<2;z++)
  if(Math.floor((a+z)/10)===y&&p[0]===(a+x)%10+(a+z)%10)
   for(const rest of noOverflow(p.slice(1),Math.floor((a+x)/10),z))out.push([a,...rest]);
 return out;
}
function tail(p,previous,x,y){
 if(!p.length)return[0,1].some(z=>Math.floor((previous+z)/10)===y)?[[]]:[];
 const out=[];
 for(let a=0;a<19;a++)for(let z=0;z<2;z++)
  if(Math.floor((previous+z)/10)===y&&p[0]===(a+x)%10+(previous+z)%10)
   for(const rest of tail(p.slice(1),a,Math.floor((a+x)/10),z))out.push([a,...rest]);
 return out;
}
function predecessors(p){
 const flat=noOverflow(p,0,0).filter(s=>0<(s[0]||0));
 if(!p.length||p[0]===0||p[0]>10)return flat;
 const a=p[0]<=9?p[0]+9:9;
 return flat.concat(tail(p.slice(1),a,Math.floor(a/10),1).map(s=>[a,...s]));
}
const cases=[
["flat",[5,9,8,9,14,0],[[2,9,14,4,7,0],[2,9,14,9,6,10],[2,14,13,14,6,10]]],
["flat",[5,9,8,9,14,5],[[2,9,14,4,7,2],[2,9,14,9,6,12],[2,14,13,14,6,12]]],
["flat",[5,9,8,14,13,10],[[2,9,14,6,16,14],[2,14,13,16,16,4]]],
["flat",[5,9,8,14,13,15],[[2,9,14,6,16,17],[2,14,13,16,16,7]]],
["both",[2,9,14,4],[[1,4,17,1]]],
["both",[2,14,13,14],[[1,7,6,17]]],
["both",[2,14,13,16],[[1,7,6,18]]],
["both",[2,9,14,6,16,17],[[1,4,17,2,18,8]]],
["flat",[2,9,14],[[1,4,17]]],
["both",[1,4,17],[]],
["both",[1,7,6,17],[]],
["both",[1,7,6,18],[]]
];
return cases.map(([mode,target,expected])=>{const actual=mode==="flat"?noOverflow(target,0,0):predecessors(target);return{mode,target,expected,actual,pass:JSON.stringify(expected)===JSON.stringify(actual)};});
}