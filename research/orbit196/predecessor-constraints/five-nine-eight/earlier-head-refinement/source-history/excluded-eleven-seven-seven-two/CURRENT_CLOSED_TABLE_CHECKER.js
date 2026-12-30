function checkCurrentEarlierHeadTables(){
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
 {mode:"flat",target:[11,7,7,2],expected:[[5,13,13,0]]},
 {mode:"both",target:[5,13,13,0],expected:[]},
 {mode:"tail",target:[9,14,9],args:[11,1,1],expected:[[7,7,2],[7,7,11],[7,16,2],[7,16,11],[16,7,2],[16,7,11],[16,16,2],[16,16,11]]},
 {mode:"tail",target:[9,14,6],args:[11,1,1],expected:[[7,16,9],[16,16,9]]}
];
return cases.map(c=>{const actual=c.mode==="flat"?noOverflow(c.target,0,0):c.mode==="both"?predecessors(c.target):tail(c.target,...c.args);return{...c,actual,pass:JSON.stringify(c.expected)===JSON.stringify(actual)};});
}