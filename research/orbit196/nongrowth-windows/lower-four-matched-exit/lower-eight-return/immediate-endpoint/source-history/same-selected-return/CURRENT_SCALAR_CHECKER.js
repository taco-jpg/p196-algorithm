function independentImmediateEndpointCells(){
 const expected=[[7,0,6],[7,1,7],[7,3,9],[7,4,10],[7,5,11],[7,6,12],[8,8,14],[8,9,5],[8,9,6],[8,10,7],[8,12,9],[8,13,10],[8,14,11]];
 const keys=new Set(expected.map(x=>x.join(","))),cells=[],seen=new Set();
 for(let mask=0;mask<128;mask++){
  const [tag,a,b,c,e,beta,gamma]=Array.from({length:7},(_,i)=>(mask>>i)&1);
  const base=7+tag,u=base+10,t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=(r+1)%10+(r+c)%10;
  const B=(q+1)%10+(15+Math.floor((q+e)/10))%10,C=B%10+(B+beta)%10,D=(C+1)%10+(C+gamma)%10;
  const applicable=Math.floor((r+c)/10)===1&&D<=9,key=[base,q,B].join(",");
  const pass=!applicable||(keys.has(key)&&(B!==7||(C===14&&D===9))&&(![9,14].includes(B)||C===9));
  if(applicable)seen.add(key);
  cells.push({mask,bits:{tag,a,b,c,e,beta,gamma},base,u,t,r,q,B,C,D,applicable,pass});
 }
 return{scope:"128 new closed scalar configurations only; necessary conditions, not trajectories or actual196 histories.",cells,total:cells.length,applicable:cells.filter(x=>x.applicable).length,passed:cells.filter(x=>x.pass).length,failures:cells.filter(x=>!x.pass),distinct_endpoint_rows:[...seen].sort(),exact_thirteen:seen.size===13&&[...keys].every(k=>seen.has(k)),old_scalar_cells:0,native:0};
}
