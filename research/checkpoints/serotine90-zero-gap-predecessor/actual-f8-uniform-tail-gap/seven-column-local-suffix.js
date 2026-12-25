export function sevenColumnLocalCalculation() {
function ngCell(l,h,x,z){
 const u=Math.floor((x+l)/10),back=Math.floor((x+z)/10);
 if(back!==h)return null;
 return {output:(x+l)%10+(x+z)%10,next:[u,z]};
}
function suffixPaths(outputs,start){
 let rows=[{state:start,coefficients:[],cuts:[start]}];
 for(const output of outputs){
  const next=[];
  for(const row of rows)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
   const c=ngCell(row.state[0],row.state[1],x,z);
   if(c&&c.output===output)next.push({state:c.next,coefficients:row.coefficients.concat(x),cuts:row.cuts.concat([c.next])});
  }
  rows=next;
 }
 return rows.filter(r=>r.state[0]===r.state[1]);
}
const rows=[];
for(let u=0;u<=1;u++)for(let t=0;t<=1;t++)for(let c=0;c<=1;c++){
 const outputs=[4,8+9*u,7+9*t,5,9,13,2+9*c],inlets=[];
 for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){
  const paths=suffixPaths(outputs,[l,h]);
  inlets.push({start:[l,h],count:paths.length,paths});
 }
 rows.push({bits:[u,t,c],outputs,inlets});
}
return rows;
}
