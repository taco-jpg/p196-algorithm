const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
const cells=(lo,hi,y)=>{const out=[];for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,lo,hi,y,a,b))out.push({x,a,b});return out;};
const rows=[];
for(let u=0;u<2;u++)for(let f=0;f<2;f++)for(let r=0;r<2;r++){
 const paths=[];
 for(const e of cells(1,1,2+u+9*f))for(let z=0;z<=18;z++)for(let k=0;k<2;k++)
 if(e.x===z%10+(8+r)%10&&r===Math.floor((z+k)/10))
 for(const x of cells(1,0,z))for(const y of cells(0,0,x.x))for(const v of cells(0,0,y.x))
 paths.push({e,z,z_terminal:k,x,y,v});
 rows.push({u,f,r,current_fifth:2+u+9*f,paths});
}
const failed=rows.flatMap(row=>row.paths.filter(p=>p.v.x!==row.r).map(p=>({row,p})));
const fixed=[{row:"e",prefix:[7,10,2,18],next_fourth:17,low4:1,far4:1},
{row:"z",prefix:[16,12,9,8],next_fourth:18,low4:0,far4:null},
{row:"x",prefix:[8,6,4,14],next_fourth:8,low4:1,far4:0},
{row:"y",prefix:[4,3,2,7],next_fourth:14,low4:0,far4:0},
{row:"v",prefix:[2,1,11,3],next_fourth:7,low4:0,far4:0}];
const cuts=fixed.map(r=>{let low=0;for(const x of r.prefix)low=Math.floor((x+low)/10);return{...r,calculated_low4:low,low_matches:low===r.low4};});
return {schema:"p196-p0bc11-fifth-scalar-original-equations-v1",status:failed.length?"COUNTEREXAMPLE":"PASS_BOUNDED_ARITHMETIC_SOURCE_ONLY",rows,complete_paths:rows.reduce((n,r)=>n+r.paths.length,0),failed,cuts,qualification:"Only original single-cell equations and the retained fixed four-prefixes were evaluated. No orbit occurrence, Lean compilation, accepted-proof replay or provider action."};