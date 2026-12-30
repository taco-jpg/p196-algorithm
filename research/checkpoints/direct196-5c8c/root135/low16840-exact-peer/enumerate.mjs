export function enumerateExactFifths(){
 function cell(x,lo,hi){
  const rows=[];if(x<0||x>18)return rows;
  for(let b=0;b<2;b++){
   if(Math.floor((x+b)/10)!==hi)continue;
   const a=Math.floor((x+lo)/10);
   if(a>1)continue;
   const y=(x+lo)%10+(x+b)%10;
   rows.push({x,lo,hi,y,a,b});
  }
  return rows;
 }
 const three=[],four=[];
 for(let v=5;v<=9;v++)for(let g=0;g<2;g++){
  const f=Math.floor((v+g)/10),u=v+4+f;if(f>1)continue;
  for(const e0 of cell(u,0,1))for(const e1 of cell(e0.y,1,0))for(const e2 of cell(e1.y,0,0)){
   if(e2.y<=9)three.push({v,u,f,g,edges:[e0,e1,e2]});
   for(const e3 of cell(e2.y,0,0))four.push({v,u,f,g,edges:[e0,e1,e2,e3]});
  }
 }
 return {three,four};
}
