function verifyNewThirdCells(){
 const specs=[
  {name:"ng_ten_after_one_zero",lo:1,hi:0,y:10,want:[4,0,1]},
  {name:"ng_four_after_ones",lo:1,hi:1,y:4,want:[11,1,1]}
 ];
 const records=[];let assignments=0,antecedents=0,failures=0;
 for(const s of specs){const solutions=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
  assignments++;
  const holds=a===Math.floor((x+s.lo)/10)&&s.hi===Math.floor((x+b)/10)&&s.y+10*(a+s.hi)===2*x+s.lo+b;
  if(holds){antecedents++;solutions.push([x,a,b]);if(JSON.stringify([x,a,b])!==JSON.stringify(s.want))failures++;}
 }
 records.push({...s,assignments:76,solutions});}
 return{schema:"p196-eleven-fourteen-ten-new-third-cells-v1",assignments,antecedents,failures,records,scope:"Only two new scalar implications; no old scalar theorem, numeric orbit or Lean proof was executed."};
}
