function checkOneNineSevenNewCells(){
 const records=[];let assignments=0,antecedents=0,failures=0;
 for(const name of ["nine_second_cases","seven_third_after_seventeen"]){const solutions=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
  assignments++;const premise=name==="nine_second_cases"?b===Math.floor((x+c)/10)&&(x+1)%10+b===9:b===Math.floor((x+c)/10)&&(x+1)%10+(17+b)%10===7;
  if(premise){antecedents++;solutions.push([x,b,c]);const good=name==="nine_second_cases"?(x===8&&b===0)||(x===17&&b===1):x===9&&b===0&&c===0;if(!good)failures++;}
 }records.push({name,assignments:76,solutions});}
 return{schema:"p196-one-nine-seven-new-cell-check-v1",assignments,antecedents,failures,records,scope:"Only the two new scalar implications; no accepted scalar census, Lean/native process, original orbit or endpoint."};
}
