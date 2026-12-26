function checkNewNineCells(){
 const specs=[
 {name:"ng_nine_after_one_zero",lo:1,hi:0,y:9,want:"x=4+5*a and b=0"},
 {name:"ng_nine_after_ones",lo:1,hi:1,y:9,want:"x=14 and a=1 and b=0"},
 {name:"ng_fourteen_after_zeroes",lo:0,hi:0,y:14,want:"x=7 and a=0 and b=0"}
 ];
 let assignments=0,antecedents=0,failures=0;const records=[];
 for(const s of specs){const solutions=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
 assignments++;const premise=a===Math.floor((x+s.lo)/10)&&s.hi===Math.floor((x+b)/10)&&s.y+10*(a+s.hi)===2*x+s.lo+b;
 if(premise){antecedents++;solutions.push([x,a,b]);const good=s.name==="ng_nine_after_one_zero"?x===4+5*a&&b===0:s.name==="ng_nine_after_ones"?x===14&&a===1&&b===0:x===7&&a===0&&b===0;if(!good)failures++;}
 }records.push({...s,assignments:76,solutions});}
 return{schema:"p196-eleven-fourteen-nine-new-cell-check-v1",assignments,antecedents,failures,records,scope:"Three new scalar implications only. No accepted scalar enumeration, original orbit, Lean process or proof replay."};
}