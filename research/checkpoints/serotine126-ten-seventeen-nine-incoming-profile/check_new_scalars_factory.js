function checkNewTenSeventeenCells(){
 const results=[],failures=[];let assignments=0,antecedents=0;
 const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 for(const [name,hi,y,expected] of [["ng_0_1_8",1,8,[14,1,0]],["ng_0_0_14",0,14,[7,0,0]]]){
  const rows=[];let count=0;for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){count++;if(ng(x,0,hi,y,a,b)){rows.push([x,a,b]);if(JSON.stringify([x,a,b])!==JSON.stringify(expected))failures.push({name,row:[x,a,b]});}}
  assignments+=count;antecedents+=rows.length;results.push({name,assignments:count,solutions:rows});
 }
 {const rows=[];let count=0;for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let c=0;c<=1;c++){count++;if(a===Math.floor((x+c)/10)&&(x+1)%10+(14+a)%10===8){rows.push([x,a,c]);if(x!==3+9*a||Math.floor((x+1)/10)!==a)failures.push({name:"growing_five_eight_second",row:[x,a,c]});}}assignments+=count;antecedents+=rows.length;results.push({name:"growing_five_eight_second",assignments:count,solutions:rows});}
 {const rows=[];let count=0;for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let c=0;c<=1;c++)for(let h=0;h<=1;h++)for(let b=0;b<=1;b++){count++;if(c===Math.floor((x+h)/10)&&(x+a)%10+(3+9*a+c)%10===9+5*b){rows.push([x,a,c,h,b]);if(b!==0||x!==6+9*c||Math.floor((x+a)/10)!==c)failures.push({name:"growing_five_eight_affine_third",row:[x,a,c,h,b]});}}assignments+=count;antecedents+=rows.length;results.push({name:"growing_five_eight_affine_third",assignments:count,solutions:rows});}
 return{schema:"p196-ten-seventeen-nine-new-cell-diagnostic-v1",assignments,antecedents,failures,results,scope:"Only four new scalar implications; no old scalar census or history search."};
}
