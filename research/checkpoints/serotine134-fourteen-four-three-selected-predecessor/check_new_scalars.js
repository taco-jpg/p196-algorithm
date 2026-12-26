function checkNewScalars(){
const cell=(x,lo,hi,y,l,h)=>x<=18&&l<=1&&h<=1&&l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
let assignments=0,antecedents=0;const failures=[],cases=[];
for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){
 assignments++;if(!cell(x,0,a,3+9*b,l,h))continue;antecedents++;
 const row={lemma:"ng_fourteen_three_third",a,b,x,l,h};cases.push(row);
 if(!(x===1+10*a+5*b&&l===a&&h===1-b))failures.push(row);
}
for(let b=0;b<=1;b++)for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){
 assignments++;if(!cell(x,1,0,1+5*b,l,h))continue;antecedents++;
 const row={lemma:"ng_seven_one_five_third",b,x,l,h};cases.push(row);
 if(!(x===2*b&&l===0&&h===b))failures.push(row);
}
return {scope:"Only the two new scalar statements; no donor census or native proof execution.",assignments,antecedents,failures,cases,native_acceptance:false};
}
