function checkNewThirteenSevenScalars(){
 const c=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const predicates=[
 {name:"ng_0_1_seven",lo:0,hi:1,out:7,accept:(x,a,b)=>x===13&&a===1&&b===1},
 {name:"ng_1_1_one",lo:1,hi:1,out:1,accept:(x,a,b)=>x===10&&a===1&&b===0},
 {name:"ng_1_0_zero_impossible",lo:1,hi:0,out:0,accept:()=>false}];
 return predicates.map(p=>{let assignments=0,antecedents=0;const failures=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){assignments++;if(c(x,p.lo,p.hi,p.out,a,b)){antecedents++;if(!p.accept(x,a,b))failures.push({x,a,b});}}return{name:p.name,predicate:"NgCell x "+p.lo+" "+p.hi+" "+p.out+" a b",bounds:{x:[0,18],a:[0,1],b:[0,1]},assignments,antecedents,failures};});
}
