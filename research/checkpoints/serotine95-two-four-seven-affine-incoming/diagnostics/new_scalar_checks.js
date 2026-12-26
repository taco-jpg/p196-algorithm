function newScalarChecks(){
 const result={schema:"p196-two-four-seven-new-scalar-diagnostic-v1",assignments:0,antecedents:0,failures:[],lemmas:{}};
 const cell=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 function test(name,condition,conclusion,data){result.assignments++;const t=result.lemmas[name]??={assignments:0,antecedents:0};t.assignments++;if(condition){result.antecedents++;t.antecedents++;if(!conclusion)result.failures.push({name,data});}}
 for(let b=0;b<2;b++)for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let h=0;h<2;h++)test("ng_four_seven",cell(x,0,0,4+3*b,a,h),x===2+b&&a===0&&h===b,{b,x,a,h});
 for(let b=0;b<2;b++)for(let v=0;v<2;v++)for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let h=0;h<2;h++)test("ng_four_seven_third",cell(x,0,b,5+10*(1-b)+v,a,h),x===7+5*b+v&&a===b&&h===1-v,{b,v,x,a,h});
 for(let b=0;b<2;b++)for(let z=0;z<2;z++)for(let h=0;h<2;h++)for(let x=0;x<=18;x++)test("growing_four_seven_second",z===Math.floor((x+h)/10)&&(x+1)%10+(11+z)%10===4+3*b,x===2+3*b+9*z,{b,z,h,x});
 for(let b=0;b<2;b++)for(let v=0;v<2;v++)for(let z=0;z<2;z++)for(let h=0;h<2;h++)for(let r=0;r<2;r++)for(let x=0;x<=18;x++)test("growing_four_seven_third",h===Math.floor((x+r)/10)&&(x+z)%10+(2+3*b+9*z+h)%10===5+10*(1-b)+v,b===1&&x===v+9*h&&Math.floor((x+z)/10)===h&&h<=v+z&&h<=v+r,{b,v,z,h,r,x});
 for(let b=0;b<2;b++)for(let v=0;v<2;v++)test("accepted_tail_consequence",7+5*b+v<=2+b+9,b+v<=1,{b,v});
 result.native_acceptance=false;result.old_predicate_censuses_rerun=0;return result;
}
