return function run() {
 const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const cases=[
 ["ng_six",[],()=>[0,0,6],(_,x,a,h)=>x===3&&a===0&&h===0],
 ["ng_three_even_second",["j"],p=>[0,1,2+2*p.j],(p,x,a,h)=>x===11+p.j&&a===1&&h===0],
 ["ng_twelve_one_second",["b"],p=>[0,0,1+9*p.b],(p,x,a,h)=>x===5*p.b&&a===0&&h===1-p.b],
 ["ng_twelve_one_third",["b","c"],p=>[0,1-p.b,3+9*p.c],(p,x,a,h)=>x===11-10*p.b+5*p.c&&a===1-p.b&&h===1-p.c],
 ["ng_zero_second",[],()=>[0,0,0],(_,x,a,h)=>x===0&&a===0&&h===0],
 ["ng_six_zero_third",["c"],p=>[0,0,11+5*p.c],(p,x,a,h)=>x===5+3*p.c&&a===0&&h===1-p.c],
 ["ng_three_zero_second",[],()=>[0,1,0],(_,x,a,h)=>x===10&&a===1&&h===0],
 ["ng_three_zero_third",["c"],p=>[1,0,5+3*p.c],(p,x,a,h)=>x===2+p.c&&a===0&&h===p.c],
 ["ng_six_five_second",[],()=>[0,0,5],(_,x,a,h)=>x===2&&a===0&&h===1],
 ["ng_six_five_third",["c"],p=>[0,1,1+5*p.c],(p,x,a,h)=>x===10+3*p.c&&a===1&&h===1-p.c],
 ["ng_twelve_nine_second",[],()=>[0,0,9],(_,x,a,h)=>x===4&&a===0&&h===1],
 ["ng_twelve_nine_third",["c"],p=>[0,1,3*p.c],(p,x,a,h)=>x===10+p.c&&a===1&&h===p.c],
 ["ng_six_four_third",["c"],p=>[0,0,10+p.c],(p,x,a,h)=>x===5&&a===0&&h===p.c],
 ["ng_six_eight_second",[],()=>[0,0,8],(_,x,a,h)=>x===4&&a===0&&h===0]
 ];
 const results=[],failures=[];let assignments=0,antecedents=0;
 for(const [name,vars,input,pred]of cases){const item={name,assignments:0,antecedents:0,failures:[]};for(let bits=0;bits<2**vars.length;bits++){const p={};vars.forEach((v,i)=>p[v]=(bits>>i)&1);const [lo,hi,y]=input(p);for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let h=0;h<=1;h++){item.assignments++;if(ng(x,lo,hi,y,a,h)){item.antecedents++;if(!pred(p,x,a,h))item.failures.push({p,x,a,h,lo,hi,y});}}}assignments+=item.assignments;antecedents+=item.antecedents;failures.push(...item.failures.map(f=>({name,...f})));results.push(item);}
 const growingCases=[
 ["growing_minimum_second",["u"],[12,15],(p,x,a,h,j)=>a===Math.floor((x+1)/10)&&h===Math.floor((x+j)/10)&&(x+1)%10+(p.u+h)%10===p.u-10,(p,x,a,h,j)=>x===9&&a===1&&h===0&&j===0],
 ["growing_three_four_second",[],[0],(p,x,a,h,j)=>a===Math.floor((x+1)/10)&&h===Math.floor((x+j)/10)&&(x+1)%10+(12+h)%10===4,(p,x,a,h,j)=>x===1+9*h&&a===h],
 ["growing_six_eight_second",[],[0],(p,x,a,h,j)=>a===Math.floor((x+1)/10)&&h===Math.floor((x+j)/10)&&(x+1)%10+(15+h)%10===8,(p,x,a,h,j)=>x===2+9*h&&a===h]
 ];
 for(const[name,vars,vals,ante,pred]of growingCases){const item={name,assignments:0,antecedents:0,failures:[]};for(const val of vals){const p=vars.length?{u:val}:{};for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let h=0;h<=1;h++)for(let j=0;j<=1;j++){item.assignments++;if(ante(p,x,a,h,j)){item.antecedents++;if(!pred(p,x,a,h,j))item.failures.push({p,x,a,h,j});}}}assignments+=item.assignments;antecedents+=item.antecedents;failures.push(...item.failures.map(f=>({name,...f})));results.push(item);}
 for(const [name,oldCoefficient,target,expected]of [["growing_three_four_third",(a)=>1+9*a,4,(j)=>3+9*j],["growing_six_eight_third",(a)=>2+9*a,9,(j)=>7+9*j]]){const item={name,assignments:0,antecedents:0,failures:[]};for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let lo=0;lo<=1;lo++)for(let j=0;j<=1;j++)for(let h=0;h<=1;h++){item.assignments++;if(lo===Math.floor((x+a)/10)&&j===Math.floor((x+h)/10)&&(x+a)%10+(oldCoefficient(a)+j)%10===target){item.antecedents++;if(x!==expected(j)||lo!==j)item.failures.push({x,a,lo,j,h});}}assignments+=item.assignments;antecedents+=item.antecedents;failures.push(...item.failures.map(f=>({name,...f})));results.push(item);}
 const item={name:"growing_three_two_third",assignments:0,antecedents:0,failures:[]};for(let x=0;x<=18;x++)for(let lo=0;lo<=1;lo++)for(let h=0;h<=1;h++)for(let c=0;c<=1;c++){item.assignments++;if(lo===Math.floor((x+1)/10)&&0===Math.floor((x+h)/10)&&(x+1)%10+9===10+3*c){item.antecedents++;if(x!==3*c||lo!==0)item.failures.push({x,lo,h,c});}}assignments+=item.assignments;antecedents+=item.antecedents;failures.push(...item.failures.map(f=>({name:item.name,...f})));results.push(item);
 return{assignments,antecedents,failures,results,qualification:"Only newly proposed scalar implications were checked. This is not Lean acceptance or an original196 occurrence search."};
};