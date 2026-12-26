function checkFourElevenThirteenScalars(){
 const rows=[],failures=[];const bit=[0,1],floor=x=>Math.floor(x/10),mod=x=>x%10;
 const ng=(x,l,h,y,a,z)=>a===floor(x+l)&&h===floor(x+z)&&y+10*(a+h)===2*x+l+z;
 function test(name,bounds,premise,conclusion){let tested=0,matched=0,bad=[];function walk(i,a){if(i===bounds.length){tested++;if(premise(...a)){matched++;if(!conclusion(...a))bad.push(a);}return;}for(let x=0;x<=bounds[i];x++)walk(i+1,[...a,x]);}walk(0,[]);rows.push({name,bounds,tested,matched,counterexamples:bad});for(const a of bad)failures.push({name,assignment:a});}
 test("ng_four_second",[18,1,1,1],(x,a,z,b)=>ng(x,0,0,11+2*b,a,z),(x,a,z,b)=>x===5+b&&a===0&&z===1);
 test("ng_four_third",[18,1,1,1,1],(x,a,z,b,c)=>ng(x,0,1,5+5*b+3*c,a,z),(x,a,z,b,c)=>x===12+3*b+(2-b)*c&&a===1&&z===(1-b)*(1-c)+b*c);
 test("ng_four_fourth",[18,1,1,1,1,1],(x,a,z,b,c,e)=>ng(x,1,(1-b)*(1-c)+b*c,1+15*(1-c)+2*e,a,z),(x,a,z,b,c,e)=>x===e+(1-c)*(17-10*b)+10*b*c&&a===(1-b)*(1-c)+b*c&&z===1-c);
 test("growing_four_second",[18,1,1,1],(x,z,f,b)=>z===floor(x+f)&&mod(x+1)+mod(13+z)===11+2*b,(x,z,f,b)=>b<=z&&x===7+11*b+9*(1-b)*z&&floor(x+1)===z);
 test("growing_four_zero_third",[18,1,1,1,1],(x,z,f,g,c)=>f===floor(x+g)&&mod(x+z)+mod(7+9*z+f)===5+3*c,(x,z,f,g,c)=>c===1&&x===1+9*f&&floor(x+z)===f&&f<=z);
 test("growing_four_one_third",[18,1,1,1],(x,f,g,c)=>f===floor(x+g)&&mod(x+1)+mod(18+f)===10+3*c,(x,f,g,c)=>x===1+3*c+9*f&&floor(x+1)===f);
 test("growing_four_zero_fourth",[18,1,1,1,1],(x,f,g,h,e)=>g===floor(x+h)&&mod(x+f)+mod(1+9*f+g)===1+2*e,(x,f,g,h,e)=>x===2*e+9*g&&floor(x+f)===g&&g<=e+f&&!(e===0&&g===1&&h!==1));
 test("growing_four_one_fourth",[18,1,1,1,1,1],(x,f,g,h,c,e)=>g===floor(x+h)&&mod(x+f)+mod(1+3*c+9*f+g)===1+15*(1-c)+2*e,(x,f,g,h,c,e)=>c===1&&e===1&&f===1&&g===0&&h===0&&x===9&&floor(x+f)===1);
 return{schema:"p196-four-eleven-thirteen-scalar-check-v1",status:failures.length?"COUNTEREXAMPLE":"ALL_BOUNDED_IMPLICATIONS_HOLD",rows,total_assignments:rows.reduce((n,r)=>n+r.tested,0),failures,scope:"Only eight scalar predicates with coefficients0..18 and all displayed carry bits0..1. No spatial realization, occurrence, orbit search or temporal closure is inferred.",native_acceptance:false};
}
