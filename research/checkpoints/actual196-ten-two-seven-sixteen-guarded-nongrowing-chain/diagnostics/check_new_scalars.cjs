"use strict";
function runNewScalars(){
 const results=[],failures=[];
 const ng=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 let states=0,satisfiers=0;
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){states++;if(ng(x,0,0,7+9*b,l,h)){satisfiers++;if(!(x===3+5*b&&l===0&&h===1-b))failures.push({case:"ng_zero_zero_seven_sixteen",x,b,l,h});}}
 results.push({name:"ng_zero_zero_seven_sixteen",states,satisfiers});
 states=0;satisfiers=0;
 for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){states++;if(ng(x,0,1,1,l,h)){satisfiers++;if(!(x===10&&l===1&&h===1))failures.push({case:"ng_zero_one_one",x,l,h});}}
 results.push({name:"ng_zero_one_one",states,satisfiers});
 states=0;satisfiers=0;
 for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++){states++;if(ng(x,1,1,3+5*b,l,h)){satisfiers++;if(!(x===11+2*b&&l===1&&h===b))failures.push({case:"ng_one_one_three_eight",x,b,l,h});}}
 results.push({name:"ng_one_one_three_eight",states,satisfiers});
 states=0;satisfiers=0;
 for(let x=0;x<=18;x++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++){states++;if(u===Math.floor((x+v)/10)&&7===(x+1)%10+(12+u)%10){satisfiers++;if(!(x===4+9*u&&Math.floor((x+1)/10)===u))failures.push({case:"growing_ten_two_third",x,u,v});}}
 results.push({name:"growing_ten_two_third",states,satisfiers});
 return {schema:"p196-new-guarded-ten-two-scalars-v1",status:failures.length?"FAILED":"BOUNDED_NEW_SCALARS_PASS_NOT_LEAN",results,states:results.reduce((s,r)=>s+r.states,0),satisfiers:results.reduce((s,r)=>s+r.satisfiers,0),failures,old_suites_replayed:0,actual_orbit_occurrence_claimed:false};
}
module.exports={runNewScalars};
