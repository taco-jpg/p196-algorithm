function checkNewScalars(){
const rows=[],failures=[];const ng=(x,lo,hi,y,l,h)=>l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
const test=(name,dimensions,predicate,conclusion)=>{let assignments=0;const eligible=[];function go(i,r){if(i===dimensions.length){assignments++;if(predicate(r)){eligible.push({...r});if(!conclusion(r))failures.push({name,row:{...r}});}return;}const[n,max]=dimensions[i];for(let v=0;v<=max;v++){r[n]=v;go(i+1,r);}}go(0,{});rows.push({name,assignments,eligible:eligible.length,eligible_inputs:eligible});};
const x=["x",18],l=["l",1],h=["h",1],a=["a",1],b=["b",1],u=["u",1],v=["v",1],w=["w",1],t=["t",1];
test("ng_nine_second",[x,l,h],r=>ng(r.x,0,1,15,r.l,r.h),r=>r.x===17&&r.l===1&&r.h===1);
test("ng_nine_third",[x,a,l,h],r=>ng(r.x,1,1,1+9*r.a,r.l,r.h),r=>r.x===10+4*r.a&&r.l===1&&r.h===r.a);
test("ng_nine_fourth",[x,a,b,l,h],r=>ng(r.x,1,r.a,8+9*r.b,r.l,r.h),r=>r.x===3+10*r.a+5*r.b&&r.l===r.a&&r.h===1-r.b);
test("ng_four_third",[x,a,l,h],r=>ng(r.x,0,1,10+4*r.a,r.l,r.h),r=>r.x===15+2*r.a&&r.l===1&&r.h===0);
test("ng_four_fourth",[x,a,b,l,h],r=>ng(r.x,1,0,3+10*r.a+5*r.b,r.l,r.h),r=>r.x===1+5*r.a+2*r.b&&r.l===0&&r.h===r.b);
test("growing_nine_second",[x,u,v],r=>r.u===Math.floor((r.x+r.v)/10)&&15===(r.x+1)%10+(18+r.u)%10,r=>r.x===6+9*r.u&&Math.floor((r.x+1)/10)===r.u);
test("growing_nine_third",[x,a,u,v,w],r=>r.v===Math.floor((r.x+r.w)/10)&&1+9*r.a===(r.x+r.u)%10+(6+9*r.u+r.v)%10,r=>r.a===1&&r.x===4+9*r.v&&Math.floor((r.x+r.u)/10)===r.v);
test("growing_nine_fourth",[x,b,v,w,t],r=>r.w===Math.floor((r.x+r.t)/10)&&8+9*r.b===(r.x+r.v)%10+(4+9*r.v+r.w)%10,r=>r.b===0&&r.x===4+9*r.w&&Math.floor((r.x+r.v)/10)===r.w);
test("ng_eighteen_second",[x,u,l,h],r=>ng(r.x,0,0,6+9*r.u,r.l,r.h),r=>r.x===3+4*r.u&&r.l===0&&r.h===r.u);
test("ng_eighteen_third",[x,u,v,l,h],r=>ng(r.x,0,r.u,4+9*r.v,r.l,r.h),r=>r.x===2+10*r.u+4*r.v&&r.l===r.u&&r.h===r.v);
test("ng_eighteen_fourth",[x,u,v,w,l,h],r=>ng(r.x,r.u,r.v,4+9*r.w,r.l,r.h),r=>r.x===2+10*r.v-r.u+(4+r.u)*r.w&&r.l===r.v&&r.h+2*r.u*r.w===r.u+r.w);
return {schema:"p196-new-nine-fifteen-scalar-diagnostic-v1",runs:1,assignments:rows.reduce((n,r)=>n+r.assignments,0),eligible:rows.reduce((n,r)=>n+r.eligible,0),rows,failures,scope:"Eleven new bit/remainder assertions only; no prior suite, graph or actual orbit enumeration."};
}module.exports={checkNewScalars};