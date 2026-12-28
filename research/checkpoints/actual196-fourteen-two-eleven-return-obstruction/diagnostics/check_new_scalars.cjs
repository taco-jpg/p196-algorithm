function runNewScalars() {
  const rows = [], failures = [];
  const ng=(x,lo,hi,y,l,h)=>l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
  const S=(name,test)=>{let assignments=0,eligible=0;const seen=[];test((xs,ok,out)=>{assignments++;if(ok){eligible++;seen.push(xs);if(!out)failures.push({name,xs});}});rows.push({name,assignments,eligible,eligible_inputs:seen});};
  S("ng_fourteen_second",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)z({x,a,l,h},ng(x,0,0,2+9*a,l,h),x===1+4*a&&l===0&&h===a);});
  S("ng_fourteen_third",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let v=0;v<=1;v++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)z({x,a,v,l,h},ng(x,0,a,1+9*v,l,h),x===10*a+5*v&&l===a&&h===1-v);});
  S("ng_fourteen_fourth",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let v=0;v<=1;v++)for(let w=0;w<=1;w++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)z({x,a,v,w,l,h},ng(x,a,1-v,8+9*w,l,h),x===4+10*(1-v)-a+(4+a)*w&&l===1-v&&h+2*a*w===a+w);});
  S("ng_seven_second",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)z({x,a,l,h},ng(x,0,1,1+4*a,l,h),x===10+2*a&&l===1&&h===1);});
  S("ng_seven_third",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let v=0;v<=1;v++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)z({x,a,v,l,h},ng(x,1,1,10*a+5*v,l,h),x===9+5*a+3*v&&l===1&&h===1-v);});
  S("ng_seven_fourth",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let v=0;v<=1;v++)for(let w=0;w<=1;w++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)z({x,a,v,w,l,h},ng(x,1,1-v,4+10*(1-v)-a+(4+a)*w,l,h),x===1+15*(1-v)+2*w&&l===1-v&&h+a*(1-w)===1);});
  S("ng_three_second",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)z({x,a,l,h},ng(x,0,1,10+2*a,l,h),x===15+a&&l===1&&h===0);});
  S("growing_three_second",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let A=0;A<=1;A++)for(let B=0;B<=1;B++)z({x,a,A,B},A===Math.floor((x+B)/10)&&10+2*a===(x+1)%10+(12+A)%10,x===7+2*a+9*A&&Math.floor((x+1)/10)===A&&a<=A);});
  S("growing_three_third",z=>{for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let v=0;v<=1;v++)for(let A=0;A<=1;A++)for(let B=0;B<=1;B++)for(let C=0;C<=1;C++)z({x,a,v,A,B,C},a<=A&&B===Math.floor((x+C)/10)&&9+5*a+3*v===(x+A)%10+(7+2*a+9*A+B)%10,x===2+3*a+3*v+9*B&&Math.floor((x+A)/10)===B);});
  S("growing_three_fourth_residue",z=>{for(let r=0;r<=9;r++)for(let a=0;a<=1;a++)for(let v=0;v<=1;v++)for(let w=0;w<=1;w++)for(let B=0;B<=1;B++)for(let C=0;C<=1;C++)z({r,a,v,w,B,C},1+15*(1-v)+2*w===r+(2+3*a+3*v+9*B+C)%10,false);});
  return {schema:"p196-new-fourteen-family-scalar-diagnostic-v1",scope:"Only ten new scalar assertions; no prior suite, graph or actual orbit computation.",runs:1,rows,assignments:rows.reduce((s,r)=>s+r.assignments,0),eligible:rows.reduce((s,r)=>s+r.eligible,0),failures};
}
module.exports={runNewScalars};
