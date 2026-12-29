function diagnose(){
  const rows=[],failures=[];let assignments=0,eligible=0;
  const ng=(x,lo,hi,y,l,h)=>x<=18&&l<=1&&h<=1&&l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
  function row(name,inputs,pre,post){const r={name,assignments:0,eligible:0,eligible_inputs:[]};for(const a of inputs){r.assignments++;assignments++;if(pre(a)){r.eligible++;eligible++;r.eligible_inputs.push(a);if(!post(a))failures.push({name,input:a});}}rows.push(r);}
  const cells=[];for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)cells.push({x,l,h});
  const wcells=[];for(let x=0;x<=18;x++)for(let w=0;w<=1;w++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)wcells.push({x,w,l,h});
  row("ng_one_one_twelve",cells,z=>ng(z.x,1,1,12,z.l,z.h),z=>z.x===15&&z.l===1&&z.h===1);
  row("ng_one_one_one_plus_five",wcells,z=>ng(z.x,1,1,1+5*z.w,z.l,z.h),z=>z.x===10+2*z.w&&z.l===1&&z.h===z.w);
  row("ng_one_one_ten_plus_two",wcells,z=>ng(z.x,1,1,10+2*z.w,z.l,z.h),z=>z.x===14+z.w&&z.l===1&&z.h===1);
  row("ng_zero_one_fourteen_plus",wcells,z=>ng(z.x,0,1,14+z.w,z.l,z.h),z=>z.x===17&&z.l===1&&z.h===z.w);
  const growing=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)growing.push({x,a,b,c});
  row("growing_one_three_eight_third",growing,z=>z.b===Math.floor((z.x+z.c)/10)&&8===(z.x+z.a)%10+(2+9*z.a+z.b)%10,z=>z.x===6+9*z.b&&Math.floor((z.x+z.a)/10)===z.b);
  return {schema:"p196-nine-seven-twelve-new-scalar-diagnostic-v1",runs:1,assignments,eligible,rows,failures,scope:"Five new scalar assertions only. No inherited scalar suite, canonical orbit, graph or native process is evaluated."};
}
module.exports={diagnose};
