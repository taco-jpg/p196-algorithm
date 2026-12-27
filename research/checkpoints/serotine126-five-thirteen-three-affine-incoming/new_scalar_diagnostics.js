function runNewScalarDiagnostics(){
"use strict";
const cell=(x,lo,hi,y,l,h)=>x<=18&&l<=1&&h<=1&&l===Math.floor((x+lo)/10)&&hi===Math.floor((x+h)/10)&&y+10*(l+hi)===2*x+lo+h;
const records=[];
const record=(name,run)=>{const r={name,assignments:0,antecedents:0,failures:[],satisfying_rows:[]};run((vars,antecedent,conclusion)=>{r.assignments++;if(antecedent){r.antecedents++;r.satisfying_rows.push(vars);if(!conclusion)r.failures.push(vars);}});r.failed=r.failures.length;records.push(r);};
record("ng_zero_one_thirteen_seventeen",test=>{for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)for(let b=0;b<=1;b++)test({x,l,h,b},cell(x,0,1,13+4*b,l,h),x===16+2*b&&l===1&&h===1);});
record("ng_one_one",test=>{for(let x=0;x<=18;x++)for(let y=0;y<=18;y++)for(let l=0;l<=1;l++)for(let h=0;h<=1;h++)test({x,y,l,h},cell(x,1,1,y,l,h),x===9+Math.floor((y+1)/2)&&l===1&&h===(y+1)%2);});
record("growing_five_thirteen_second",test=>{for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++)test({x,l,u,v},l===Math.floor((x+1)/10)&&u===Math.floor((x+v)/10)&&(x+1)%10+(14+u)%10===13,x===8+9*u&&l===u);});
record("growing_five_thirteen_third",test=>{for(let x=0;x<=18;x++)for(let l=0;l<=1;l++)for(let u=0;u<=1;u++)for(let v=0;v<=1;v++)for(let t=0;t<=1;t++)for(let c=0;c<=1;c++)test({x,l,u,v,t,c},l===Math.floor((x+u)/10)&&v===Math.floor((x+t)/10)&&(x+u)%10+(8+9*u+v)%10===3+5*c,c===1&&((u===0&&v===0&&x===0&&l===0)||(u===1&&v===0&&x===0&&l===0)||(u===1&&v===1&&x===9&&l===1&&t===1)));});
return{schema:"p196-r126-five-thirteen-three-new-scalar-diagnostic-v1",scope:"Only four newly authored scalar implications; no accepted theorem or previous census is executed.",records,checks_failed:records.reduce((n,r)=>n+r.failed,0),lean_execution:false,proof_status:"Diagnostic only; universal statements are supplied as Lean source and remain native pending."};
}
