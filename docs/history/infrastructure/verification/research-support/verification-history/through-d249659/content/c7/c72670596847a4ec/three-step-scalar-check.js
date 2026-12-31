"use strict";
return function checkXLowSeventhThreeSteps(){
 const div=n=>Math.floor(n/10),rows=[];
 for(let t=3;t<=5;t++)for(let x8=3;x8<=19;x8++)for(let xf8=0;xf8<=1;xf8++)
 for(let wf8=0;wf8<=1;wf8++)for(let vf8=0;vf8<=1;vf8++)
 for(let uf8=0;uf8<=1;uf8++){
  const xf7=div(x8+xf8);if(xf7>1)continue;
  const w6=11,w7=(t+1)%10+(t+xf7)%10,w8=x8%10+(x8+xf8)%10;
  const wf7=div(w8+wf8),wf6=div(w7+wf7);
  const v6=w6%10+(3+div(w6+wf6))%10;
  const v7=(w7+div(w6))%10+(w6+wf6)%10;
  const v8=(w8+div(w7+div(w6)))%10+(w7+wf7)%10;
  const vf7=div(v8+vf8),vf6=div(v7+vf7);
  const u6=v6%10+(6+div(v6+vf6))%10;
  const u7=(v7+div(v6))%10+(v6+vf6)%10;
  const u8=(v8+div(v7+div(v6)))%10+(v7+vf7)%10;
  const uf7=div(u8+uf8);
  const pass=u6===11&&((u7>=6&&u7<=10)||(u7>=14&&u7<=15))&&(u7!==14||uf7===1);
  rows.push({t,x8,xf8,wf8,vf8,uf8,xf7,w6,w7,w8,wf6,wf7,v6,v7,v8,vf6,vf7,u6,u7,u8,uf7,pass});
 }
 return {status:"EXECUTED_JS_NOT_LEAN",rows,count:rows.length,failures:rows.filter(r=>!r.pass),qualification:"New low-seventh three-step implication. The stated reverse bit already bounds x8<=19; physical column bound18 is stronger. No saved frontier rerun."};
};