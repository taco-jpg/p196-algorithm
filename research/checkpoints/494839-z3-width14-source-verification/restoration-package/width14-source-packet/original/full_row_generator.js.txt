function makeFullRowStepper(M){const scalar=t=>[8,16,14,10,2,4][t%6];return ((w,t,q)=>{
 const sc=scalar(t)>=10?1:0,sd=(scalar(t)+sc)%10,low=M.norm(q,M.leftLow(t,M.cut(t))),high=M.norm([...q].reverse(),sc);
 if(q.length!==w||q.some(x=>x>18)||low[1]!==sc||high[1]!==M.leftHigh(t,M.cut(t)))return{ok:false,why:"carry"};
 const raw=M.raw(t,q,sc),last=sd+(M.clock(t)===0?sd:[...high[0]].reverse()[w-1]);raw.push(last);
 if(M.advance(t)===1){if(raw[0]!==M.leftRow((t+1)%240)[M.cut(t)%20])return{ok:false,why:"moving-head"};}
 else if(raw[w]!==scalar((t+1)%240))return{ok:false,why:"scalar"};
 const dst=M.advance(t)===1?raw.slice(1):raw.slice(0,w);if(dst.some(x=>x>18))return{ok:false,why:"output-bound"};return{ok:true,dst};
});}
function width12and13Diagnostic(M){const step=makeFullRowStepper(M),scalar=t=>[8,16,14,10,2,4][t%6],core=[12,15,9,3,3,14,2,16,15,15,9],out=[];for(const width of [12,13])for(let k=0;k<3;k++)for(let z=0;z<(width===12?1:19);z++){const b=80*k,seed=width===12?[...core,scalar(b+20)]:[...core,z,scalar(b+20)];let q=seed,fail=null;const trace=[{phase:20,row:q}];for(let s=20;s<=30;s++){const r=step(width,(b+s)%240,q);if(!r.ok){fail={phase:s,actual:(b+s)%240,reason:r.why};break;}q=r.dst;trace.push({phase:s+1,row:q});}out.push({width,k,b,z:width===12?null:z,seed,fail,trace});}return out;}
