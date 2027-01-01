// Reproduce: node search.js
const table="8 39 20\n1 0 1 0 1 0 1 0\n17 5 0 1 13 4 14 12 9 8 15 16 17 13 17 9 1 4 4 11 8 16 0 9 14 11 9 11 6 13 18 9 4 7 17 15 9 7 13\n8 13 5 1 5 8 9 8 2 18 14 13 15 12 12 7 11 5 8 6 10 15 7 10 4 7 2 2 8 10 13 8 14 11 15 14 5 17 11\n17 6 11 2 10 16 18 16 5 17 10 8 12 6 5 16 2 11 16 13 1 11 16 0 9 14 4 4 17 1 7 18 9 4 12 9 12 15 4\n8 14 8 4 3 8 16 16 12 13 9 9 11 9 11 12 9 4 9 11 5 3 9 7 10 4 9 8 12 9 8 16 8 14 7 3 3 9 10\n17 8 17 8 6 17 13 14 6 8 0 0 4 0 4 5 9 10 9 2 11 6 18 15 0 9 18 17 4 9 18 12 18 8 15 6 7 9 1\n8 16 16 16 14 14 12 9 11 14 8 0 4 4 4 9 15 0 0 12 4 8 15 15 6 10 8 17 12 14 8 12 12 17 14 12 13 16 10\n17 13 14 14 10 10 6 0 4 9 17 0 8 8 9 9 10 1 1 4 9 17 11 11 14 0 18 15 6 9 18 5 6 16 10 6 8 14 1\n8 12 9 10 6 2 7 6 4 14 7 8 8 16 18 9 0 2 2 5 14 7 10 4 7 5 9 15 12 16 8 14 11 13 8 7 14 13 6\n17 3 1 13 17 11 14 3 18 1 2 0 7 3 14 12 15 9 7 13\n12 11 4 5 12 10 7 8 12 10 3 2 7 10 8 8 9 5 17 11\n6 3 9 11 5 1 15 17 5 1 7 4 15 0 17 16 18 11 15 4\n10 9 13 1 7 6 7 14 13 6 8 11 10 6 8 15 16 11 8 10\n2 0 7 3 14 12 15 9 7 13 17 3 1 13 17 11 14 3 18 1\n3 2 7 10 8 8 9 5 17 11 12 11 4 5 12 10 7 8 12 10\n7 4 15 0 17 16 18 11 15 4 6 3 9 11 5 1 15 17 5 1\n8 11 10 6 8 15 16 11 8 10 10 9 13 1 7 6 7 14 13 6\n";
function experiment(table){
 const a=table.trim().split(/\s+/).map(Number), [p,b,m]=a, G=a.slice(3,3+p);
 const B=Array.from({length:p},(_,i)=>a.slice(3+p+i*b,3+p+(i+1)*b));
 const W=Array.from({length:p},(_,i)=>a.slice(3+p+p*b+i*m,3+p+p*b+(i+1)*m));
 if(p!==8||b!==39||m!==20)throw Error("table shape");
 let rng=0x867243ab;
 function rand(n){rng^=rng<<13;rng^=rng>>>17;rng^=rng<<5;return (rng>>>0)%n;}
 const rev=x=>Array.from(x).reverse();
 const frame=q=>B[0].concat(...Array.from({length:q},()=>W[0]));
 const f5=frame(5),f6=frame(6);
 function word(f,h){return Uint8Array.from(f.concat(h,rev(h),rev(f)));}
 function step(x){
   const d=new Uint8Array(x.length+1);let c=0;
   for(let i=0;i<x.length;i++){const v=x[i]+c;c=v>=10?1:0;d[i]=v-10*c;}
   let n=x.length;if(c)d[n++]=c;else while(n>1&&d[n-1]===0)n--;
   const y=new Uint8Array(n);
   for(let i=0,j=n-1;i<=j;i++,j--)y[i]=y[j]=d[i]+d[j];
   return y;
 }
 function value(x){let n=0n;for(let i=x.length-1;i>=0;i--)n=n*10n+BigInt(x[i]);return n;}
 function replay(h){let z=word(f5,h),n=value(z);for(let t=0;t<80;t++){
   const s=n.toString(),r=rev(s).join("");if(s===r)throw Error("palindrome control");
   n+=BigInt(r); const y=step(z);if(y.length!==z.length+G[t%8]||value(y)!==n)throw Error("ordinary control");
   z=y;
 }return z;}
 function evaluate(h){
   let z=word(f5,h);for(let t=0;t<80;t++){let y=step(z);if(y.length!==z.length+G[t%8])throw Error("clock");z=y;}
   let fm=0,fd=0,cm=0,cd=0,pre=0;const d=[];
   for(let i=0;i<f6.length;i++){let v=Math.abs(z[i]-f6[i]);fm+=Number(v>0);fd+=v;if(i===pre&&v===0)pre++;}
   for(let i=0;i<h.length;i++){let x=z[f6.length+i];d.push(x);let v=Math.abs(x-h[i]);cm+=Number(v>0);cd+=v;}
   if(z.length!==2*(f6.length+h.length))throw Error("terminal length");
   return {fm,fd,cm,cd,pre,d};
 }
 function residue(h){return (772+2*h.reduce((x,y)=>x+y,0))%3;}
 function repair(h){const i=h.length-1;let r=residue(h);if(r){const choices=[];for(let x=0;x<19;x++)if((r+2*(x-h[i])+39)%3===0)choices.push(x);h[i]=choices[rand(choices.length)];}return h;}
 function make(n){return repair(Array.from({length:n},()=>rand(19)));}
 function score(e,mode){return mode===0?e.fm*10000+e.fd*20+e.cm:mode===1?(e.fm+e.cm)*10000+(e.fd+e.cd)*10-e.pre:-e.pre*10000+e.fm*100+e.fd;}
 let controls=0;for(let n of [20,30,40,60])for(let k=0;k<4;k++){let h=make(n),z=replay(h),e=evaluate(h);if(e.d.some((v,i)=>v!==z[f6.length+i]))throw Error("projection");controls+=80;}
 const logs=[];const report={controls,sourceFrame:f5.length,targetFrame:f6.length,results:logs,frameEdges:0,returns:0};
 for(const n of [20,30,40,60]){
   let best=null,bestH=null,maxPrefix=0,minTotal=Infinity,edge=0,ret=0,evals=0,projectionTrials=0;
   function observe(h,e){
      evals++;maxPrefix=Math.max(maxPrefix,e.pre);minTotal=Math.min(minTotal,e.fm+e.cm);
      if(!best||e.fm<best.fm||e.fm===best.fm&&e.fd<best.fd){best=e;bestH=h.slice();}
      if(!e.fm){edge++;const z=replay(h);if(!z.every((v,i)=>v===word(f6,e.d)[i]))throw Error("frame exact");}
      if(!e.fm&&!e.cm){ret++;report.witness={half:h,period:80,gain:1};}
   }
   for(let mode=0;mode<3;mode++){
      let h=make(n),e=evaluate(h);observe(h,e);let stalled=0;
      for(let j=0;j<1000;j++){
         if(report.witness)break;
         let g;
         if(stalled>=90){g=make(n);stalled=0;h=g;e=evaluate(h);observe(h,e);continue;}
         if(j%7===0){g=repair(e.d.slice());projectionTrials++;}
         else{g=h.slice();let k=1+(rand(8)===0?rand(Math.min(9,n)):0);while(k--){g[rand(n)]=rand(19);}repair(g);}
         let ne=evaluate(g);observe(g,ne);
         if(score(ne,mode)<=score(e,mode)||rand(100)<2){if(score(ne,mode)<score(e,mode))stalled=0;else stalled++;h=g;e=ne;}else stalled++;
      }
   }
   report.frameEdges+=edge;report.returns+=ret;logs.push({centreLength:2*n,evals,projectionTrials,bestFrameMismatch:best.fm,bestFrameL1:best.fd,centreMismatchAtBest:best.cm,maxPrefix,minTotalMismatch:minTotal,bestHalf:bestH,frameEdges:edge,returns:ret});
   if(report.witness)break;
 }
 return report;
}
console.log(JSON.stringify(experiment(table),null,2));
