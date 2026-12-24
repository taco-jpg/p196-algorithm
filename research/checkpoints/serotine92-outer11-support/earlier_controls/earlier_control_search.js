function earlierOuterElevenControls(maxWidth, sourceOuter, earlierCarry){
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 const pair=n=>{const d=n.toString().split("").map(Number).reverse();return d.map((x,i)=>x+d[d.length-1-i]);};
 const found={},attempts=[];let total=0;
 for(let L=2;L<=maxWidth;L++){
  const depth=Math.ceil(L/2),q=Array(L).fill(0);q[0]=q[L-1]=sourceOuter;let tested=0,matches=0;
  function visit(i){
   if(Object.keys(found).length===3)return;
   if(i<depth){const center=i===L-1-i;for(let a=0;a<=18;a+=center?2:1){q[i]=q[L-1-i]=a;visit(i+1);}return;}
   tested++;total++;const d=Array(L).fill(0);
   for(let j=0;j<depth;j++){if(j===L-1-j)d[j]=q[j]/2;else{d[j]=j===0?Math.min(q[j]-1,9):Math.min(q[j],9);d[L-1-j]=q[j]-d[j];}}
   let x=BigInt(d.slice().reverse().join(""));if(x%3n===0n||x%11n!==0n)return;const ns=[x.toString()],clock=[];let first=null;
   for(let t=0;t<9;t++){const xr=rev(x);if(first===null&&x===xr)first=t;const y=x+xr,g=y.toString().length>x.toString().length?1:0;clock.push(g);if(g!==Number((String(earlierCarry)+"10001000")[t]))return;x=y;ns.push(x.toString());}
   if(first!==null||x!==rev(x))return;
   const Q=pair(BigInt(ns[5]));if(Q[0]!==11)return;matches++;
   const z=Q[1];if(found[z]===undefined)found[z]={seed:ns[0],sourceWidth:L,sourcePairWord:q.slice(),trajectory:ns,clock,firstPalindromeTime:9,UPairWord:pair(BigInt(ns[2])),QPairWord:Q};
  }
  visit(1);attempts.push({sourceWidth:L,tested,matches});if(Object.keys(found).length===3)break;
 }
 return{status:"COMPUTATIONAL_ONLY",method:"Complete symmetric source pair words; actual canonical source; literal first-hit clock"+String(earlierCarry)+"10001000.",sourceOuter,earlierCarry,maxWidth,total,attempts,found};
}

const result = {
  nongrowth: earlierOuterElevenControls(11, 5, 0),
  growth: earlierOuterElevenControls(11, 9, 1)
};
process.stdout.write(JSON.stringify(result, null, 2) + "\n");
