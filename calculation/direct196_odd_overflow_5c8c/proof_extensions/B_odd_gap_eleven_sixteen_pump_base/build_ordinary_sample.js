function buildOrdinarySixteenBase(packet,k=0){
 if(!Number.isInteger(k)||k<0)throw Error("cycle count");
 const columns=packet.prefix.concat(...Array.from({length:k},()=>packet.cycle),packet.suffix),cut=columns.length,m=packet.baseM+packet.period*k,rows=[];
 for(let j=15;j>=0;j--){const half=columns.map(a=>a.inputs[j]),middle=packet.centreChain[15-j];rows.push(half.concat(middle,half.slice().reverse()));}
 const outputHalf=[11,11].concat(Array(m).fill(0));rows.push(outputHalf.concat(packet.centreChain[16],outputHalf.slice().reverse()));
 const q=rows[0],digits=new Array(q.length).fill(0);for(let i=0;i<Math.floor(q.length/2);i++){digits[q.length-1-i]=Math.min(9,q[i]);digits[i]=q[i]-digits[q.length-1-i];}if(q.length%2){if(q[Math.floor(q.length/2)]%2)throw Error("odd centre coefficient");digits[Math.floor(q.length/2)]=q[Math.floor(q.length/2)]/2;}
 if(digits.at(-1)===0||!digits.every(x=>Number.isInteger(x)&&0<=x&&x<=9))throw Error("canonical realization");
 const seed=digits.slice().reverse().join(""),numbers=[seed],reverse=s=>s.split("").reverse().join("");let n=BigInt(seed);
 for(let step=0;step<17;step++){n+=BigInt(reverse(n.toString()));numbers.push(n.toString());}
 let checkedColumns=0;for(let j=0;j<rows.length;j++){const ds=Array.from(numbers[j]).reverse().map(Number),qs=ds.map((d,i)=>d+ds[ds.length-1-i]);if(JSON.stringify(qs)!==JSON.stringify(rows[j]))throw Error("ordinary column mismatch "+j);checkedColumns+=qs.length;}
 const prefixTriples=rows.slice(0,16).map(r=>r.slice(0,3));
 return{status:"COMPUTATIONAL_ORDINARY16_BASE_NATIVE_PENDING",k,m,growth:packet.growth,cut,oldestTrueMidpoint:rows[0].length/2,inputs:columns.map(a=>a.inputs),states:[columns[0].before].concat(columns.map(a=>a.after)),outputs:outputHalf,centreChain:packet.centreChain,rows,seed,numbers,firstPalindrome:numbers.findIndex(s=>s===reverse(s)),checkedColumns,prefixTriples,actual196_entry:false,commonCut:cut,trueOldestMidpoint:rows[0].length/2,oldestCentre:packet.centreChain[0],widths:rows.map(r=>r.length)};
}
