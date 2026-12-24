'use strict';
// Reference translation of frozen row_support.py. These arbitrary-width masks
// are transient reference data, never ordinary relation/live-mask state.
const assert=require('assert/strict');
const ROWS=[],LEFT=[],RIGHT=[],MASKS=Array.from({length:9},()=>Array(19).fill(0n));
const LEFT_ROWS=Array(40).fill(0n),RIGHT_ROWS=Array(40).fill(0n);
const STATE_BITS=Array.from({length:40},(_,i)=>1n<<BigInt(i));
for(let q=0;q<19;q++)for(let l=0;l<2;l++)for(let h=0;h<2;h++)for(let p=0;p<10;p++){
 const row=[q,l,(q+l)%10,Math.floor((q+l)/10),h,(q+h)%10,Math.floor((q+h)/10),p,(q+l)%10+p];
 const i=ROWS.length,bit=1n<<BigInt(i),left=row[1]+2*row[6]+4*row[7],right=row[3]+2*row[4]+4*row[5];
 ROWS.push(row);LEFT.push(left);RIGHT.push(right);
 for(let k=0;k<9;k++)MASKS[k][row[k]]|=bit;
 LEFT_ROWS[left]|=bit;RIGHT_ROWS[right]|=bit;
}
assert.equal(ROWS.length,760);
const FULL=(1n<<760n)-1n,domainCache=new Map(),stateCache=new Map();
function values(mask){const out=[];for(let x=0;x<19;x++)if(mask&(1<<x))out.push(x);return out;}
function domainRows(k,mask){
 const key=k*524288+mask;if(domainCache.has(key))return domainCache.get(key);
 let out=0n;for(const x of values(mask))out|=MASKS[k][x];
 if(domainCache.size>=32768)domainCache.clear();domainCache.set(key,out);return out;
}
function stateRows(right,mask){
 const key=(right?'1:':'0:')+mask.toString();if(stateCache.has(key))return stateCache.get(key);
 const rows=right?RIGHT_ROWS:LEFT_ROWS;let out=0n;
 for(let s=0;s<40;s++)if(mask&STATE_BITS[s])out|=rows[s];
 if(stateCache.size>=4096)stateCache.clear();stateCache.set(key,out);return out;
}
function statesFromRows(right,active){
 const rows=right?RIGHT_ROWS:LEFT_ROWS;let out=0n;
 for(let s=0;s<40;s++)if(active&rows[s])out|=STATE_BITS[s];return out;
}
function filter(domains,leftDomains,rightDomains,highLeft,lowHead,retainRows=false){
 assert(domains.every(ds=>ds.length===9&&ds.every(d=>Number.isInteger(d)&&d>=0&&d<(1<<19))));
 assert.equal(leftDomains.length,3);assert.equal(rightDomains.length,5);
 assert(leftDomains[0]>=0&&leftDomains[0]<4&&leftDomains[1]>=0&&leftDomains[1]<4);
 assert(rightDomains[0]>=0&&rightDomains[0]<4&&rightDomains[1]>=0&&rightDomains[1]<4);
 assert(rightDomains[2]>=0&&rightDomains[2]<(1<<10));
 assert([leftDomains[2],rightDomains[3],rightDomains[4]].every(d=>Number.isInteger(d)&&d>=0&&d<(1<<19)));
 assert(highLeft.length===2&&lowHead.length===2&&[...highLeft,...lowHead].every(x=>Number.isInteger(x)&&x>=0&&x<10));
 let start=0n,end=0n;
 for(let l=0;l<2;l++)for(let h=0;h<2;h++){
  if((leftDomains[0]&(1<<l))&&(leftDomains[1]&(1<<h))&&(leftDomains[2]&(1<<highLeft[h])))
   start|=STATE_BITS[l+2*h+4*highLeft[h]];
  for(let p=0;p<10;p++)if((rightDomains[0]&(1<<l))&&(rightDomains[1]&(1<<h))&&
    (rightDomains[2]&(1<<p))&&(rightDomains[3]&(1<<lowHead[l]))&&(rightDomains[4]&(1<<(lowHead[l]+p))))
   end|=STATE_BITS[l+2*h+4*p];
 }
 const local=domains.map(ds=>{let active=FULL;for(let k=0;k<9;k++)active&=domainRows(k,ds[k]);return active;});
 const forward=[start];
 for(const active of local)forward.push(statesFromRows(true,active&stateRows(false,forward[forward.length-1])));
 if(!(forward[domains.length]&end))return {ok:false,forward};
 const backward=Array(domains.length+1).fill(0n);backward[domains.length]=end;
 for(let j=domains.length-1;j>=0;j--)backward[j]=statesFromRows(false,local[j]&stateRows(true,backward[j+1]));
 const cells=[],rowIndices=[];
 for(let j=0;j<domains.length;j++){
  const active=local[j]&stateRows(false,forward[j])&stateRows(true,backward[j+1]);
  const ds=Array(9).fill(0);
  for(let k=0;k<9;k++)for(let x=0;x<19;x++)if(active&MASKS[k][x])ds[k]|=1<<x;
  cells.push(ds);
  if(retainRows){const ids=[];for(let i=0;i<760;i++)if(active&(1n<<BigInt(i)))ids.push(i);rowIndices.push(ids);}
 }
 const leftSupported=start&backward[0],rightSupported=end&forward[domains.length];
 const left=Array(3).fill(0),right=Array(5).fill(0);
 for(let s=0;s<40;s++){
  const l=s%2,h=Math.floor(s/2)%2,p=Math.floor(s/4),v=[l,h,p];
  if(leftSupported&STATE_BITS[s])for(let k=0;k<3;k++)left[k]|=1<<v[k];
  if(rightSupported&STATE_BITS[s]){
   for(let k=0;k<3;k++)right[k]|=1<<v[k];
   right[3]|=1<<lowHead[l];right[4]|=1<<(lowHead[l]+p);
  }
 }
 const out={ok:true,cells,left,right,leftSupported,rightSupported,forward,backward};
 if(retainRows)out.rowIndices=rowIndices;return out;
}
module.exports={filter,ROWS,LEFT,RIGHT};
