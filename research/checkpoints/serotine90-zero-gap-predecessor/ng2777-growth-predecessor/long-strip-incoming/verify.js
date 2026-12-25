function verifyIncomingControl(result,following){
 const t=result.candidates[0].columns,L=t.length,h=(L-1)/2,d=Array(L).fill(0);
 for(let i=0;i<h;i++){d[i]=Math.min(9,t[i]-(i===0?1:0));d[L-1-i]=t[i]-d[i];}d[h]=t[h]/2;
 const val=a=>BigInt(a.slice().reverse().join("")),rev=n=>BigInt(n.toString().split("").reverse().join(""));
 const digits=n=>n.toString().split("").reverse().map(Number),col=a=>a.map((x,i)=>x+a[a.length-1-i]);
 const carry=q=>{const c=[0];q.forEach(x=>c.push(Math.floor((x+c[c.length-1])/10)));return c;};
 const nums=[val(d)];for(let k=0;k<4;k++)nums.push(nums[k]+rev(nums[k]));
 const rows=nums.map(digits),columns=rows.map(col),carries=columns.map(carry),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks={inputProfile:eq(columns[0],t),targetProfile:eq(columns[1],following.columns[0]),allThreeFurtherProfiles:columns.slice(2).every((q,k)=>eq(q,following.columns[k+1])),allThreeFurtherValues:nums.slice(2).every((n,k)=>n.toString()===following.inputs[k+1]),canonical:rows.every(a=>a[a.length-1]>0&&a.every(x=>x>=0&&x<=9)),widths:eq(rows.map(a=>a.length),[47,47,48,48,48]),clocks:eq(carries.slice(0,4).map(c=>c.at(-1)),[0,1,0,0]),allDiv11:nums.every(n=>n%11n===0n),allNonzeroMod3:nums.every(n=>n%3n!==0n),residues99:eq(nums.map(n=>Number(n%99n)),[22,44,88,77,55]),sourcePrefix:eq(t.slice(0,5),[5,17,5,7,4]),actualMarker:columns[4][17]===4};
 if(!Object.values(checks).every(Boolean))throw Error(JSON.stringify(checks));
 return {status:"COMPUTATIONAL_WITNESS_ONLY_LEAN_PENDING",scope:"Five canonical integers, four actual edges; no original196 occurrence",inputs:nums.map(String),digitsLSF:rows,columns,carries,residues:nums.map(n=>({mod9:Number(n%9n),mod99:Number(n%99n)})),checks};
}
