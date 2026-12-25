function verifyLongControl(search){
 const half=search.result.path,h=half.length-1,q=half.concat(half.slice(0,-1).reverse()),d=Array(q.length).fill(0);
 for(let i=0;i<h;i++){d[i]=Math.min(9,q[i]);d[q.length-1-i]=q[i]-d[i];}d[h]=q[h]/2;
 const digits=n=>n.toString().split("").reverse().map(Number),value=a=>BigInt(a.slice().reverse().join("")),rev=n=>BigInt(n.toString().split("").reverse().join(""));
 const column=a=>a.map((x,i)=>x+a[a.length-1-i]);
 const carry=a=>{const c=[0];for(let i=0;i<a.length;i++)c.push(Math.floor((a[i]+c[i])/10));return c;};
 const n0=value(d),nums=[n0];for(let i=0;i<3;i++)nums.push(nums[i]+rev(nums[i]));
 const rows=nums.map(n=>digits(n)),columns=rows.map(column),carries=columns.map(carry),j=search.j,L=q.length,W=L+1;
 const expectedOutput=[9,9,10].concat(Array(j-3).fill(9),[4]);
 const actualStates=Array.from({length:j-3},(_,k)=>{const i=k+4;return {i,state:[q[i-1],carries[0][i],carries[0][L-i],carries[1][i],carries[1][W-i],carries[2][i],carries[2][W-i]]};});
 const checks={qRealized:JSON.stringify(q)===JSON.stringify(columns[0]),canonical:rows.every(a=>a[a.length-1]>0&&a.every(x=>Number.isInteger(x)&&x>=0&&x<=9)),widths:JSON.stringify(rows.map(a=>a.length))===JSON.stringify([L,W,W,W]),clocks:JSON.stringify(carries.slice(0,3).map(c=>c[c.length-1]))===JSON.stringify([1,0,0]),sourceDiv11:n0%11n===0n,allDiv11:nums.every(n=>n%11n===0n),outputPrefix:JSON.stringify(columns[3].slice(0,j+1))===JSON.stringify(expectedOutput),r2777:JSON.stringify(columns[1].slice(0,5))==="[2,7,7,7,4]",initialState:JSON.stringify(actualStates.find(x=>x.i===5).state)==="[9,1,0,0,1,1,0]",q4Nine:q[4]===9,centerEven:q[h]%2===0,minimumGap:j===17&&L===47&&W===48};
 if(!Object.values(checks).every(Boolean))throw Error(JSON.stringify(checks));
 return {status:"COMPUTATIONAL_WITNESS_ONLY_NOT_LEAN_CHECKED",scope:"arbitrary canonical input; no original196 orbit occurrence",j,L,W,half:q.slice(0,h+1),inputs:nums.map(n=>n.toString()),reverseInputs:nums.slice(0,3).map(n=>rev(n).toString()),digitsLSF:rows,columns,carries,actualStates,expectedOutput,checks};
}
function verifyLongControlMod99(search){const r=verifyLongControl(search);r.scope='Arbitrary canonical input with compatible residues modulo99; no original196 orbit occurrence';r.checks.sourceMod99=BigInt(r.inputs[0])%99n===44n;r.checks.noMultipleOfThree=r.inputs.every(n=>BigInt(n)%3n!==0n);r.residues=r.inputs.map(n=>({mod9:Number(BigInt(n)%9n),mod99:Number(BigInt(n)%99n)}));if(!Object.values(r.checks).every(Boolean))throw Error('additional modular check failed');return r;}
