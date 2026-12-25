function verifySixRowFixed(entry,j) {
  const m=j+6, half=entry.source_path.slice(0,m);
  const source=[...half,...half.slice().reverse()];
  function pairNext(row) {
    let carry=0; const digits=[];
    for(const x of row) { digits.push((x+carry)%10); carry=Math.floor((x+carry)/10); }
    if(carry)digits.push(carry);
    return {digits,clock:carry,next:digits.map((x,i)=>x+digits[digits.length-1-i])};
  }
  const rows=[source],steps=[];
  for(let k=0;k<6;k++){const z=pairNext(rows[k]);steps.push(z);rows.push(z.next);}
  const d=Array(2*m).fill(0);
  for(let i=0;i<m;i++){d[i]=Math.floor(source[i]/2);d[2*m-1-i]=source[i]-d[i];}
  let n=0n;for(let i=d.length-1;i>=0;i--)n=n*10n+BigInt(d[i]);
  const nums=[n.toString()],numberDigits=[d],numericPairs=[];
  for(let k=0;k<6;k++){n=n+BigInt(n.toString().split("").reverse().join(""));nums.push(n.toString());numberDigits.push([...n.toString()].reverse().map(Number));}
  for(let k=0;k<numberDigits.length;k++){const ds=numberDigits[k];numericPairs.push(ds.map((x,i)=>x+ds[ds.length-1-i]));}
  const fullJoins=rows.every((row,k)=>JSON.stringify(row)===JSON.stringify(numericPairs[k]));
  const tail=[4,17,16,5,9,13,2];
  const target=rows[6];
  const head=JSON.stringify(target.slice(0,3))===JSON.stringify([9,9,10]);
  const nines=target.slice(3,j).every(x=>x===9);
  const tailPass=JSON.stringify(target.slice(j,j+7))===JSON.stringify(tail);
  return {j,source_half:half,source_digits:d,rows,clocks:steps.map(x=>x.clock),numbers:nums,
    number_digits:numberDigits,mod11:nums.map(x=>Number(BigInt(x)%11n)),
    mod9:nums.map(x=>Number(BigInt(x)%9n)),full_numeric_pairs:fullJoins,
    head,nines,tail:tailPass,first_rows:rows.slice(0,6).map(x=>x.slice(0,4)),
    widths:rows.map(x=>x.length),final_state:entry.state};
}
