/* Direct fixed-word verifier. No transition-state census, Lean execution,
   provider access, or accepted-proof replay. All arithmetic uses BigInt. */
function verifyGrowingSixControl(data, source, fieldTypes) {
  const check=(ok,msg)=>{if(!ok)throw new Error(msg);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const digits=n=>n.toString().split("").reverse().map(Number);
  const value=a=>a.reduce((z,x,i)=>z+BigInt(x)*10n**BigInt(i),0n);
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const pair=d=>d.map((x,i)=>x+d[d.length-1-i]);
  const rowInfo=q=>{
    const carry=[0], output=[];
    for(const x of q){const z=x+carry[carry.length-1];output.push(z%10);carry.push(Math.floor(z/10));}
    const terminal=carry[carry.length-1], nextDigits=terminal?output.concat(terminal):output;
    return {carry,output,terminal,nextWidth:nextDigits.length,nextDigits,nextColumns:pair(nextDigits)};
  };
  const nums=data.numbers.map(BigInt);
  check(nums.length===12,"twelve fixed numerals");
  const ds=nums.map(digits), rows=ds.map(pair), infos=rows.map(rowInfo);
  const widths=ds.map(d=>d.length), clocks=infos.slice(0,11).map(x=>x.terminal);
  check(same(ds,data.digits),"literal canonical digits");
  check(same(rows,data.rows),"literal paired rows");
  check(same(widths,data.widths),"literal widths");
  check(same(clocks,data.clocks),"literal clocks");
  const canonical=ds.map((d,t)=>d.length>0&&d[d.length-1]>0&&d.every(x=>x>=0&&x<=9)&&value(d)===nums[t]);
  const admissible=rows.map(q=>q.length>0&&q[0]>0&&q.every((x,i)=>x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0)));
  const numeric=nums.slice(0,11).map((n,t)=>n+reverse(n)===nums[t+1]);
  const physical=infos.slice(0,11).map((inf,t)=>inf.terminal===data.clocks[t]&&inf.nextWidth===widths[t+1]&&same(inf.nextColumns,rows[t+1])&&same(inf.nextDigits,ds[t+1]));
  const numMod=nums.map(n=>n%11n===0n&&n%3n!==0n);
  const rowMod=rows.map(q=>value(q)%11n===0n&&value(q)%3n!==0n);
  const values=rows.slice(0,11).map((q,t)=>value(q)===nums[t+1]);
  let orbit=nums[0];const orbitOK=[];
  for(let t=0;t<12;t++){orbitOK.push(orbit===nums[t]);orbit+=reverse(orbit);}
  const F=[];
  const add=(b)=>F.push(Boolean(b));
  add(canonical.every(Boolean));add(same(rows,data.rows));add(admissible.every(Boolean));
  add(physical.every(Boolean));add(numeric.every(Boolean));add(orbitOK.every(Boolean));
  add(numMod.every(Boolean));add(rowMod.every(Boolean));add(values.every(Boolean));
  add(same(widths,[55,56,56,57,57,58,58,59,60,60,60,60]));
  add(same(clocks,[1,0,1,0,1,0,1,1,0,0,0]));
  add(nums.every((n,t)=>n.toString()===data.numbers[t]));
  add(nums[0]===8312356002458342003554242393921323543002327432005421138n);
  for(let t=0;t<5;t++){add(infos[t].terminal===data.clocks[t]);add(infos[t].nextWidth===widths[t+1]);add(same(infos[t].nextColumns,rows[t+1]));}
  add(infos[5].terminal===0);add(infos[5].nextWidth===58);
  for(let i=0;i<4;i++)add(rows[5][i]===[4,9,15,9][i]);
  for(let i=1;i<=4;i++)add(infos[5].carry[i]===[0,0,1,1][i-1]);
  for(let i=0;i<4;i++)add(infos[5].carry[57-i]===[1,1,0,0][i]);
  const heads=[[16,6,2,3],[7,13,8,5],[15,6,17,10],[6,12,14,9],[13,5,9,9]];
  for(let t=0;t<5;t++)for(let i=0;i<4;i++)add(rows[t][i]===heads[t][i]);
  for(let t=6;t<=10;t++){add(infos[t].terminal===[1,1,0,0,0][t-6]);add(infos[t].nextWidth===[59,60,60,60,60][t-6]);}
  add(rows[6][0]===9);add(rows[6][1]===9);add(rows[6][2]===10);
  add(rows[6].slice(3,22).every(x=>x===9));
  for(let i=0;i<7;i++)add(rows[6][22+i]===[4,17,16,5,9,13,2][i]);
  add(rows[8][23]===8);add(rows[8][24]===9);
  add(rows[8].slice(24,29).every(x=>x===9));add(rows[8][29]===10);
  add(rows[9][29]===1);add(rows[10][29]===3);add(rows[11][29]===7);
  add(rows[11].every(x=>x<=9));
  for(let t=5;t<=10;t++)add(same(infos[t].nextColumns,rows[t+1]));
  add(14<=22);add(58===2*29);add(29===22+7);add(58===2*22+14);
  add(infos[8].terminal===0&&infos[9].terminal===0&&infos[10].terminal===0&&rows[11].every(x=>x<=9)&&rows[8][23]===8&&rows[8][24]===9&&rows[8].slice(24,29).every(x=>x===9)&&rows[8][29]===10);
  check(F.length===102,"exact102 field evaluations");
  check(fieldTypes.length===102,"exact102 API field types");
  check(F.every(Boolean),"all102 actual field predicates");
  const block=(a,b)=>source.slice(source.indexOf(a),source.indexOf(b,source.indexOf(a)+a.length));
  const arrs=s=>Array.from(s.matchAll(/\| (\d+) => \(#\[([^\]]*)\] : Array Nat\)\.getD i 0/g),m=>({i:Number(m[1]),v:m[2].split(",").map(x=>Number(x.trim()))}));
  const literalRows=arrs(block("def controlRow","def controlWidth"));
  const literalDigits=arrs(block("def controlDigit","def controlNumber"));
  check(literalRows.length===12&&literalRows.every((a,t)=>a.i===t&&same(a.v,rows[t])),"all source row arrays");
  check(literalDigits.length===12&&literalDigits.every((a,t)=>a.i===t&&same(a.v,ds[t])),"all source digit arrays");
  const literalNumbers=Array.from(block("def controlNumber","private theorem checked_digit_cells").matchAll(/\| (\d+) => (\d+)/g),m=>({i:Number(m[1]),n:m[2]}));
  check(literalNumbers.length===12&&literalNumbers.every((a,t)=>a.i===t&&a.n===data.numbers[t]),"all source numeral literals");
  const parseSeq=s=>s.match(/#\[([^\]]*)\]/)[1].split(",").map(x=>Number(x.trim()));
  check(same(parseSeq(block("def controlWidth","def controlClock")),widths),"source width array");
  check(same(parseSeq(block("def controlClock","def controlDigit")),clocks),"source clock array");
  return {
    schema:"p196-six-row-growing-control-direct-verification-v1",
    status:"DIRECT_FIXED_ARITHMETIC_PASS_NATIVE_PENDING",
    rows:rows.map((q,t)=>({t,width:widths[t],number:nums[t].toString(),mod11:Number(nums[t]%11n),mod9:Number(nums[t]%9n),pair_value:value(q).toString(),pair_mod11:Number(value(q)%11n),pair_mod9:Number(value(q)%9n),canonical:canonical[t],admissible:admissible[t],carry:infos[t].carry,terminal:infos[t].terminal,physical_to_next:t<11?physical[t]:null,numeric_to_next:t<11?numeric[t]:null})),
    counts:{canonical:12,paired_cells:rows.reduce((z,q)=>z+q.length,0),numeric_edges:11,physical_edges:11,finite_join_cells:widths.slice(1).reduce((z,x)=>z+x,0),source_arrays:26,source_numerals:12,field_evaluations:F.length},
    ordered_fields:F.map((passed,i)=>({position:i+1,type:fieldTypes[i],passed})),
    all_passed:F.every(Boolean),
    j:22,v:29,scope:"Arbitrary canonical seed only; no196 occurrence or first-hit assertion. This direct fixed-word verifier does not execute the transition census or Lean."
  };
}
