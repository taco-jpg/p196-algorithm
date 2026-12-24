let n=196n; const states=[],digits=[],pairRows=[],carries=[];
for(let t=0;t<=222;t++){const s=n.toString(),d=[...s].reverse().map(Number);states.push(s);digits.push(d);pairRows.push(d.map((x,i)=>x+d[d.length-1-i]));if(t<222){const next=n+BigInt([...s].reverse().join(""));carries.push(next.toString().length>s.length?1:0);n=next;}}
const result={ordinary_seed:196,start_time:215,target_time:218,end_time:222,states:states.slice(215,223),digits:digits.slice(215,223),pair_rows:pairRows.slice(215,223),terminal_carries:carries.slice(215,222),palindromes:states.slice(215,223).map(s=>s===[...s].reverse().join(""))};
if(result.terminal_carries.join("")!=="0101000"||result.pair_rows[3].slice(0,4).join(",")!=="11,9,7,1"||result.palindromes.some(Boolean))throw Error("Exact196 occurrence validation failed");
console.log(JSON.stringify(result,null,2));
