function verifyResidualControl(source, api) {
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const section = (name) => {
    const start=source.indexOf("def "+name+" ");
    if(start<0) throw new Error("missing definition "+name);
    const rest=source.slice(start);
    const end=rest.slice(1).search(/\n(?:private )?(?:def|theorem) /);
    return end<0?rest:rest.slice(0,end+1);
  };
  const arrays = name => [...section(name).matchAll(/\| (\d+) => \(#\[([^\]]*)\] : Array Nat\)/g)]
    .map((m,i)=>{ if(Number(m[1])!==i)throw new Error("row order"); return m[2].split(",").map(x=>Number(x.trim())); });
  const flat = name => section(name).match(/#\[([^\]]*)\]/)[1].split(",").map(x=>Number(x.trim()));
  const rows=arrays("controlRow"), digits=arrays("controlDigit");
  const widths=flat("controlWidth"), clocks=flat("controlClock");
  const numbers=[...section("controlNumber").matchAll(/\| (\d+) => (\d+)\n/g)].map((m,i)=>{if(Number(m[1])!==i)throw new Error("number order");return m[2];});
  if(rows.length!==10||digits.length!==10||numbers.length!==10||widths.length!==10||clocks.length!==9)throw new Error("fixture dimensions");
  const value=a=>a.reduce((sum,x,i)=>sum+BigInt(x)*10n**BigInt(i),0n);
  const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
  const canonDigits=n=>n.toString().split("").reverse().map(Number);
  const pair=a=>a.map((x,i)=>x+a[a.length-1-i]);
  const transition=a=>{
    const carry=[0], out=[];
    for(const x of a){out.push((x+carry.at(-1))%10);carry.push(Math.floor((x+carry.at(-1))/10));}
    const terminal=carry.at(-1), nextDigits=terminal===0?out:out.concat(terminal);
    return{carry,clock:terminal,width:nextDigits.length,digits:nextDigits,columns:pair(nextDigits)};
  };
  const edges=rows.map(transition);
  let n=BigInt(numbers[0]); const orbit=[];
  for(let t=0;t<10;t++){orbit.push(n.toString());n+=reverse(n);}
  const canonical=rows.map((r,t)=>widths[t]>0&&digits[t].length===widths[t]&&digits[t].at(-1)>0&&digits[t].every(x=>Number.isInteger(x)&&x>=0&&x<=9)&&value(digits[t]).toString()===numbers[t]);
  const represented=rows.map((r,t)=>r.length===widths[t]&&eq(pair(digits[t]),r));
  const admissible=rows.map((r,t)=>widths[t]>0&&r[0]>0&&r.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===r[r.length-1-i]&&(i!==r.length-1-i||x%2===0)));
  const numeric=edges.slice(0,9).map((e,t)=>BigInt(numbers[t])+reverse(BigInt(numbers[t]))===BigInt(numbers[t+1]));
  const physical=edges.slice(0,9).map((e,t)=>e.clock===clocks[t]&&e.width===widths[t+1]&&eq(e.columns,rows[t+1])&&eq(e.digits,digits[t+1]));
  const pairValues=rows.slice(0,9).map((r,t)=>value(r).toString()===numbers[t+1]);
  const moduli=numbers.map(x=>({mod11:Number(BigInt(x)%11n),mod3:Number(BigInt(x)%3n),mod9:Number(BigInt(x)%9n),mod99:Number(BigInt(x)%99n)}));
  const q=rows[0],a=rows[1],b=rows[2],p=rows[3];
  const T=transition(p).columns,g=transition(T).columns,e=transition(g).columns,h=transition(e).columns,k=transition(h).columns,m=transition(k).columns;
  const named={q,a,b,p,T,g,e,h,k,m};
  const nd=Object.fromEntries(Object.entries(named).map(([n,r])=>[n,transition(r)]));
  const arr=api.complete_public_type.slice(api.complete_public_type.indexOf("    (∀ t"));
  const fields=[]; let start=0,depth=0;
  for(let i=0;i<arr.length;i++){
    if("([{".includes(arr[i]))depth++;
    else if(")]}".includes(arr[i]))depth--;
    else if(arr[i]==="∧"&&depth===0){fields.push(arr.slice(start,i).trim());start=i+1;}
    if(depth<0)throw new Error("unbalanced public type");
  }
  fields.push(arr.slice(start).trim());
  const seed=fields[11].match(/= (\d+)$/)[1];
  const fullList=fields[10].slice(fields[10].indexOf("[")+1,fields[10].lastIndexOf("]")).split(",").map(x=>x.trim());
  const bools=[
    canonical.every(Boolean),represented.every(Boolean),admissible.every(Boolean),physical.every(Boolean),numeric.every(Boolean),eq(orbit,numbers),
    moduli.every(x=>x.mod11===0&&x.mod3!==0),pairValues.every(Boolean),
    eq(widths,[47,47,47,48,48,49,50,50,50,50]),eq(clocks,[0,0,1,0,1,1,0,0,0]),eq(numbers,fullList),numbers[0]===seed,
    nd.q.clock===0,nd.q.width===47,eq(nd.q.columns,a),
    nd.a.clock===0,nd.a.width===47,eq(nd.a.columns,b),
    nd.b.clock===1,nd.b.width===48,eq(nd.b.columns,p),
    nd.p.clock===0,nd.p.width===48,
    p[0]===4,p[1]===9,p[2]===15,p[3]===9,
    nd.p.carry[1]===0,nd.p.carry[2]===0,nd.p.carry[3]===1,nd.p.carry[4]===1,
    nd.p.carry[47]===1,nd.p.carry[46]===1,nd.p.carry[45]===0,nd.p.carry[44]===0,
    q[0]===3,q[1]===6,q[2]===7,q[3]===2,
    a[0]===6,a[1]===12,a[2]===14,a[3]===4,
    b[0]===13,b[1]===5,b[2]===9,b[3]===9,
    nd.T.clock===1,nd.T.width===49,nd.g.clock===1,nd.g.width===50,
    nd.e.clock===0,nd.e.width===50,nd.h.clock===0,nd.h.width===50,nd.k.clock===0,nd.k.width===50,
    T[0]===9,T[1]===9,T[2]===10,T.slice(3,17).every(x=>x===9),
    ...[4,17,16,5,9,13,2].map((x,i)=>T[17+i]===x),
    e[18]===8,e[19]===9,e.slice(19,24).every(x=>x===9),e[24]===10,
    h[24]===1,k[24]===3,m[24]===7,m.every(x=>x<=9),
    eq(T,rows[4]),eq(g,rows[5]),eq(e,rows[6]),eq(h,rows[7]),eq(k,rows[8]),eq(m,rows[9]),
    47<=48,14<=17,48===2*24,24===17+7,48===2*17+14,
    nd.T.width===49&&nd.g.width===50&&nd.e.clock===0&&nd.h.clock===0&&nd.k.clock===0&&m.every(x=>x<=9)&&e[18]===8&&e[19]===9&&e.slice(19,24).every(x=>x===9)&&e[24]===10
  ];
  if(fields.length!==88||bools.length!==88)throw new Error("field vector dimension");
  if(!bools.every(Boolean))throw new Error("false field "+bools.map((x,i)=>!x?i+1:null).filter(Boolean));
  return{rows,digits,widths,clocks,numbers,edges,orbit,canonical,represented,admissible,numeric,physical,pairValues,moduli,
    field_evaluations:fields.map((type,i)=>({number:i+1,type,pass:bools[i]})),
    total_canonical_columns:widths.reduce((a,b)=>a+b,0),
    total_join_columns:widths.slice(1).reduce((a,b)=>a+b,0),
    named_heads:Object.fromEntries(Object.entries(named).map(([n,r])=>[n,r.slice(0,4)])),
    current_cuts:[1,2,3,4,47,46,45,44].map(i=>({i,carry:nd.p.carry[i]})),
    actual196_boundary:{source_row:1,a3:a[3],output_head:nd.a.columns.slice(0,4),accepted_required_a3:9,contradiction_if_actual196:a[3]!==9}
  };
}
