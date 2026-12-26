
// Direct fixed-number verifier for the full116-field ordinary Lean control.
// No state graph, inverse search, Lean process or provider access is used.
function verifyEightRowControl(data,source,fieldTypes){
 const check=(ok,label)=>{if(!ok)throw Error(label);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const val=a=>a.reduce((z,x,i)=>z+BigInt(x)*10n**BigInt(i),0n);
 const digs=n=>n.toString().split("").reverse().map(Number);
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 const pair=d=>d.map((x,i)=>x+d[d.length-1-i]);
 const info=(q,L=q.length)=>{const c=[0],o=[];for(let i=0;i<L;i++){const z=(q[i]||0)+c[c.length-1];o.push(z%10);c.push(Math.floor(z/10));}
  const terminal=c[L],nd=terminal?o.concat(terminal):o;return {carry:c,output:o,terminal,nextWidth:nd.length,nextDigits:nd,nextColumns:pair(nd)};};
 const nums=data.numbers.map(BigInt);check(nums.length===14,"fourteen numbers");
 const ds=nums.map(digs),rows=ds.map(pair),widths=ds.map(d=>d.length),infos=rows.map(q=>info(q));
 const clocks=infos.slice(0,13).map(z=>z.terminal);
 check(same(ds,data.digits)&&same(rows,data.rows)&&same(widths,data.widths)&&same(clocks,data.clocks),"saved literal data");
 function block(name){const a=source.indexOf("def "+name+" ");check(a>=0,"definition "+name);
  const r=source.slice(a),m=/\n(?:def |private theorem )/.exec(r.slice(1));return m?r.slice(0,m.index+1):r;}
 function table(name){const b=block(name),got=[];for(const m of b.matchAll(/^\s+\| (\d+) => \(#\[([0-9, ]*)\] : Array Nat\)\.getD i 0/gm))got[Number(m[1])]=m[2].split(",").filter(x=>x.trim()).map(Number);return got;}
 check(same(table("controlRow"),rows),"source paired-row literals");
 check(same(table("controlDigit"),ds),"source digit literals");
 function vector(name){const m=/#\[([0-9, ]*)\]/.exec(block(name));check(!!m,name+" vector");return m[1].split(",").map(Number);}
 check(same(vector("controlWidth"),widths),"source widths");check(same(vector("controlClock"),clocks),"source clocks");
 const literalNums=[...block("controlNumber").matchAll(/^\s+\| (\d+) => (\d+)$/gm)].map(m=>({i:Number(m[1]),n:m[2]}));
 check(literalNums.length===14&&literalNums.every((x,i)=>x.i===i&&x.n===String(nums[i])),"source numeral literals");
 const canonical=ds.map((d,t)=>d.length>0&&d[d.length-1]>0&&d.every(x=>x>=0&&x<=9)&&val(d)===nums[t]);
 const admissible=rows.map(q=>q.length>0&&q[0]>0&&q.every((x,i)=>x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0)));
 const physical=infos.slice(0,13).map((z,t)=>z.nextWidth===widths[t+1]&&z.terminal===clocks[t]&&same(z.nextDigits,ds[t+1])&&same(z.nextColumns,rows[t+1]));
 const numeric=nums.slice(0,13).map((n,t)=>n+rev(n)===nums[t+1]);
 const values=rows.slice(0,13).map((q,t)=>val(q)===nums[t+1]);
 let n=nums[0];const reached=[];for(let t=0;t<14;t++){reached.push(n===nums[t]);n+=rev(n);}
 const rowNames=["u","t","s","r","q","a","b","p"],functions={};
 rowNames.forEach((n,t)=>functions[n]=rows[t]);
 for(const [name,prev,L] of [["T","p",62],["g","T",62],["e","g",63],["h","e",64],["k","h",64],["m","k",64]])functions[name]=info(functions[prev],L).nextColumns;
 const fvalue=(name,i)=>functions[name][i]||0;
 const natExpr=s=>s.split("+").reduce((a,x)=>a+x.trim().split("*").reduce((b,y)=>b*Number(y.trim()),1),0);
 const evaluations=[];
 for(let ordinal=0;ordinal<fieldTypes.length;ordinal++){
  const original=fieldTypes[ordinal],t=original.replace(/\s+/g," ").trim();let ok,kind,m;
  if(t.startsWith("(∀ t, t < 14 → Canonical")){ok=canonical.every(Boolean);kind="all canonical";}
  else if(t.startsWith("(∀ t, t < 14 → ∀ i,")){ok=same(rows,data.rows);kind="all finite paired aliases";}
  else if(t.startsWith("(∀ t, t < 14 → Admissible")){ok=admissible.every(Boolean);kind="all admissible";}
  else if(t.startsWith("(∀ t, t < 13 → carry")){ok=physical.every(Boolean);kind="all thirteen complete physical edges";}
  else if(t.startsWith("(∀ t, t < 13 → step")){ok=numeric.every(Boolean);kind="all thirteen numeric steps";}
  else if(t.startsWith("(∀ t, t < 14 → orbit")){ok=reached.every(Boolean);kind="finite orbit from explicit seed";}
  else if(t.startsWith("(∀ t, t < 14 → controlNumber")){ok=nums.every(n=>n%11n===0n&&n%3n!==0n);kind="all numeral moduli";}
  else if(t.startsWith("(∀ t, t < 14 → DecimalDigits.value")){ok=rows.every(q=>val(q)%11n===0n&&val(q)%3n!==0n);kind="all paired-value moduli";}
  else if(t.startsWith("(∀ t, t < 13 → DecimalDigits.value")){ok=values.every(Boolean);kind="actual value clocks";}
  else if((m=/^\(List\.range (\d+)\)\.map (controlWidth|controlClock|controlNumber) = \[([0-9, ]*)\]$/.exec(t))){
   const expected=m[3].split(",").map(x=>x.trim()),actual=m[2]==="controlWidth"?widths.map(String):m[2]==="controlClock"?clocks.map(String):nums.map(String);
   ok=Number(m[1])===actual.length&&same(expected,actual);kind="complete literal sequence";
  }else if((m=/^controlNumber (\d+) = (\d+)$/.exec(t))){ok=nums[Number(m[1])]===BigInt(m[2]);kind="literal seed";}
  else if((m=/^carry ([A-Za-z]+) (\d+) = (\d+)$/.exec(t))){ok=info(functions[m[1]],Number(m[2])).terminal===Number(m[3]);kind="actual carry";}
  else if((m=/^nextWidth ([A-Za-z]+) (\d+) = (\d+)$/.exec(t))){ok=info(functions[m[1]],Number(m[2])).nextWidth===Number(m[3]);kind="actual width";}
  else if((m=/^\(∀ i, i < (\d+) → nextColumns ([A-Za-z]+) (\d+) i = ([A-Za-z]+) i\)$/.exec(t))){
   const to=info(functions[m[2]],Number(m[3])).nextColumns;ok=Array.from({length:Number(m[1])},(_,i)=>(to[i]||0)===fvalue(m[4],i)).every(Boolean);kind="complete named finite join";
  }else if((m=/^([A-Za-z]+) (\d+) = (\d+)$/.exec(t))){ok=fvalue(m[1],Number(m[2]))===Number(m[3]);kind="actual coefficient";}
  else if((m=/^\(∀ i, (\d+) ≤ i → i < (\d+) → ([A-Za-z]+) i = (\d+)\)$/.exec(t))){
   ok=Array.from({length:Number(m[2])-Number(m[1])},(_,z)=>fvalue(m[3],Number(m[1])+z)===Number(m[4])).every(Boolean);kind="whole bounded strip";
  }else if((m=/^\(∀ i, i < (\d+) → ([A-Za-z]+) i ≤ (\d+)\)$/.exec(t))){
   ok=Array.from({length:Number(m[1])},(_,i)=>fvalue(m[2],i)<=Number(m[3])).every(Boolean);kind="whole final-small word";
  }else if((m=/^\(∀ i, i < (\d+) → ([A-Za-z]+) i = controlRow (\d+) i\)$/.exec(t))){
   ok=Array.from({length:Number(m[1])},(_,i)=>fvalue(m[2],i)===(rows[Number(m[3])][i]||0)).every(Boolean);kind="actual/literal finite alias";
  }else if((m=/^\((\d+) : Nat\) (≤|=) ([0-9*+ ]+)$/.exec(t))){
   ok=m[2]==="≤"?Number(m[1])<=natExpr(m[3]):Number(m[1])===natExpr(m[3]);kind="exact geometry";
  }else if(t.startsWith("(let X := nextWidth T 62")){
   const X=info(functions.T,62).nextWidth,E=info(functions.g,X).nextColumns,N=info(functions.g,X).nextWidth;
   const H=info(E,N),K=info(H.nextColumns,N),M=info(K.nextColumns,N);
   ok=H.terminal===0&&K.terminal===0&&M.terminal===0&&M.nextColumns.slice(0,N).every(x=>x<=9)&&E[25]===8&&E[26]===9&&E.slice(26,31).every(x=>x===9)&&E[31]===10;kind="complete original F8/exit10 functional form";
  }else throw Error("uninterpreted field "+(ordinal+1)+": "+t);
  check(ok,"false field "+(ordinal+1)+": "+t);evaluations.push({ordinal:ordinal+1,type:original,interpretation:kind,value:true});
 }
 check(evaluations.length===116,"full116 fields");
 return {schema:"p196-eight-row-control-direct-check-v1",status:"DIRECT_ARITHMETIC_PASS_NATIVE_PENDING",canonical,admissible,physical,numeric,values,reached,
  exact_source_literals:true,numeral_mod11:nums.map(n=>Number(n%11n)),numeral_mod9:nums.map(n=>Number(n%9n)),
  paired_value_mod11:rows.map(q=>Number(val(q)%11n)),paired_value_mod9:rows.map(q=>Number(val(q)%9n)),
  widths,clocks,paired_cell_count:widths.reduce((a,b)=>a+b,0),finite_join_cell_count:widths.slice(1).reduce((a,b)=>a+b,0),evaluations,
  no_search:true,no_native:true,no_actual196_occurrence:true};
}
