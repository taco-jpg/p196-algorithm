"use strict";
/* Independent fixed-word verifier. Literal Lean source is parsed first.
Only fourteen fixed numerals and thirteen forward edges are evaluated.
No inverse search, graph census, Lean/native process, or accepted-proof replay. */
function verifyEightRowControl(source, data, api) {
  const assert=(p,m)=>{if(!p)throw new Error(m);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const compact=s=>s.replace(/\s+/g," ").trim();
  const range=n=>Array.from({length:n},(_,i)=>i);
  const all=(n,p)=>range(n).every(p);
  function section(name){
    const start=source.indexOf("def "+name+" ");assert(start>=0,"Missing "+name);
    const tail=source.slice(start),end=tail.slice(1).search(/\n(?:def|private theorem|theorem) /);
    return end<0?tail:tail.slice(0,end+1);
  }
  function matrix(name){
    const s=section(name),out=[];
    for(const m of s.matchAll(/\|\s+(\d+)\s+=>\s+\(#\[([0-9,\s]+)\]/g)){
      assert(+m[1]===out.length,"Nonconsecutive "+name);
      out.push(m[2].split(",").map(x=>+x.trim()));
    }
    assert(/\|\s+_\s+=>\s+0/.test(s),"No zero default "+name);return out;
  }
  function array(name){
    const m=section(name).match(/#\[([0-9,\s]+)\]/);assert(m,"Missing array "+name);
    return m[1].split(",").map(x=>+x.trim());
  }
  const rows=matrix("controlRow"),digits=matrix("controlDigit");
  const widths=array("controlWidth"),clocks=array("controlClock"),numbers=[];
  for(const m of section("controlNumber").matchAll(/\|\s+(\d+)\s+=>\s+(\d+)/g)){
    assert(+m[1]===numbers.length,"Nonconsecutive numeral");numbers.push(BigInt(m[2]));
  }
  assert(rows.length===14&&digits.length===14&&numbers.length===14&&widths.length===14&&clocks.length===13,"Wrong domains");
  const asDigits=n=>{const out=[];do{out.push(Number(n%10n));n/=10n;}while(n>0n);return out;};
  const value=xs=>xs.reduceRight((n,x)=>n*10n+BigInt(x),0n);
  const reverse=n=>{let r=0n;while(n>0n){r=r*10n+n%10n;n/=10n;}return r;};
  const pair=ds=>ds.map((x,i)=>x+ds[ds.length-1-i]);
  function normalize(xs,L=xs.length){
    assert(L<=xs.length,"Finite input too short");
    let c=0;const carries=[0],normalized=[];
    for(let i=0;i<L;i++){const n=xs[i]+c;normalized.push(n%10);c=Math.floor(n/10);carries.push(c);}
    const terminal=c;if(c!==0)normalized.push(c);
    return{carries,terminal,width:normalized.length,normalized,next:pair(normalized)};
  }
  const directDigits=numbers.map(asDigits),normalizations=rows.map((r,i)=>normalize(r,widths[i])),rowValues=rows.map(value);
  const physical=range(13).map(t=>({t,clock:normalizations[t].terminal,width:normalizations[t].width,
    cells:normalizations[t].next.length,exact:eq(normalizations[t].next,rows[t+1])}));
  const numeric=range(13).map(t=>({t,current:String(numbers[t]),reverse:String(reverse(numbers[t])),
    next:String(numbers[t]+reverse(numbers[t])),exact:numbers[t]+reverse(numbers[t])===numbers[t+1]}));
  const canonical=all(14,t=>widths[t]>0&&digits[t].length===widths[t]&&digits[t].every(x=>0<=x&&x<=9)&&
    digits[t][widths[t]-1]>0&&value(digits[t])===numbers[t]&&eq(directDigits[t],digits[t]));
  const represented=all(14,t=>eq(pair(digits[t]),rows[t]));
  const admissible=all(14,t=>rows[t].length===widths[t]&&widths[t]>0&&rows[t][0]>0&&
    rows[t].every((x,i)=>0<=x&&x<=18&&x===rows[t][widths[t]-1-i])&&
    (widths[t]%2===0||rows[t][Math.floor(widths[t]/2)]%2===0));
  assert(canonical&&represented&&admissible,"Canonical/representation/admissibility failure");
  assert(physical.every(x=>x.exact)&&numeric.every(x=>x.exact),"Full edge failure");
  assert(eq(widths,data.widths)&&eq(clocks,data.clocks)&&eq(numbers.map(String),data.numbers)&&
    eq(rows,data.rows)&&eq(digits,data.digits),"Saved fixed-data mismatch");
  assert(eq(clocks,normalizations.slice(0,13).map(x=>x.terminal)),"Clock mismatch");
  const directMod11=numbers.map(n=>Number(n%11n)),directMod9=numbers.map(n=>Number(n%9n));
  assert(eq(directMod11,data.mod11)&&eq(directMod9,data.mod9),"Saved residue mismatch");
  assert(data.j===24&&data.v===31,"Geometry mismatch");
  assert(Object.values(data.checks).every(x=>x===true),"Author data records failure");
  const names=["u","t","s","r","q","a","b","p","T","g","e","h","k","m"],aliases={};
  for(let i=0;i<8;i++)aliases[names[i]]=rows[i];
  for(let i=8;i<14;i++){
    aliases[names[i]]=normalize(aliases[names[i-1]],widths[i-1]).next;
    assert(eq(aliases[names[i]],rows[i]),"Derived alias mismatch "+names[i]);
  }
  const carry=(name,cut)=>normalize(aliases[name],cut).terminal;
  const nextWidth=(name,L)=>normalize(aliases[name],L).width;
  const next=(name,L)=>normalize(aliases[name],L).next;
  const endpoint="eight_row_growing_residual_history_control";
  const start=source.indexOf("theorem "+endpoint+" :"),end=source.indexOf(" := by",start);
  assert(start>=0&&end>start,"Missing closed endpoint");
  const header=source.slice(start,end);
  assert(header===api.endpoint.full_type,"Full API mismatch");
  assert(api.endpoint.explicit_arguments===0&&api.endpoint.top_level_conjuncts===116,"Wrong counts");
  const fs=header.slice(header.indexOf("    (∀ t")).trim(),fields=[];
  let depth=0,begin=0;
  for(let i=0;i<fs.length;i++){
    if("([{".includes(fs[i]))depth++;else if(")]}".includes(fs[i]))depth--;
    else if(fs[i]==="∧"&&depth===0){fields.push(fs.slice(begin,i).trim());begin=i+1;}
    assert(depth>=0,"Unbalanced type");
  }
  fields.push(fs.slice(begin).trim());assert(depth===0&&fields.length===116,"Field parsing");
  const fin=source.lastIndexOf("  exact ⟨");
  const proofTail=source.slice(fin+"  exact ⟨".length,source.indexOf("\n\n#print",fin)).trim();
  assert(proofTail.endsWith("⟩"),"Missing constructor");
  const body=proofTail.slice(0,-1),bindings=[];depth=0;begin=0;
  for(let i=0;i<body.length;i++){
    if("([{⟨".includes(body[i]))depth++;else if(")]}⟩".includes(body[i]))depth--;
    else if(body[i]===","&&depth===0){bindings.push(body.slice(begin,i).trim());begin=i+1;}
    assert(depth>=0,"Unbalanced constructor");
  }
  bindings.push(body.slice(begin).trim());assert(depth===0&&bindings.length===116,"Constructor parsing");
  assert(fields.every((x,i)=>x===api.fields[i].type&&bindings[i]===api.fields[i].proof_binding),"API field/constructor mismatch");
  const generic=[
    canonical,represented,admissible,
    physical.every((x,t)=>x.exact&&x.clock===clocks[t]&&x.width===widths[t+1]),
    numeric.every(x=>x.exact),
    (()=>{let n=numbers[0];for(let t=0;t<14;t++){if(n!==numbers[t])return false;if(t<13)n+=reverse(n);}return true;})(),
    numbers.every(n=>n%11n===0n&&n%3n!==0n),rowValues.every(n=>n%11n===0n&&n%3n!==0n),
    all(13,t=>rowValues[t]===numbers[t+1])
  ];
  const fieldsResult=fields.map((field,index)=>{
    const ordinal=index+1,f=compact(field);let method,result,m;
    if(ordinal<=9){
      method=["canonical digits/value","all paired cells","finite admissibility","all physical edges",
        "all reverse-add steps","finite forward orbit","numeral moduli","pair-value moduli","pair value to next numeral"][index];
      result=generic[index];
    }else if((m=f.match(/^\(List\.range (14|13)\)\.map (controlWidth|controlClock|controlNumber) = \[([0-9,\s]+)\]$/))){
      const expected=m[3].split(",").map(x=>x.trim());
      const actual=m[2]==="controlWidth"?widths.map(String):m[2]==="controlClock"?clocks.map(String):numbers.map(String);
      result=actual.length===+m[1]&&eq(actual,expected);method="exact finite sequence";
    }else if((m=f.match(/^controlNumber (\d+) = (\d+)$/))){
      result=numbers[+m[1]]===BigInt(m[2]);method="seed literal";
    }else if((m=f.match(/^carry ([A-Za-z]+) (\d+) = (\d+)$/))){
      assert(aliases[m[1]],"Unknown carry row");result=carry(m[1],+m[2])===+m[3];method="actual carry recurrence";
    }else if((m=f.match(/^nextWidth ([A-Za-z]+) (\d+) = (\d+)$/))){
      assert(aliases[m[1]],"Unknown width row");result=nextWidth(m[1],+m[2])===+m[3];method="actual normalized width";
    }else if((m=f.match(/^\(∀ i, i < (\d+) → nextColumns ([A-Za-z]+) (\d+) i = ([A-Za-z]+) i\)$/))){
      const out=next(m[2],+m[3]);assert(aliases[m[4]],"Unknown join target");
      result=out.length===+m[1]&&all(+m[1],i=>out[i]===aliases[m[4]][i]);method="complete SAME finite join";
    }else if((m=f.match(/^([A-Za-z]+) (\d+) = (\d+)$/))){
      assert(aliases[m[1]],"Unknown coefficient row");result=aliases[m[1]][+m[2]]===+m[3];method="derived actual coefficient";
    }else if((m=f.match(/^\(∀ i, (\d+) ≤ i → i < (\d+) → ([A-Za-z]+) i = (\d+)\)$/))){
      result=range(+m[2]).filter(i=>i>=+m[1]).every(i=>aliases[m[3]][i]===+m[4]);method="every collar cell";
    }else if((m=f.match(/^\(∀ i, i < (\d+) → ([A-Za-z]+) i ≤ (\d+)\)$/))){
      result=all(+m[1],i=>aliases[m[2]][i]<=+m[3]);method="full small-coefficient successor";
    }else if((m=f.match(/^\(∀ i, i < (\d+) → ([A-Za-z]+) i = controlRow (\d+) i\)$/))){
      result=aliases[m[2]].length===+m[1]&&all(+m[1],i=>aliases[m[2]][i]===rows[+m[3]][i]);method="actual nested successor to literal row";
    }else if(f==="(14 : Nat) ≤ 24"){result=14<=24;method="lower bound";}
    else if(f==="(62 : Nat) = 2*31"){result=62===2*31;method="even width";}
    else if(f==="(31 : Nat) = 24+7"){result=31===24+7;method="minimum gap";}
    else if(f==="(62 : Nat) = 2*24+14"){result=62===2*24+14;method="doubled geometry";}
    else if(ordinal===116){
      const expected=compact("(let X := nextWidth T 62\nlet E := nextColumns g X\nlet N := nextWidth g X\n"+
        "carry E N = 0 ∧ carry (nextColumns E N) N = 0 ∧ carry (nextColumns (nextColumns E N) N) N = 0 ∧ "+
        "(∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧ "+
        "E (24+1) = 8 ∧ E (24+2) = 9 ∧ (∀ i, 24+2 ≤ i → i < 31 → E i = 9) ∧ E 31 = 10)");
      assert(f===expected,"Changed complete F8 type");
      const X=nextWidth("T",62),gn=normalize(aliases.g,X),E=gn.next,N=gn.width;
      const en=normalize(E,N),hn=normalize(en.next,N),kn=normalize(hn.next,N);
      result=X===63&&N===64&&en.terminal===0&&hn.terminal===0&&kn.terminal===0&&
        kn.next.length===N&&kn.next.every(x=>x<=9)&&E[25]===8&&E[26]===9&&
        range(31).filter(i=>i>=26).every(i=>E[i]===9)&&E[31]===10;
      method="direct nested F8, three clocks, final-small, first collar exit";
    }else throw new Error("Unhandled public field "+ordinal+": "+f);
    assert(result===true,"Field failure "+ordinal+": "+f);
    return{ordinal,type:field,proof_binding:bindings[index],method,pass:result};
  });
  return{
    schema:"p196-eight-row-independent-fixed-data-review-v1",status:"PASS_SOURCE_AND_FIXED_ARITHMETIC_NATIVE_PENDING",
    method:"Literal source parsed first; BigInt decimal reversal and independent carry recurrence; no search.",
    canonical_numbers:14,numeric_edges:13,physical_edges:13,
    paired_cells:rows.reduce((n,r)=>n+r.length,0),complete_join_cells:physical.reduce((n,e)=>n+e.cells,0),
    widths,clocks,numbers:numbers.map(String),numeric_steps:numeric,physical_steps:physical,
    row_values:rowValues.map(String),numeral_mod11:directMod11,numeral_mod9:directMod9,
    row_value_mod11:rowValues.map(n=>Number(n%11n)),row_value_mod3:rowValues.map(n=>Number(n%3n)),
    paired_rows:rows,digit_rows:digits,carry_tables:normalizations.map(x=>x.carries),
    field_count:fieldsResult.length,fields:fieldsResult,all_pass:fieldsResult.every(x=>x.pass),
    actual196_occurrence:false,unlimited_incoming_ancestry:false,
    native_execution:0,graph_census:0,accepted_proof_reexecution:0
  };
}
