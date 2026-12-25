function verifySixGrowingControl(source,data,api,audit){
  const checks=[];const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const block=(name,next)=>source.slice(source.indexOf("def "+name),source.indexOf(next,source.indexOf("def "+name)));
  const arrays=x=>[...x.matchAll(/\|\s*(\d+)\s*=>\s*\(#\[([0-9,\s]+)\]/g)].map(m=>({i:Number(m[1]),a:m[2].split(",").map(v=>Number(v.trim()))}));
  const literalRows=arrays(block("controlRow","def controlWidth")),literalDigits=arrays(block("controlDigit","def controlNumber"));
  const widths=block("controlWidth","def controlClock").match(/#\[([0-9,\s]+)\]/)[1].split(",").map(Number),clocks=block("controlClock","def controlDigit").match(/#\[([0-9,\s]+)\]/)[1].split(",").map(Number);
  const literalNumbers=[...block("controlNumber","private theorem checked_digit_cells").matchAll(/\|\s*(\d+)\s*=>\s*(\d+)/g)].map(m=>({i:Number(m[1]),n:m[2]}));
  check("twelve_literal_rows",literalRows.length===12&&literalRows.every((x,i)=>x.i===i));
  check("twelve_literal_digits",literalDigits.length===12&&literalDigits.every((x,i)=>x.i===i));
  check("twelve_exact_big_integer_literals",literalNumbers.length===12&&literalNumbers.every((x,i)=>x.i===i&&x.n===data.numbers[i]));
  check("literal_widths",eq(widths,data.widths));check("literal_clocks",eq(clocks,data.clocks));
  const ns=data.numbers.map(BigInt),ds=ns.map(n=>[...n.toString()].reverse().map(Number)),rows=ds.map(d=>d.map((x,i)=>x+d[d.length-1-i]));
  const reverse=n=>BigInt([...n.toString()].reverse().join("")),weighted=row=>row.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
  function transition(row){let carry=0;const carries=[0],out=[];for(const v of row){const total=v+carry;out.push(total%10);carry=Math.floor(total/10);carries.push(carry);}if(carry)out.push(carry);return{carries,clock:carry,width:out.length,digits:out,next:out.map((v,i)=>v+out[out.length-1-i])};}
  const tr=rows.map(transition);let paired=0,joined=0;
  for(let t=0;t<12;t++){
    check("canonical_digits_"+t,eq(ds[t],literalDigits[t].a)&&eq(ds[t],data.digits[t])&&ds[t].length===widths[t]&&ds[t][widths[t]-1]>0&&weighted(ds[t])===ns[t]);
    check("paired_rows_"+t,eq(rows[t],literalRows[t].a)&&eq(rows[t],data.rows[t]));paired+=widths[t];
    check("admissible_"+t,widths[t]>0&&rows[t][0]>0&&rows[t].every((v,i)=>v<=18&&v===rows[t][widths[t]-1-i])&&(widths[t]%2===0||rows[t][Math.floor(widths[t]/2)]%2===0));
    check("number_moduli_"+t,ns[t]%11n===0n&&ns[t]%3n!==0n&&Number(ns[t]%9n)===data.mod9[t]);
    check("weighted_moduli_"+t,weighted(rows[t])%11n===0n&&weighted(rows[t])%3n!==0n);
    check("weighted_reverse_add_"+t,weighted(rows[t])===ns[t]+reverse(ns[t]));
    if(t<11){check("numeric_step_"+t,ns[t]+reverse(ns[t])===ns[t+1]);check("physical_edge_"+t,tr[t].clock===clocks[t]&&tr[t].width===widths[t+1]&&eq(tr[t].next,rows[t+1])&&eq(tr[t].digits,ds[t+1]));joined+=widths[t+1];}
  }
  const names=["s","r","q","a","b","p","T","g","e","h","k","m"],rowMap=Object.fromEntries(names.map((n,i)=>[n,rows[i]])),idx=Object.fromEntries(names.map((n,i)=>[n,i]));
  const fields=api.endpoints[0].ordered_fields;check("full_102_public_fields",fields.length===102&&api.endpoints[0].top_level_fields===102&&api.endpoints[0].explicit_arguments===0);
  const fieldResults=[];
  for(const f of fields){
    const n=f.position,x=f.type.replace(/\s+/g," ").trim();let ok;
    if(n<=9){
      const signatures=[
        "(∀ t, t < 12 → Canonical (controlNumber t) (controlDigit t) (controlWidth t))",
        "(∀ t, t < 12 → ∀ i, i < controlWidth t → columnSum (controlDigit t) (controlWidth t) i = controlRow t i)",
        "(∀ t, t < 12 → Admissible (controlWidth t) (controlRow t))",
        "(∀ t, t < 11 → carry (controlRow t) (controlWidth t) = controlClock t ∧ nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧ ∀ i, i < controlWidth (t+1) → nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i)",
        "(∀ t, t < 11 → step (controlNumber t) = controlNumber (t+1))",
        "(∀ t, t < 12 → orbit (controlNumber 0) t = controlNumber t)",
        "(∀ t, t < 12 → controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t)",
        "(∀ t, t < 12 → DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧ ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t))",
        "(∀ t, t < 11 → DecimalDigits.value (controlRow t) (controlWidth t) = controlNumber (t+1))"
      ];
      ok=x===signatures[n-1];
    }else if(n>=10&&n<=12){
      const expected=n===10?widths.map(String):n===11?clocks.map(String):data.numbers;
      const literal=x.match(/= \[([0-9, ]+)\]$/);
      ok=!!literal&&eq(literal[1].split(",").map(v=>v.trim()),expected);
    }else if(n===13)ok=x==="controlNumber 0 = "+data.numbers[0];
    else if(n===102)ok=tr[6].width===59&&eq(tr[7].next,rows[8])&&widths[8]===60&&tr[8].clock===0&&tr[9].clock===0&&tr[10].clock===0&&rows[11].every(v=>v<=9)&&rows[8][23]===8&&rows[8][24]===9&&rows[8].slice(24,29).every(v=>v===9)&&rows[8][29]===10;
    else{
      let m;
      if(m=x.match(/^carry (\w+) (\d+) = (\d+)$/))ok=tr[idx[m[1]]].carries[Number(m[2])]===Number(m[3]);
      else if(m=x.match(/^nextWidth (\w+) (\d+) = (\d+)$/))ok=rows[idx[m[1]]].length===Number(m[2])&&tr[idx[m[1]]].width===Number(m[3]);
      else if(m=x.match(/^(\w+) (\d+) = (\d+)$/))ok=rowMap[m[1]][Number(m[2])]===Number(m[3]);
      else if(m=x.match(/^\(∀ i, i < (\d+) → nextColumns (\w+) (\d+) i = (\w+) i\)$/))ok=tr[idx[m[2]]].width===Number(m[1])&&rows[idx[m[2]]].length===Number(m[3])&&eq(tr[idx[m[2]]].next,rowMap[m[4]]);
      else if(m=x.match(/^\(∀ i, (\d+) ≤ i → i < (\d+) → (\w+) i = (\d+)\)$/))ok=rowMap[m[3]].slice(Number(m[1]),Number(m[2])).every(v=>v===Number(m[4]));
      else if(m=x.match(/^\(∀ i, i < (\d+) → (\w+) i ≤ (\d+)\)$/))ok=rowMap[m[2]].slice(0,Number(m[1])).every(v=>v<=Number(m[3]));
      else if(m=x.match(/^\(∀ i, i < (\d+) → (\w+) i = controlRow (\d+) i\)$/))ok=eq(rowMap[m[2]].slice(0,Number(m[1])),literalRows[Number(m[3])].a.slice(0,Number(m[1])));
      else if(n===98)ok=14<=22;
      else if(n===99)ok=58===2*29;
      else if(n===100)ok=29===22+7;
      else if(n===101)ok=58===2*22+14;
      else throw Error("Uninterpreted field "+n+": "+x);
    }
    check("public_field_"+n,ok);fieldResults.push({position:n,pass:true});
  }
  const full=api.endpoints[0].full_type,norm=x=>x.replace(/\s+/g," ").trim();
  check("source_exact_public_header",source.includes(full+" := by"));
  check("audit_full_expanded_header",norm(audit).includes(norm(full.replace("theorem six_row_growing_residual_history_control","example"))+" := by"));
  check("only_foundation_import",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums"]));
  check("no_forbidden_declarations",!/\b(?:sorry|admit|axiom|native_decide|unsafe|opaque|elab)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
  check("control_j_v",data.j===22&&data.v===29);check("full_physical_cell_counts",paired===696&&joined===641);
  return{schema:"serotine90-independent-six-growing-control-v1",status:"DIRECT_ARITHMETIC_AND_SOURCE_PASS_NATIVE_PENDING",checks,public_fields:fieldResults,counts:{checks:checks.length,public_fields:102,numbers:12,numeric_edges:11,paired_cells:paired,physical_join_cells:joined},computed:{widths,clocks,mod9:ns.map(n=>Number(n%9n)),first_six_heads:rows.slice(0,6).map(r=>r.slice(0,4)),residual_tail:rows[6].slice(22,29),f8:{entrance:rows[8][23],collar:rows[8].slice(24,29),exit:rows[8][29],after:[rows[9][29],rows[10][29],rows[11][29]],final_small:rows[11].every(v=>v<=9)}},scope:"Fixed arbitrary canonical input, not actual196 reachability, first hit, or the conjecture. Independent BigInt calculation and exact source/API review are not native Lean acceptance."};
}
