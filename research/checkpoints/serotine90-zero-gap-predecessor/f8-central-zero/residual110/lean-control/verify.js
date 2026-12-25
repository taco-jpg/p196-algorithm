function verifyResidualHistory(input) {
  const {source,api,audit,template,data,fields,exactHelpers}=input;
  const checks=[];
  const localEndpoint=api.endpoint.slice(api.endpoint.lastIndexOf(".")+1);
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});if(!ok)throw Error("FAILED: "+id);};
  const between=(start,end)=>{const a=source.indexOf(start),b=source.indexOf(end,a+start.length);if(a<0||b<0)throw Error("missing block");return source.slice(a,b);};
  const rows=[...between("def controlRow","def controlWidth").matchAll(/\| (\d+) => \(#\[([^\]]*)\]/g)].map(m=>({index:Number(m[1]),values:m[2].split(",").map(x=>Number(x.trim()))}));
  const digits=[...between("def controlDigit","def controlNumber").matchAll(/\| (\d+) => \(#\[([^\]]*)\]/g)].map(m=>({index:Number(m[1]),values:m[2].split(",").map(x=>Number(x.trim()))}));
  const numbers=[...between("def controlNumber","private theorem checked_digit_cells").matchAll(/\| (\d+) => (\d+)/g)].map(m=>({index:Number(m[1]),value:m[2]}));
  const oneArray=block=>block.match(/#\[([^\]]*)\]/)[1].split(",").map(x=>Number(x.trim()));
  const widths=oneArray(between("def controlWidth","def controlClock"));
  const clocks=oneArray(between("def controlClock","def controlDigit"));
  const indices=Array.from({length:10},(_,i)=>i);
  add("literal_row_indices",eq(rows.map(x=>x.index),indices),"Exactly t=0..9.");
  add("literal_digit_indices",eq(digits.map(x=>x.index),indices),"Exactly t=0..9.");
  add("literal_number_indices",eq(numbers.map(x=>x.index),indices),"Exactly t=0..9.");
  add("literal_rows_match_frozen_data",eq(rows.map(x=>x.values),data.rows),"All "+data.rows.reduce((n,r)=>n+r.length,0)+" row coefficients compared.");
  add("literal_numbers_match_frozen_data",eq(numbers.map(x=>x.value),data.numbers),"Ten exact decimal strings.");
  add("widths_match",eq(widths,[47,47,47,48,48,49,50,50,50,50]),widths);
  add("clocks_match",eq(clocks,[0,0,1,0,1,1,0,0,0])&&eq(clocks,data.clocks),clocks);
  add("seed_matches",numbers[0].value==="23411255596686692036571407463029557559444211331"&&data.seed===numbers[0].value,numbers[0].value);
  const value=xs=>xs.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
  const forward=[];
  const scalar=[];
  for(let t=0;t<10;t++){
    const ds=digits[t].values,q=rows[t].values,n=BigInt(numbers[t].value),L=widths[t];
    const actualDigits=n.toString().split("").reverse().map(Number);
    if(!eq(ds,actualDigits)||ds.length!==L||ds[L-1]===0||ds.some(x=>x<0||x>9)||value(ds)!==n)throw Error("canonical "+t);
    const paired=ds.map((x,i)=>x+ds[L-1-i]);
    if(!eq(q,paired)||q.length!==L||q.some(x=>x>18)||q[0]===0||q.some((x,i)=>x!==q[L-1-i])||(L%2===1&&q[(L-1)/2]%2!==0))throw Error("admissible "+t);
    const cuts=[0],outputs=[];
    for(let i=0;i<L;i++){const s=q[i]+cuts[i];outputs.push(s%10);cuts.push(Math.floor(s/10));}
    if(cuts.some(x=>x<0||x>1))throw Error("carry "+t);
    scalar.push({t,number:n.toString(),width:L,pair_value:value(q).toString(),mod11:Number(n%11n),mod3:Number(n%3n),low_cuts:cuts.slice(0,5),high_cuts:[1,2,3,4].map(i=>cuts[L-i]),terminal:cuts[L]});
    if(t<9){
      const terminal=cuts[L],W=L+terminal,extended=terminal===0?outputs:[...outputs,terminal];
      const next=extended.map((x,i)=>x+extended[W-1-i]);
      const reversed=BigInt(numbers[t].value.split("").reverse().join(""));
      if(terminal!==clocks[t]||W!==widths[t+1]||!eq(next,rows[t+1].values)||!eq(extended,digits[t+1].values)||n+reversed!==BigInt(numbers[t+1].value)||value(q)!==BigInt(numbers[t+1].value))throw Error("edge "+t);
      forward.push({edge:t,source_width:L,target_width:W,clock:terminal,source:n.toString(),target:numbers[t+1].value,all_target_cells:W,complete_finite_join:true,pair_value_equals_next_number:true});
    }
  }
  add("all_ten_canonical_digits",true,"All finite digits, positive leading digits, widths, and positional values checked.");
  add("all_ten_pair_representations",true,"Each literal row is exactly d(i)+d(L-1-i).");
  add("all_ten_admissibility_shapes",true,"Bounds, symmetry, positive outer coefficient, and odd-width centre parity checked.");
  add("all_actual_carry_cuts_are_bits",true,"Direct recurrence at every cut of all ten rows.");
  add("all_nine_physical_joins",forward.length===9,forward);
  add("all_nine_numeric_steps",true,"Decimal reversal and addition agree with every next canonical value.");
  add("all_nine_pair_value_identities",true,"Weighted pair value is the next canonical numeral, not the current numeral.");
  add("all_ten_mod11",scalar.every(x=>x.mod11===0),scalar.map(x=>x.mod11));
  add("all_ten_mod3_nonzero",scalar.every(x=>x.mod3!==0),scalar.map(x=>x.mod3));
  let orbit=BigInt(numbers[0].value);
  const orbitValues=[];
  for(let t=0;t<10;t++){orbitValues.push(orbit.toString());if(t<9)orbit+=BigInt(orbit.toString().split("").reverse().join(""));}
  add("all_ten_seed_orbit_values",eq(orbitValues,numbers.map(x=>x.value)),"Only the explicit seed's first ten values.");
  add("q_a_b_heads",eq(rows.slice(0,3).map(x=>x.values.slice(0,4)),[[3,6,7,2],[6,12,14,4],[13,5,9,9]]),rows.slice(0,3).map(x=>x.values.slice(0,4)));
  add("p_head_and_actual_cuts",eq(rows[3].values.slice(0,4),[4,9,15,9])&&eq(scalar[3].low_cuts.slice(1),[0,0,1,1])&&eq(scalar[3].high_cuts,[1,1,0,0]),scalar[3]);
  add("target_9910",eq(rows[4].values.slice(0,3),[9,9,10]),rows[4].values.slice(0,3));
  add("target_nine_strip_3_to_16",rows[4].values.slice(3,17).every(x=>x===9),rows[4].values.slice(3,17));
  add("target_residual110_tail",eq(rows[4].values.slice(17,24),[4,17,16,5,9,13,2]),rows[4].values.slice(17,24));
  add("later_marker_and_collar",rows[6].values[18]===8&&rows[6].values.slice(19,24).every(x=>x===9)&&rows[6].values[24]===10,rows[6].values.slice(18,25));
  add("later_central_coefficients",eq([rows[7].values[24],rows[8].values[24],rows[9].values[24]],[1,3,7]),[1,3,7]);
  add("last_row_all_coefficients_small",rows[9].values.every(x=>x<=9),{width:50,max:Math.max(...rows[9].values)});
  add("nested_tail_three_nongrowth_edges",eq(clocks.slice(6),[0,0,0])&&eq(widths.slice(6),[50,50,50,50]),{clocks:clocks.slice(6),widths:widths.slice(6)});
  const imports=[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
  add("foundation_only_import",eq(imports,["P196.Foundations.LychrelDigitSums"]),imports);
  const options=s=>[...s.matchAll(/^set_option .*$/gm)].map(m=>m[0]);
  add("template_options_exact",eq(options(source),options(template)),options(source));
  add("ordinary_checked_finite_lemmas",([...source.matchAll(/^private theorem checked_/gm)].length===11)&&!/\b(?:native_decide|sorry|admit|by_contra|congrArg2)\b/.test(source),"Eleven ordinary decide lemmas; no unsupported congrArg2/by_contra or proof holes.");
  add("no_new_axiom_or_elab_declaration",!/^(?:axiom|elab|macro)\b/m.test(source),"No new axioms, elaborator, or macro declarations.");
  add("finite_domains",source.includes("(t : Fin 10)")||source.includes("∀ t : Fin 10"),"Fin 10 covers numbers/rows; Fin 9 covers actual edges.");
  add("finite_domains_both",source.includes("Fin 10")&&source.includes("Fin 9"),{rows:10,edges:9});
  for(const [name,body] of Object.entries(exactHelpers))add("template_exact_"+name,source.includes(body)&&template.includes(body),{name,characters:body.length});
  const hStart=source.indexOf("theorem "+localEndpoint),hEnd=source.indexOf(" := by",hStart);
  const header=source.slice(hStart,hEnd).trim();
  add("complete_public_header_exact",header===api.complete_public_type,"Literal complete header equals API.");
  add("closed_zero_argument_header",header.startsWith("theorem "+localEndpoint+" :\n")&&api.explicit_arguments===0&&api.explicit_argument_order.length===0,"No explicit parameter or hypothesis.");
  const result=header.slice(header.indexOf(" :\n")+3).trim();
  let depth=0,conjunctions=1;for(const c of result){if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(c==="∧"&&depth===0)conjunctions++;}
  add("full_88_field_count",conjunctions===88&&fields.length===88&&api.top_level_field_count===88,conjunctions);
  add("field_ordinals_complete",fields.every((f,i)=>f.number===i+1)&&new Set(fields.map(f=>f.name)).size===88,"Unique ordered fields 1..88.");
  add("every_field_literal_in_header",fields.every(f=>header.includes(f.type)),fields.map(f=>({number:f.number,name:f.name})));
  add("every_field_constructor_exact",source.includes("  exact ⟨"+fields.map(f=>f.proof).join(",\n    ")+"⟩"),"All 88 stored proof bindings exactly form the final constructor.");
  const exStart=audit.indexOf("example :"),exEnd=audit.indexOf(" := by",exStart);
  add("full_audit_example_type",audit.slice(exStart+"example :".length,exEnd).trim()===result,"Imported example checks complete closed result.");
  add("full_audit_unspecialized_check",audit.includes("#check @"+api.endpoint)&&audit.includes("#print axioms "+localEndpoint),"Complete imported declaration and axioms check.");
  add("one_source_endpoint_audit",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[localEndpoint]),"One selected source audit.");
  add("actual196_not_asserted",!/\borbit\s+196\b/.test(header)&&api.actual196_occurrence_claim===false&&source.includes("asserts no occurrence"),"Only explicit-seed orbit identities.");
  add("all_required_geometry_facts",["(47 : Nat) ≤ 48","(14 : Nat) ≤ 17","(48 : Nat) = 2*24","(24 : Nat) = 17+7","(48 : Nat) = 2*17+14"].every(x=>header.includes(x)),fields.slice(-6,-1).map(x=>x.type));
  return {schema:"p196-residual110-author-verification-v1",status:"AUTHOR_STATIC_AND_FINITE_DATA_PASS_NATIVE_PENDING",checks,check_count:checks.length,numeric_records:scalar,physical_edges:forward,all_field_bindings:fields,limitations:{lean_execution:false,native_acceptance:false,original196_membership:false,inverse_or_state_search:false,accepted_proof_execution:false}};
}
