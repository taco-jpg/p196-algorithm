  function stripComments(s) {
    let out="", i=0, block=0, line=false;
    while (i<s.length) {
      if (line) { if(s[i]==="\n"){line=false;out+="\n";} else out+=" "; i++; continue; }
      if (block) { if(s.slice(i,i+2)==="/-"){block++;out+="  ";i+=2;} else if(s.slice(i,i+2)==="-/"){block--;out+="  ";i+=2;} else {out+=s[i]==="\n"?"\n":" ";i++;} continue; }
      if(s.slice(i,i+2)==="/-"){block=1;out+="  ";i+=2;continue;}
      if(s.slice(i,i+2)==="--"){line=true;out+="  ";i+=2;continue;}
      out+=s[i++];
    }
    if(block)throw Error("Unclosed block comment");
    return out;
  }
  const norm=s=>s.replace(/\s+/g,"");
  function colonAt(s,start) {
    const pairs={"(":")","[":"]","{":"}"}, stack=[];
    for(let i=start;i<s.length;i++){
      const c=s[i];if(pairs[c])stack.push(pairs[c]);else if([")","]","}"].includes(c)){if(stack.pop()!==c)throw Error("Unbalanced binders");}
      else if(c===":"&&stack.length===0)return i;
    } throw Error("Missing top-level result colon");
  }
  function names(header){
    const groups=[];let i=0;
    while(i<header.length){
      if(/\s/.test(header[i])){i++;continue;}
      if(header[i]!=="(")throw Error("Unexpected explicit header token");
      const start=++i;let depth=1;
      while(i<header.length&&depth){if(header[i]==="(")depth++;if(header[i]===")")depth--;i++;}
      if(depth)throw Error("Unclosed binder");
      const inner=header.slice(start,i-1), colon=inner.indexOf(":");
      if(colon<0)throw Error("Untyped binder");
      groups.push(...inner.slice(0,colon).trim().split(/\s+/));
    } return groups;
  }
  function theorem(body,name){
    const s=stripComments(body), re=new RegExp("\\btheorem\\s+"+name+"\\b","g"), ms=[...s.matchAll(re)];
    if(ms.length!==1)throw Error("Expected unique theorem "+name);
    const start=ms[0].index+ms[0][0].length, colon=colonAt(s,start), end=s.indexOf(" := by",colon);
    if(end<0)throw Error("Missing theorem proof delimiter "+name);
    const print=s.indexOf("\n#print axioms",end);
    return {header:s.slice(start,colon).trim(),result:s.slice(colon+1,end).trim(),proof:s.slice(end+6,print<0?s.length:print),names:names(s.slice(start,colon))};
  }
  function audit(body,name){
    const s=stripComments(body), m=/\bexample\b/.exec(s);if(!m)throw Error("Missing audit example");
    const start=m.index+m[0].length,colon=colonAt(s,start),marker=" :=\n  "+name,end=s.indexOf(marker,colon);
    if(end<0)throw Error("Missing terminal audit application "+name);
    return {header:s.slice(start,colon).trim(),result:s.slice(colon+1,end).trim(),application:s.slice(end+4,s.indexOf("\n#print",end)).trim(),names:names(s.slice(start,colon))};
  }
  function balancedAt(s,start){
    if(s[start]!=="(")throw Error("Expected parenthesized result");
    let depth=0;
    for(let i=start;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0)return {inner:s.slice(start+1,i),end:i+1};}
    throw Error("Unbalanced result");
  }
  function outerConjunction(s){
    const a=balancedAt(s,0),tail=s.slice(a.end).trim();if(!tail.startsWith("∧"))throw Error("Missing outer conjunction");
    const btxt=tail.slice(1).trim(),b=balancedAt(btxt,0);if(b.end!==btxt.length)throw Error("Trailing result after outer conjunction");
    return [a.inner,b.inner];
  }

return function check(input){
  function declarations(body,ns){return ns.map(n=>({name:n,...theorem(body,n)}));}
  function audits(body){
    const s=stripComments(body),out=[];
    for(const m of s.matchAll(/^example\s*\n/gm)){
      const begin=m.index+m[0].length,colon=colonAt(s,begin),assign=s.indexOf(" :=\n",colon);
      if(assign<0)throw Error("Missing audit assignment");
      let end=s.indexOf("\n\n",assign+4);if(end<0)end=s.length;
      out.push({header:s.slice(begin,colon).trim(),result:s.slice(colon+1,assign).trim(),application:s.slice(assign+4,end).trim()});
    }return out;
  }
  function proof(d){return d.proof.split(/\n(?:(?:private )?theorem |def |abbrev |#print |end )/)[0];}
  const groups={
    raw:declarations(input.modules.raw.source,["fourteen_binary_second_third_predecessor","seven_binary_second_predecessor"]),
    actual:declarations(input.modules.actual.source,["actual196_fourteen_binary_two_predecessors"]),
    older:declarations(input.modules.older.source,["actual196_three_ten_binary_incoming_grows","actual196_fourteen_binary_three_predecessors"])
  };
  const checks=[];function add(name,pass,details){checks.push({name,pass:!!pass,...(details===undefined?{}:{details})});}
  let allAudit=true;
  for(const [key,ds]of Object.entries(groups)){const aa=audits(input.modules[key].audit);if(aa.length!==ds.length)allAudit=false;for(let i=0;i<ds.length;i++){const a=aa[i],d=ds[i];if(!a||a.header!==d.header||a.result!==d.result||a.application!==d.name+" "+d.names.join(" "))allAudit=false;}}
  add("all_five_complete_imported_contracts",allAudit);
  add("exact_explicit_binder_counts",JSON.stringify(Object.values(groups).flat().map(d=>d.names.length))==="[11,8,13,9,13]");
  add("five_public_endpoints_and_axiom_requests",Object.entries(groups).every(([k,ds])=>[...stripComments(input.modules[k].source).matchAll(/^theorem /gm)].length===ds.length&&ds.every(d=>input.modules[k].source.includes("#print axioms "+d.name))));
  add("no_holes_custom_axioms_or_public_search_solver",Object.values(input.modules).every(m=>!/(?:\bsorry\b|\badmit\b|^axiom\s|\bnative_decide\b)/m.test(stripComments(m.source)))&&Object.values(groups).flat().every(d=>!/(?:\bomega\b|\baesop\b|\bdecide\s*\+)/.test(proof(d))));
  const expectedR="carry q L = 0 ∧ nextWidth q L = L ∧ q 0 = 7 ∧ q 1 = 1 + 4 * a ∧ q 2 = 1 + 10 * a + 4 * b ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧ carry q 3 = a ∧ carry q (L - 1) = 0 ∧ carry q (L - 2) = a ∧ carry q (L - 3) = b";
  const expectedC="carry q L = 0 ∧ nextWidth q L = L ∧ q 0 = 3 ∧ q 1 = 10 + 2 * a ∧ carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q (L - 1) = 1 ∧ carry q (L - 2) = 1";
  add("all_eleven_first_parent_correlations",norm(groups.raw[0].result)===norm(expectedR));
  add("all_eight_second_parent_correlations",norm(groups.raw[1].result)===norm(expectedC));
  const raw=input.modules.raw.source;
  add("accepted_generic_inverse_applied_not_reproved",raw.includes("Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique")&&!/^theorem nongrowing_inverse_unique/m.test(raw)&&theorem(input.providers.inverse.source,"nongrowing_inverse_unique").names.length===13);
  add("existing_forward_mode_suppliers_reused",["forward_head_gt_ten_nongrowing","short_forward_nongrowing","overflow_uncons","growing_output_bounds"].every(n=>raw.includes("."+n)));
  const act=groups.actual[0],older=groups.older[1],growth=groups.older[0];
  add("actual_two_parent_ages_widths_and_whole_maps",["Canonical (orbit 196 (t - 1)) r R","Canonical (orbit 196 (t - 2)) c C","R = H ∧ C = H","nextWidth (columnSum r R) R = H","nextWidth (columnSum c C) C = R","(iterPairs (columnSum c C) C 2).1 = H","(∀ i, i < H → (iterPairs (columnSum c C) C 2).2 i = columnSum d H i)"].every(s=>act.result.includes(s)));
  const R=expectedR.replace(/\bq\b/g,"(columnSum r R)").replace(/\bL\b/g,"R"),C=expectedC.replace(/\bq\b/g,"(columnSum c C)").replace(/\bL\b/g,"C");
  add("entire_raw_results_retained_in_actual_two_parent_conclusion",norm(act.result).includes(norm("("+R+")"))&&norm(act.result).includes(norm("("+C+")")));
  add("actual_previous_api_fully_qualified",proof(act).split("Direct196Overflow.ZeroGapASecondActual.previous_columns").length-1===2);
  add("older_growth_uses_existing_flat_inverse_and_head1_obstruction",proof(growth).includes("Actual196TwoFourteenOuterAncestry.three_ten_plus_nongrowing_prefix")&&proof(growth).includes("Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible")&&!proof(growth).includes("nongrowing_inverse_unique"));
  add("older_growth_requires_only_active_two_prefix_and_no_new_age",growth.names.join(" ")==="t L a d hL haBit hd h0 h1"&&growth.header.includes("columnSum d L 0 = 3")&&growth.header.includes("columnSum d L 1 = 10 + 2 * a")&&!growth.header.includes("columnSum d L 2")&&!growth.header.includes("0 < t"));
  add("literal_entire_old_two_parent_result_and_header_retained",older.header===act.header&&balancedAt(older.result,0).inner===act.result);
  const extra=outerConjunction(older.result)[1];
  add("same_witness_raw_ports_retained_with_both_bits",norm(extra).includes(norm("("+R+")"))&&norm(extra).includes(norm("("+C+")"))&&proof(older).includes("hRawR, hRawC")&&proof(older).includes("hIterOld, hWholeOld"));
  add("complete_three_parent_canonical_chain_and_maps",["Canonical (orbit 196 (t - 3)) e K","K + 1 = H ∧ 5 ≤ K","nextWidth (columnSum e K) K = C","(∀ i, i < C → nextColumns (columnSum e K) K i = columnSum c C i)","carry (columnSum e K) K = 1","(iterPairs (columnSum e K) K 3).1 = H","(∀ i, i < H → (iterPairs (columnSum e K) K 3).2 i = columnSum d H i)"].every(s=>extra.includes(s)));
  const data=JSON.parse(input.original_computational_evidence.body);
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  add("frozen_four_plus_two_column_results_match_stated_formulas",data.first.length===4&&data.second.length===2&&data.first.every(x=>eq(x.expected_source,[7,1+4*x.a,1+10*x.a+4*x.b])&&eq(x.expected_low,[0,0,0,x.a])&&eq(x.expected_back,[0,0,x.a,x.b]))&&data.second.every(x=>eq(x.expected_source,[3,10+2*x.a])&&eq(x.expected_low,[0,0,1])&&eq(x.expected_back,[0,1,1])));
  const sliceGate=JSON.parse(input.historical_native_gates.slice.body),outerGate=JSON.parse(input.historical_native_gates.outer.body);
  const st=sliceGate.targets.find(t=>t.module==="P196.Actual196FourteenSourceNineReturnSlice01"),ot=outerGate.targets.find(t=>t.module==="P196.Actual196TwoFourteenOuterAncestry");
  add("historical_exact_provider_acceptance_with_same_object_audits",sliceGate.status==="PASSED"&&outerGate.status==="PASSED"&&st.source_pin.blob===input.providers.slice.pin&&ot.source_pin.blob===input.providers.outer.pin&&st.same_object_after_replay_and_audit&&ot.same_object_after_replay_and_audit&&st.stages.every(s=>s.exit_code===0)&&ot.stages.every(s=>s.exit_code===0)&&st.imported_axioms["Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible"].every(a=>["propext","Quot.sound","Classical.choice"].includes(a))&&ot.imported_axioms["Actual196TwoFourteenOuterAncestry.three_ten_plus_nongrowing_prefix"].every(a=>["propext","Quot.sound","Classical.choice"].includes(a)));
  return {schema:"p196.specific-incoming14-source-comparison.v1",status:"SOURCE_COMPARISON_NOT_LEAN",sources:Object.fromEntries(Object.entries(input.modules).map(([k,m])=>[k,m.source_pin])),checks,passed:checks.filter(c=>c.pass).length,total:checks.length,native_invocations:0,inverse_search_replayed:false};
};