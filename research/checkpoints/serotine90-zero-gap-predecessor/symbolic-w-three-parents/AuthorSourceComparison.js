"use strict";
function runSymbolicWSourceObservation436(input,U) {
  const out=[];
  const body=(r)=>input.pool[input.roles[r]].body;
  const json=(r)=>JSON.parse(body(r));
  const count=(s,re)=>(s.match(re)||[]).length;
  function observation(id,description,f) {
    try { const pass=!!f(); out.push({id,description,pass}); }
    catch(e) { out.push({id,description,pass:false,error:String(e&&e.message||e)}); }
  }
  function declaration(s,name) {
    const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);
    if(!m) throw Error("declaration missing: "+name);
    const rest=s.slice(m.index);
    const next=/\n(?:private theorem |theorem |#print axioms |end )/.exec(rest.slice(1));
    return (next?rest.slice(0,next.index+1):rest).trimEnd();
  }
  function signature(s,name) {
    const d=declaration(s,name), pos=d.indexOf(" := by");
    if(pos<0) throw Error("proof boundary missing: "+name);
    return d.slice(d.indexOf(name)+name.length,pos).trim();
  }
  function examples(s) {
    const starts=[...s.matchAll(/^example\n/gm)].map(x=>x.index);
    return starts.map((at,i)=>{
      const tail=s.slice(at,starts[i+1]===undefined?s.length:starts[i+1]);
      const query=tail.indexOf("\n#print axioms ");
      const d=query<0?tail:tail.slice(0,query);
      const pos=d.indexOf(" :=\n");
      if(pos<0) throw Error("full imported example boundary missing");
      return {header:d.slice("example".length,pos).trim(),term:d.slice(pos+4).trim()};
    });
  }
  function imports(s){return s.split("\n").filter(x=>x.startsWith("import "));}
  function edits(s,changes) {
    for(const c of changes) {
      if(s.slice(c.position,c.position+c.delete_text.length)!==c.delete_text)
        throw Error("construction span mismatch at "+c.position);
      s=s.slice(0,c.position)+c.insert_text+s.slice(c.position+c.delete_text.length);
    }
    return s;
  }
  const local=body("local_source"),actual=body("actual_source");
  const la=examples(body("local_audit")),aa=examples(body("actual_audit"));
  const map=json("map"),manual=json("manual"),inv=json("inverse");
  observation("01","Exact selected four-file pins and all40 whole direct bodies",()=>{
    const expected={local_source:"de7830fed5175ac8f861b4314ddb29cdc6e87e1e",local_audit:"8261004c84d9a49d46bc0e64ce73ba02146cdd76",actual_source:"95353072593bbefc1301848980992efe09434e3a",actual_audit:"c42ede7299e05554525b6d8eb67e97814a928d3b"};
    return Object.entries(expected).every(([k,v])=>input.roles[k]===v)&&Object.keys(input.pool).length===40&&Object.entries(input.pool).every(([sha,v])=>{
      const r=U.rawIdentity(U.utf8Encode(v.body,33554432));
      return r.computed_git_blob===sha&&r.sha256===v.record.sha256&&r.bytes===v.record.bytes;
    });
  });
  observation("02","Three public endpoints and40 private declarations",()=>count(local,/^theorem /gm)===2&&count(actual,/^theorem /gm)===1&&count(local,/^private theorem /gm)===20&&count(actual,/^private theorem /gm)===20);
  observation("03","Exact selected imports and complete semantic cone without historical inverse/rank imports",()=>JSON.stringify(imports(local))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"])&&JSON.stringify(imports(actual))===JSON.stringify(["import P196.Direct196Nongrowth.TenPrefixLocalObstructions","import P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing"])&&input.semantic_source_cone.length===8&&input.semantic_source_cone.every(r=>imports(body(r)).every(s=>!/(ActualPrefix|PrefixInverse|PrefixCertificate)/.test(s))));
  observation("04","Local complete full8 and full9 imported types",()=>la.length===2&&signature(local,"no_output_ten_fifteen_fourteen_zero")===la[0].header&&signature(local,"no_output_ten_six_five_zero_zero")===la[1].header);
  observation("05","Actual complete full9 imported type and entire existential result",()=>aa.length===1&&signature(actual,"numeric_one_seven_eleven_five_zero_three_parents")===aa[0].header);
  observation("06","All26 ordered imported arguments and all3 public axiom queries",()=>la[0].term==="no_output_ten_fifteen_fourteen_zero q N hq hN h0 h1 h2 h3"&&la[1].term==="no_output_ten_six_five_zero_zero q N hq hN h0 h1 h2 h3 h4"&&aa[0].term==="numeric_one_seven_eleven_five_zero_three_parents n t hn ht d L hd hL hWord"&&count(body("local_audit"),/^#print axioms /gm)===2&&count(body("actual_audit"),/^#print axioms /gm)===1&&map.endpoints.map(x=>x.arity).join(",")==="8,9,9");
  observation("07","All13 local copied declarations remain literal against their recorded donor",()=>map.local_literal_copies.length===13&&map.local_literal_copies.every(c=>declaration(local,c.name)===c.body.trimEnd()&&input.pool[c.donor].body.includes(c.body)));
  observation("08","All11 actual copied declarations remain literal against their exact donors",()=>map.actual_literal_copies.length===11&&map.actual_literal_copies.every(c=>declaration(actual,c.name)===c.body.trimEnd()&&input.pool[c.donor].body.includes(c.body)));
  observation("09","All12 new scalar headers and their bounded Nat arities",()=>map.new_scalar_helpers.length===12&&map.new_scalar_helpers.every(c=>{
    const h=signature(c.module==="local"?local:actual,c.name);
    const n=[...h.matchAll(/\(([^():]+) : Nat\)/g)].reduce((a,m)=>a+m[1].trim().split(/\s+/).length,0);
    return n===c.nat_arguments&&n<=(c.module==="local"?3:5);
  })&&manual.new_scalar_assessments.length===12);
  observation("10","First local theorem leaves fifth coordinate unrestricted; equality widths retained",()=>signature(local,"no_output_ten_fifteen_fourteen_zero").includes("(hN : 4 ≤ N)")&&!signature(local,"no_output_ten_fifteen_fourteen_zero").includes("h4")&&signature(local,"no_output_ten_six_five_zero_zero").includes("(hN : 5 ≤ N)")&&local.includes("have h3N : 3 < N")&&local.includes("have h4N : 4 < N"));
  observation("11","Both local growth branches and nongrowth terminal contradictions use the intended literal inlets",()=>local.includes("(low_step_one q 3 hLow3) he3")&&local.includes("(low_step_one q 4 hLow4) he4")&&local.includes("(low_step_one q 2 hLow2) he2")&&count(local,/ten_growing_outer_ports q N hq/g)===2&&count(local,/have hZero : carry q N = 0/g)===2);
  observation("12","Symbolic classifier retains all6 correlated parent words before exclusions",()=>{
    const d=declaration(actual,"symbolic_preceding_parents"),h=signature(actual,"symbolic_preceding_parents");
    return ["[10,6,5,0,0]","[10,6,14,0,0]","[10,6,14,9,9]","[10,15,5,0,0]","[10,15,14,0,0]","[10,15,14,9,9]"].every(w=>h.includes(w))&&d.includes("have hPrev : q 1 = 6 + 9 * carry q 2")&&d.includes("have hBackEq : backCarry q N 1 = carry q 2")&&d.includes("(back_step q N 2 hq h2N) he2")&&d.includes("(back_step q N 3 hq h3N) he3");
  });
  observation("13","SAME actual two-predecessor clocks and L9/K8/M7 room derivations",()=>{
    const d=declaration(actual,"numeric_one_seven_eleven_five_zero_three_parents");
    return d.includes("canonical_next_map n (t - 1) b d K L hb hdNext")&&d.includes("canonical_next_map n (t - 2) c b M K hc hbNext")&&d.includes("previous_width_lower (columnSum b K) K L 8 hL9 hWidthB")&&d.includes("previous_width_lower (columnSum c M) M K 7 hK8 hWidthC")&&d.includes("⟨b,K,hb,hK8,hGrow,hWidth,hMapB,hRemaining⟩")&&signature(actual,"numeric_one_seven_eleven_five_zero_three_parents").includes("(ht : 5 ≤ t)");
  });
  observation("14","Exactly3 intended exclusion applications with all ordered operands",()=>actual.includes("TenPrefixLocalObstructions.no_output_ten_six_five_zero_zero\n          (columnSum c M) M hcA hM5 h0 h1 h2 h3 h4")&&actual.includes("FourColumnForcedGrowthAndClosing.numeric_no_prefix_ten_fifteen_five_zero\n          n (t - 1) hn hAge b K hb hK4 ⟨h0,h1,h2,h3⟩")&&actual.includes("TenPrefixLocalObstructions.no_output_ten_fifteen_fourteen_zero\n          (columnSum c M) M hcA hM4 h0 h1 h2 h3")&&map.actual_removed_alternatives.length===3);
  observation("15","The public result preserves all3 survivors and no forbidden empty/closing word",()=>{
    const h=signature(actual,"numeric_one_seven_eleven_five_zero_three_parents");
    return ["[10,6,14,0,0]","[10,6,14,9,9]","[10,15,14,9,9]"].every(w=>h.includes(w))&&!h.includes("[10,6,5,0,0]")&&!h.includes("[10,15,5,0,0]")&&!h.includes("[10,15,14,0,0]")&&h.includes("∀ i, i < L")&&h.includes("L = K + 1");
  });
  observation("16","All public proofs solver-free; no new axioms, holes or unsafe declarations",()=>["no_output_ten_fifteen_fourteen_zero","no_output_ten_six_five_zero_zero"].every(n=>!/\bomega\b/.test(declaration(local,n)))&&!/\bomega\b/.test(declaration(actual,"numeric_one_seven_eleven_five_zero_three_parents"))&&![local,actual,body("local_audit"),body("actual_audit")].some(s=>/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\s/m.test(s)));
  observation("17","New construction inverse:4 pairs/5 stages/15 positions/6 whole bodies, both directions",()=>{
    let stages=0,positions=0;
    if(inv.pairs.length!==4||Object.keys(inv.pool).length!==6)return false;
    for(const p of inv.pairs){
      let current=inv.pool[p.initial].body;
      for(const s of p.stages){stages++;positions+=s.forward.length;if(current!==inv.pool[s.before].body)return false;const after=edits(current,s.forward);if(after!==inv.pool[s.after].body||edits(after,s.reverse)!==current)return false;current=after;}
      if(current!==inv.pool[p.final].body)return false;
    }
    return stages===5&&positions===15&&inv.counts.pairs===4&&inv.counts.stages===5&&inv.counts.positions===15&&inv.counts.whole_bodies===6;
  });
  observation("18","Complete11-span prepublication revision binds exact computed draft and selected source",()=>{
    const r=json("actual_prepublication_revision_artifact");
    return r.spans.length===11&&r.inverse_spans.length===11&&r.before.record.computed_git_blob==="ee65fb67989be7878ce2ac462dbd6ec44019886f"&&r.after.record.computed_git_blob===input.roles.actual_source&&r.after.body===actual&&r.comparison_invocations===0&&r.native_invocations===0&&inv.pool[r.before.record.computed_git_blob].body===r.before.body;
  });
  observation("19","Exact wordPrefix provenance is separate from selected Lean imports",()=>body("word_prefix_provenance").includes(map.old_wordPrefix.literal_definition)&&map.old_wordPrefix.literal_definition.includes("List Nat := segment q 0 k")&&!imports(actual).some(x=>x.includes("ActualPrefix"))&&input.provenance_only.includes("word_prefix_provenance"));
  observation("20","Closed parent receipts and their qualified histories are exact external joins",()=>input.roles.four_column_peer_index==="e5106c43707fe3e94a8caaec4682f2b4dc0808e9"&&input.roles.primitive_peer_index==="f57115c9c65e504f6bff4092d1d271877bcf5336"&&input.roles.four_column_author_first_result==="21069adeb371722a2082cef60f41cec2d81dd717"&&input.roles.four_column_author_focused_result==="5bc4e0ad55bbce49ee69e2c3da13d24c9c587f09"&&json("four_column_peer_review").status==="PASS_SOURCE_ONLY_NO_SELECTED_CORRECTION"&&json("primitive_peer_review").status==="SOURCE_ONLY_INDEPENDENT_SOURCE_API_PASS_NATIVE_PENDING");
  observation("21","FirstComplete pairs and source-only pre-execution history remain literal",()=>{
    const f=json("actual_first"),l=json("local_first"),h=json("history");
    return body("actual_first").includes(input.roles.actual_source)&&body("actual_first").includes(input.roles.actual_audit)&&body("local_first").includes(input.roles.local_source)&&body("local_first").includes(input.roles.local_audit)&&input.comparison_invocations_before_freeze===0&&input.lean_or_native_invocations===0&&input.finite_or_inverse_or_rank_invocations===0&&h.source_comparison_invocations_before_intent===0&&h.old_observation_replay===0&&f.source_comparison_invocations===0&&l.source_comparison_invocations===0;
  });
  const pass=out.filter(x=>x.pass).length;
  return {schema:"P196_SYMBOLIC_W_AUTHOR_SOURCE_OBSERVATION_RESULT_V1",status:pass===out.length?"PASS_SOURCE_OBSERVATIONS_ONLY":"SOURCE_OBSERVATIONS_FAILED",summary:{total:out.length,passed:pass,failed:out.length-pass},observations:out,invocation:1,lean_or_native_execution:0,predecessor_inverse_or_rank_or_numerical_execution:0,old_observation_replay:0,qualification:"Literal source/API/custody observations only. No kernel, elaboration or independent source review claim."};
}
