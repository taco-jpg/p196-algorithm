function verifyCurrent237Repair(files, fingerprint) {
  const before=files["history/OneEightLow111ThirteenCompleteSuccessor.failed.lean.txt"];
  const after=files["source/OneEightLow111ThirteenCompleteSuccessor.lean.txt"];
  const audit=files["source/OneEightLow111ThirteenCompleteSuccessorAudit.lean.txt"];
  const log=files["evidence/COMPILER_VISIBILITY.txt"];
  const delta=JSON.parse(files["EXACT_SOURCE_DELTA.json"]);
  const prior=JSON.parse(files["reference/ORIGINAL_GENUINE_SOURCE_REVIEW.json"]);
  const checks=[];
  const add=(id,pass,details=null)=>checks.push({id,pass:Boolean(pass),details});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,p)=>s.split(p).length-1;
  function declarations(s) {
    const starts=[...s.matchAll(/^(?:(private)\s+)?(theorem|def)\s+([A-Za-z0-9_]+)/gm)];
    return starts.map((m,j)=>{
      const stop=j+1<starts.length?starts[j+1].index:s.indexOf("\n#check ");
      const whole=s.slice(m.index,stop), split=whole.indexOf(":=");
      if(split<0) throw new Error("Missing assignment: "+m[3]);
      return {name:m[3],kind:m[2],private:Boolean(m[1]),start:m.index,
        line:s.slice(0,m.index).split("\n").length,header:whole.slice(0,split),body:whole.slice(split),whole};
    });
  }
  const b=declarations(before),a=declarations(after);
  const B=Object.fromEntries(b.map(x=>[x.name,x])), A=Object.fromEntries(a.map(x=>[x.name,x]));
  const changed=["seven_existing_consequences","eight_existing_consequences","nine_existing_consequences","seventeen_existing_endpoint"];
  const pins=[
    ["failed_source",before,"f08349d1197e8144879edb1d56503926bfd41e9e"],
    ["current_source",after,"ec6ff5ab5b93b21bd5f084562345af0c175b74bc"],
    ["unchanged_full_audit",audit,"27388573e77d3b027356844cd71e484deeddb5fd"],
    ["complete_visible_log",log,"cf560cbf89fcf0f8a6a7e9e0afedb2afc75ee2d9"],
    ["original_genuine_peer",files["reference/ORIGINAL_GENUINE_SOURCE_REVIEW.json"],"97af9a256c66f89d123330518dc96fbb6350f0ec"]
  ];
  for(const [name,raw,sha] of pins) add("whole_pin:"+name,fingerprint(raw).git_blob_sha1===sha,fingerprint(raw));
  add("delta_before_pin",eq(delta.before,fingerprint(before)));
  add("delta_after_pin",eq(delta.after,fingerprint(after)));
  add("four_groups_only",delta.groups.length===4&&delta.group_count===4);
  let f=before;
  for(const g of delta.groups){add("unique_forward:"+g.id,count(f,g.before)===1);f=f.replace(g.before,g.after);}
  add("whole_forward_exact",f===after);
  let r=after;
  for(const g of [...delta.groups].reverse()){add("unique_inverse:"+g.id,count(r,g.after)===1);r=r.replace(g.after,g.before);}
  add("whole_inverse_exact",r===before);
  add("inventory_exact",eq(b.map(x=>[x.name,x.kind,x.private]),a.map(x=>[x.name,x.kind,x.private])));
  add("declarations_26",b.length===26&&a.length===26);
  for(const d of b){
    add("header_exact:"+d.name,A[d.name].header===d.header);
    if(!changed.includes(d.name)) add("whole_declaration_exact:"+d.name,A[d.name].whole===d.whole);
  }
  add("four_changed_bodies_only",eq(b.filter(x=>A[x.name].body!==x.body).map(x=>x.name),changed));
  for(const n of changed) add("changed_body_private:"+n,B[n].private&&A[n].private);
  add("six_definition_bodies_exact",b.filter(x=>x.kind==="def").length===6&&b.filter(x=>x.kind==="def").every(x=>A[x.name].whole===x.whole));
  const pub="same_small_low110_thirteen_complete_successor";
  add("whole_public_proof_exact",A[pub].whole===B[pub].whole);
  add("sole_public_theorem",a.filter(x=>x.kind==="theorem"&&!x.private).length===1);
  add("preamble_exact",before.slice(0,b[0].start)===after.slice(0,a[0].start));
  add("query_namespace_tail_exact",before.slice(before.indexOf("\n#check "))===after.slice(after.indexOf("\n#check ")));
  const queries=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\b/.test(x));
  add("source_two_queries",eq(queries(after),["#check "+pub,"#print axioms "+pub]));
  add("audit_two_queries",eq(queries(audit),["#check literal_"+pub,"#print axioms literal_"+pub]));
  add("original_full17_authority",eq(prior.public_arities,[17])&&eq(prior.full_literal_arities,[17]),{original_comparisons:prior.comparisons,rerun:0});
  add("prior_source_audit_bindings",prior.source.git_blob_sha1===fingerprint(before).git_blob_sha1&&prior.full_audit.git_blob_sha1===fingerprint(audit).git_blob_sha1);
  const expanded="nextColumns (nextColumns (nextColumns U L) L) L i";
  for(const [n,value,application] of [
    ["seven_existing_consequences",0,"low_band_div (Q i) qUpper"],
    ["eight_existing_consequences",1,"middle_band_div (Q i) qLower qUpper"],
    ["nine_existing_consequences",2,"high_band_div (Q i) qChoices"]
  ]){
    add("expanded_named_equality:"+n,A[n].body.includes("have qDiv :\n      "+expanded+"/8="+value+" :=\n    "+application));
    add("three_unchanged_simp_sites:"+n,count(A[n].body,"simpa only [qDiv,")===3&&count(B[n].body,"simpa only [qDiv,")===3);
    add("alias_equality_type_removed:"+n,!A[n].body.includes("have qDiv : Q i/8="));
  }
  const ep=A.seventeen_existing_endpoint;
  add("seventeen_expanded_parameter",ep.header.includes("(seventeen : "+expanded+"=17)"));
  add("seventeen_only_fold_removed",B[ep.name].body.replace("  change Q i=17 at seventeen\n","")===ep.body);
  add("seventeen_original_simp",ep.body.includes("simpa only [seventeen,zero,Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero]\n        using emission"));
  const positions=[...log.matchAll(/^OneEightLow111ThirteenCompleteSuccessor\.lean:(\d+):(\d+): error: type mismatch, term$/gm)].map(m=>[Number(m[1]),Number(m[2])]);
  const expected=[[115,6],[120,4],[121,4],[144,6],[149,4],[150,4],[183,8],[192,4],[193,4],[259,6]];
  add("ten_exact_visible_error_positions",eq(positions,expected),positions);
  add("all_visible_error_headers",log.split("\n").filter(x=>/\.lean:\d+:\d+: error:/.test(x)).length===10);
  add("ten_error_lines_mapped_once",eq(delta.groups.flatMap(x=>x.observed_errors).sort((x,y)=>x-y),expected.map(x=>x[0])));
  for(const g of delta.groups){
    const d=B[g.declaration], next=b[b.findIndex(x=>x.name===d.name)+1];
    add("error_declaration_mapping:"+g.id,g.observed_errors.every(line=>line>=d.line&&line<next.line),{first:d.line,next:next.line});
  }
  add("visible_text_not_raw_log",fingerprint(log).bytes===3419&&!log.endsWith("\n"),{reported_raw_bytes:3420,raw_body_present:false});
  add("rejected_sorryAx_output_retained",log.includes("sorryAx"),{admission:0});
  add("no_source_sorry_axiom_native_decide",!/\b(?:sorry|sorryAx|axiom|admit|native_decide)\b/.test(after));
  add("same_three_imports",eq(before.split("\n").filter(x=>x.startsWith("import ")),after.split("\n").filter(x=>x.startsWith("import "))));
  return {schema:"p196-source237repair01-focused-author-data-v1",
    status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_REQUIRED":"FAIL",
    count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
    declarations:b.map(d=>({name:d.name,kind:d.kind,private:d.private,header_exact:A[d.name].header===d.header,body_changed:A[d.name].body!==d.body})),
    scope:"Current four proof spans; historical full-literal authority reused through unchanged headers, definitions, public proof, full audit.",
    execution:{lean:0,native:0,provider:0,old108_source_suite:0,scalar_enumeration:0,ref_mutation:0},
    qualification:"Static author comparisons do not constitute kernel verification or independent review."};
}
