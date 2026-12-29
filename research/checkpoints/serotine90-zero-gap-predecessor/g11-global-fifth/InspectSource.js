function inspectG11Global(I) {
  const checks = [];
  const ck = (name, pass, detail) => checks.push({name, pass: !!pass, detail});
  const body = name => I.bodies[name].body;
  const raw = body("raw"), act = body("actual");
  function header(s, name) {
    const p = s.indexOf("theorem " + name);
    if (p < 0) throw Error("missing theorem " + name);
    const a = p + ("theorem " + name).length;
    const b = s.indexOf(" := by\n", a);
    if (b < 0) throw Error("missing proof");
    return s.slice(a, b);
  }
  function splitType(h) {
    let d = 0;
    for (let j = 0; j < h.length; j++) {
      if (h[j] === "(" || h[j] === "{" || h[j] === "[") d++;
      if (h[j] === ")" || h[j] === "}" || h[j] === "]") d--;
      if (h[j] === ":" && d === 0) return {parameters:h.slice(0,j).trimEnd(), result:h.slice(j+1), separator:j};
    }
    throw Error("no result separator");
  }
  function arity(h) {
    const p = splitType(h).parameters;
    let d=0,a=0,n=0;
    for(let j=0;j<p.length;j++){
      if(p[j]==="("){if(d===0)a=j+1;d++;}
      else if(p[j]===")"){d--;if(d===0){const t=p.slice(a,j);n+=t.slice(0,t.indexOf(":")).trim().split(/\s+/).length;}}
    }
    return n;
  }
  function examples(a) {
    const out=[],rx=/^example/gm;let m;
    while((m=rx.exec(a))){const start=m.index+"example".length;const end=a.indexOf(" :=\n",start);if(end<0)throw Error("audit proof");out.push(a.slice(start,end));}
    return out;
  }
  function defBody(s,start,end) {
    const a=s.indexOf(start);if(a<0)throw Error("def start");const b=s.indexOf(end,a+start.length);if(b<0)throw Error("def end");
    return s.slice(a+start.length,b).trim();
  }
  const hs=header(raw,"eleven_global_fifth_scalars");
  const hp=header(raw,"physical_terminal_eleven_global_fifth");
  const ha=header(act,"actual196000_terminal100_eleven_global_fifth");
  const oldh=header(body("prior_actual"),"actual196000_terminal100_eleven_terminal_fifth");
  const es=examples(body("raw_audit")),ea=examples(body("actual_audit"));
  ck("three_full_arities",arity(hs)===18&&arity(hp)===15&&arity(ha)===23,[arity(hs),arity(hp),arity(ha)]);
  ck("six_imported_examples",es.length===4&&ea.length===2,[es.length,ea.length]);
  ck("scalar_named_full_contract",es[0]===hs,hs.length);
  ck("physical_named_full_contract",es[2]===hp,hp.length);
  ck("actual_named_full_contract",ea[0]===ha,ha.length);
  const sb=defBody(raw,"def ElevenGlobalFifthScalars (g e b d x y z w : Nat) : Prop :=\n","\nprivate theorem coefficient_cases");
  const rb=defBody(raw,"def ElevenGlobalFifthResult (g d : Nat → Nat) (N : Nat) : Prop :=\n","\nprivate theorem active_columns");
  const ob=defBody(body("prior_raw"),"def ElevenTerminalPorts (g d : Nat → Nat) (N : Nat) : Prop :=\n","\nprivate theorem");
  ck("exact_selected_definition_bodies",sb===I.new_definition_bodies.scalar&&rb===I.new_definition_bodies.result&&ob===I.new_definition_bodies.prior_ports);
  const sl="(fun (g e b d x y z w : Nat) =>\n  "+sb+")";
  const ol="(fun (g d : Nat → Nat) (N : Nat) =>\n  "+ob+")";
  const rl="(fun (g d : Nat → Nat) (N : Nat) =>\n  "+rb.replace("ElevenGlobalFifthScalars",sl)+")";
  ck("scalar_expanded_full_contract",es[1]===hs.replace("ElevenGlobalFifthScalars",sl));
  ck("physical_expanded_full_contract",es[3]===hp.replaceAll("ElevenTerminalPorts",ol).replace("ElevenGlobalFifthResult",rl));
  ck("literal_prior_named_header",oldh===I.prior_named_header);
  const oldp=splitType(oldh),oldresult=oldp.result.trim();
  const newp=splitType(ha);
  ck("only_palindrome_input_added",newp.parameters===oldp.parameters+"\n    (hpal : Palindrome (orbit 196 (T + 1)))");
  ck("whole_prior_original22_result_retained",newp.result.startsWith("\n    ("+oldresult+") ∧"));
  const oldExpandedResult=splitType(I.prior_expanded_header).result.replace(/^\n/,"");
  const expectedExpanded=ha.replace(oldresult,oldExpandedResult).replace("ElevenGlobalFifthResult",rl);
  ck("actual_expanded_full_contract",ea[1]===expectedExpanded,expectedExpanded.length);
  ck("entire_expanded_prior_parent_literal",ea[1].includes(oldExpandedResult),oldExpandedResult.length);
  ck("global_all_low_api_original_input",act.includes("terminal_fourth_low_of_global_hit\n    T L W Z p g d hd hPrevious hFlat hpal"));
  ck("new_D4_bound_derived_no_input",!newp.parameters.includes("hD4")&&act.includes("hLow.2).2"));
  ck("same_supplied_map_at_four",act.includes("hPrevious.2.1.2.2.1 4 h4Z")&&act.includes("change (iterPairs q W 3).2 4 = columnSum d Z 4 at hm"));
  ck("same_G_E_B_mode_ports",act.includes("hFlags.1")&&act.includes("hFlags.2.1")&&act.includes("physical_terminal_eleven_global_fifth\n    (columnSum g W) (columnSum d Z) W"));
  ck("whole_old_physical_ports_retained",hp.endsWith("ElevenTerminalPorts g d N ∧ ElevenGlobalFifthResult g d N")&&raw.includes("exact ⟨hOld, hLowG4"));
  ck("explicit_raw_low_D4_premise",hp.includes("(hD4 : d 4 ≤ 9)"));
  ck("exact_existing_bit_api",body("bit_cases_supplier").includes("theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1")&&raw.includes("rcases bit_cases x hx")&&raw.includes("rcases bit_cases y hy")&&raw.includes("rcases bit_cases z hz"));
  const fp=I.foundation.types;
  ck("folded_API_names_and_indices",fp.folded_carry_transition.includes("carry q (L - i)")&&fp.folded_delay_update.includes("extended q L (L - (i + 1))")&&fp.folded_emission_no_overflow.includes("q (L - 1 - i)"));
  const publicRaw=raw.slice(raw.indexOf("theorem eleven_global_fifth_scalars"));
  const physicalProof=raw.slice(raw.indexOf(" := by\n",raw.indexOf("theorem physical_terminal_eleven_global_fifth")));
  const actualProof=act.slice(act.indexOf(" := by\n",act.indexOf("theorem actual196000")));
  ck("public_solver_zero",!physicalProof.includes("omega")&&!actualProof.includes("omega")&&!publicRaw.slice(0,publicRaw.indexOf("\ndef ElevenGlobalFifthResult")).includes("omega"));
  ck("no_placeholders_or_new_axioms",![raw,act,body("raw_audit"),body("actual_audit")].some(s=>/\b(sorry|admit)\b|^\s*(axiom|unsafe|opaque)\s/m.test(s)));
  ck("unchanged_declared_source_limits",[raw,act,body("raw_audit"),body("actual_audit")].every(s=>s.includes("set_option maxHeartbeats 400000")&&s.includes("set_option maxRecDepth 10000")));
  const rows=[];
  for(let g=0;g<=18;g++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++){
    const back4=Math.floor((g+x)/10),e=(g+1)%10+(11+back4)%10,reverseE4=Math.floor((e+y)/10);
    const b=e%10+(e+y)%10,w=Math.floor((b+z)/10),d=b%10+(b+z)%10;
    if(reverseE4===0&&d<=9)rows.push({g,x,y,z,back4,e,b,d,w,reverseE4});
  }
  ck("original_54_rows_exact",JSON.stringify(rows)===JSON.stringify(I.original_data.body.rows),rows.length);
  const allowed=[...new Set(rows.map(r=>r.g))];
  ck("exact_allowed_G4_set",JSON.stringify(allowed)==="[0,2,3,4,5,9,11,12,13,14]",allowed);
  function implication(a,b){return !a||b;}
  const valid=rows.every(r=>{
    const {g,e,b,d,x,y,z,w}=r;
    return (w===0)===(g===0||g===9) && w<=1 &&
      implication(g===0,y===0&&e===2&&b===4&&d===8+z) &&
      implication(g===9,(x===0&&e===1&&b===2+y&&d===4+2*y+z)||(x===1&&y===0&&e===2&&b===4&&d===8+z)) &&
      implication(g===2||g===11,y===1&&z===1&&e===4&&b===9&&d===9) &&
      implication(g===3||g===12,e===5&&b===10+y&&d===2*y+z) &&
      implication(g===4||g===13,e===6&&b===12+y&&d===4+2*y+z) &&
      implication(g===5||g===14,y===0&&e===7&&b===14&&d===8+z);
  });
  ck("all_nine_scalar_clauses_on_original_rows",valid);
  ck("D3_eight_correlation_same_inner_carry",rows.every(r=>(8+r.w===8)===(r.g===0||r.g===9))&&rb.includes("(d 3 = 8 ↔ g 4 = 0 ∨ g 4 = 9)"));
  ck("correct_expanded_audit_namespace_imports",body("actual_audit").includes("open P196.Direct196Nongrowth.Earlier000SecondColumn")&&body("actual_audit").includes("open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar")&&body("actual_audit").includes("open P196.Direct196Nongrowth.Earlier000NineFourthScalar"));
  ck("three_public_axiom_prints",/\n#print axioms eleven_global_fifth_scalars\n/.test(raw)&&/\n#print axioms physical_terminal_eleven_global_fifth\n/.test(raw)&&/\n#print axioms actual196000_terminal100_eleven_global_fifth\n/.test(act));
  return {schema:"p196.g11-global-fifth-first-source-comparison.v1",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,finite_parameter_states:152,survivors:rows.length,lean_parser_calls:0,native_calls:0,provider_rebuilds:0,provider_replays:0};
}
