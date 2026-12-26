function verifyOriginal88PrefixAge(input) {
  const U = Function(input.utility_factory)();
  const P = Function(input.parser + ";return {declaration,parseExpression,flattenRight,maskComments};")();
  const checks = [];
  function ck(name, passed, detail) { checks.push({name,passed:!!passed,...(detail===undefined?{}:{detail})}); }
  function same(a,b) { return JSON.stringify(a)===JSON.stringify(b); }
  function id(raw) { return U.rawIdentity(U.utf8Encode(raw)); }
  const files = Object.fromEntries(input.files.map(f=>[f.role,f]));
  const source=files.source.content, audit=files.audit.content;
  const api=JSON.parse(files.api.content), closure=JSON.parse(files.closure.content);
  const contract=JSON.parse(files.contract.content), data=JSON.parse(files.data.content);
  const diagnostic=JSON.parse(files.diagnostic.content);
  for(const f of input.files) ck("whole_file_identity:"+f.role,
    same(id(f.content),{bytes:f.bytes,computed_git_blob:f.computed_git_blob,sha256:f.sha256}));
  ck("scope",same(api.scope,{new_modules:1,full_endpoints:3,arities:[0,6,18],explicit_arguments:24,closed_finite_rows:97,actual_computed_steps:96}));
  ck("source_pin",api.source.git_blob===id(source).computed_git_blob && api.source.bytes===id(source).bytes);
  ck("audit_pin",api.audit.git_blob===id(audit).computed_git_blob && api.audit.bytes===id(audit).bytes);
  ck("source_only",api.status==="SOURCE_ONLY_UNCOMPILED" && !contract.source_proof.lean_executed && !contract.source_proof.kernel_acceptance_claim);
  ck("source_has_no_admitted_proof",!/^\s*(?:axiom|sorry|admit)\b/m.test(P.maskComments(source)) && !/\b(?:native_decide|by_contra|norm_num)\b/.test(P.maskComments(source)));
  const actual=P.declaration(source,api.endpoints[2].name);
  const old=P.declaration(input.preparation_source,"original88_retained_target_canonical_preparation");
  ck("all_original18_callers_literal",same(actual.arguments,old.arguments) && actual.arguments.length===18);
  const oldFields=P.flattenRight(P.parseExpression(old.result).root,"∧");
  const newFields=P.flattenRight(P.parseExpression(actual.result).root,"∧");
  ck("all_eight_preparation_fields_literal",newFields.length===10 && same(oldFields.map(x=>x.raw),newFields.slice(0,8).map(x=>x.raw)));
  ck("two_actual_age_results",same(newFields.slice(8).map(x=>x.raw),["97 ≤ (t-14)+1","110 ≤ t"]));

  for (const e of api.endpoints) {
    const d=P.declaration(source,e.name);
    ck("public_header:"+e.name,d.header===e.full_header && same(d.arguments,e.arguments) && d.arguments.length===e.arity);
    ck("full_imported_example:"+e.name,audit.includes(e.full_example_header+" := by"));
    const call=e.qualified_name+(e.arguments.length?" "+e.arguments.map(a=>a.name).join(" "):"");
    ck("full_direct_application:"+e.name,audit.includes("exact "+call+"\n"));
    ck("axioms_command:"+e.name,audit.includes("#print axioms "+e.qualified_name) && source.includes("#print axioms "+e.name));
  }
  for (const n of ["early_word_certificate_implies_exclusion","original88_retained_target_canonical_preparation"]) {
    const a=P.declaration(input.preparation_source,n), b=P.declaration(source,n);
    ck("copied_helper_callers:"+n,same(a.arguments,b.arguments) && a.result===b.result);
    ck("copied_helper_proof:"+n,P.maskComments(a.proof).trim()===P.maskComments(b.proof).trim());
    ck("private_visibility:"+n,source.includes("private theorem "+n));
  }
  ck("canonical_no_new_time_assumption",source.includes("Canonical (orbit 196 ((t-14)+1)) x13") &&
     source.includes("canonical_next_no_overflow") && source.includes("value_congr") &&
     source.includes("_ = orbit 196 ((t-14)+1) := rfl"));
  ck("existing_uniqueness_only",source.includes("SevenColumnKernel.PalindromeBridge.canonical_unique hd hRow"));
  const ground=P.declaration(source,"actual196_early_head_four_word_certificate");
  ck("closed_finite_certificate",ground.arguments.length===0 && ground.result==="EarlyHeadFourWordCertificate earlyDigits" &&
    ground.proof.trim()===":= by\n  decide");
  ck("bounded_finite_quantifiers",source.includes("∀ n : Fin 97") && source.includes("∀ j : Fin (rows n).length") &&
    source.includes("= orbit 196 n.val") && source.includes("(rows n).length < 4 ∨"));
  ck("ordinary_kernel_options",source.includes("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem actual196_early_head_four_word_certificate"));
  ck("no_final_unproved_definition",!source.includes("def Original18PrefixAgeGoal") && !source.includes("Unproved final target"));
  ck("diagnostic_identity",id(files.diagnostic.content).computed_git_blob==="3a9138d5686ca24f8d669be957ffcbb7c2bab342");
  ck("exact97_diagnostic",diagnostic.full_values.length===97 && same(diagnostic.range,[0,96]) && same(diagnostic.hits,[]));
  const regenerated=Function(files.generator.content+";return buildOriginal196EarlyDigitRows;")()(diagnostic);
  ck("exact_digit_generator_reproduction",same(regenerated,data));
  const tableText="def earlyDigitRows : List (List Nat) :=\n  [\n"+
    data.rows.map((r,i)=>"    ["+r.digits.join(",")+"]"+(i===96?"":",")+" -- time "+r.k).join("\n")+"\n  ]";
  ck("whole97_digit_table_literal",source.includes(tableText));
  ck("finite_digit_selection",source.includes("def earlyDigits (n : Fin 97) : List Nat := earlyDigitRows.getD n.val []"));
  let previous=null;
  for (const row of data.rows) {
    const n=BigInt(row.decimal);
    const value=row.digits.reduce((s,d,j)=>s+BigInt(d)*10n**BigInt(j),0n);
    const predecessor=previous===null?196n:previous+BigInt([...previous.toString()].reverse().join(""));
    const expected=diagnostic.full_values[row.k];
    const cols=Array.from({length:Math.min(row.width,6)},(_,i)=>row.digits[i]+row.digits[row.width-1-i]);
    ck("exact_finite_row:"+row.k,row.k>=0 && row.k<97 && row.width===row.digits.length &&
      row.width===expected.width && row.digits.every(d=>Number.isInteger(d)&&0<=d&&d<=9) &&
      row.digits.at(-1)>0 && value===n && predecessor===n &&
      same(cols,expected.prefix) && (row.width<4||!same(cols.slice(0,4),[10,4,4,12])));
    previous=n;
  }

  ck("six_node_closed_dag",closure.module_count===6 && closure.project_edge_count===6 &&
     closure.topological_modules.length===6 && new Set(closure.topological_modules).size===6);
  let edgeCount=0;
  for(const row of closure.rows) {
    const raw=input.sources[row.module];
    ck("dependency_identity:"+row.module,typeof raw==="string" &&
      same(id(raw),{bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256}));
    const imports=[...raw.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]);
    ck("dependency_imports:"+row.module,same(imports,row.imports));
    for(const dep of imports.filter(x=>x.startsWith("P196"))) {
      edgeCount++;
      ck("topological_edge:"+row.module+"->"+dep,
        closure.topological_modules.indexOf(dep)>=0 &&
        closure.topological_modules.indexOf(dep)<closure.topological_modules.indexOf(row.module));
    }
  }
  ck("dag_edge_count",edgeCount===6);
  ck("single_selected_row_definition",id(input.sources["P196Research82.Source35OriginalRowIdentification"]).computed_git_blob===
    "820f9161294eb2400dc804a1ec668f3666795492" &&
    !Object.values(input.sources).some(s=>id(s).computed_git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"));
  const inverse=input.inverse;
  ck("eight_complete_inverse_pairs",inverse.pairs.length===8);
  let stages=0;
  for(const pair of inverse.pairs) {
    let fwd=pair.before;
    for(const stage of pair.stages) {
      stages++;
      ck("stage_before:"+pair.role+":"+stages,fwd.slice(stage.position,stage.position+stage.before.length)===stage.before);
      fwd=fwd.slice(0,stage.position)+stage.after+fwd.slice(stage.position+stage.before.length);
    }
    ck("whole_forward:"+pair.role,fwd===pair.after && fwd===files[pair.role].content);
    let rev=pair.after;
    for(const stage of [...pair.stages].reverse()) {
      ck("stage_after:"+pair.role+":"+stage.position,rev.slice(stage.position,stage.position+stage.after.length)===stage.after);
      rev=rev.slice(0,stage.position)+stage.before+rev.slice(stage.position+stage.after.length);
    }
    ck("whole_inverse:"+pair.role,rev===pair.before);
  }
  ck("nine_exact_edit_stages",stages===9);
  const oldSource=inverse.pairs.find(p=>p.role==="source").stages[0].after;
  const ann=inverse.pairs.find(p=>p.role==="source").stages[1];
  ck("annotation_only_correction",oldSource.split(ann.before).length===2 &&
    ann.after==="" && oldSource.replace(ann.before,"")===source &&
    id(oldSource).computed_git_blob==="3954c01ea7227dd5f3ab71a5c735ca3ffe6893c7" &&
    id(source).computed_git_blob==="cda85373a961e58e93dca6d3280027665973a498");
  for(const e of api.endpoints)
    ck("correction_preserves_public_header:"+e.name,
      P.declaration(oldSource,e.name).header===P.declaration(source,e.name).header);
  ck("all_actual18_guards_retained",actual.arguments.map(a=>a.name).join(",")==="t,K,e13,f13,u17c,v17c,w17c,H17c,x13,p14c,q15c,r16c,a17c,hK,hRows,he,hPrefix,hwOne");
  ck("no_caller_age_or_first_bit_zero",!actual.arguments.some(a=>a.type.includes("110 ≤ t")||a.type==="u17c = 0"));
  ck("fixed_runtime_scope_untouched",contract.preservation.frozen_standalone6_8_110_unchanged===true &&
    contract.boundaries.base===null && contract.boundaries.runtime===null);
  const failures=checks.filter(c=>!c.passed);
  return {schema:"p196-original88-prefix-age-author-checks-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY",
    count:checks.length,failed:failures.length,failures,checks,
    scope:{new_sources:1,full_endpoints:3,explicit_arguments:24,finite_rows:97,project_nodes:6,project_edges:6,inverse_pairs:8,inverse_stages:9},
    limitations:["No Lean, kernel replay, or native acceptance executed.",
      "The closed certificate is ordinary decide source and requires actual Lean checking.",
      "Only the exact97 saved prefix observations and generated full digits were evaluated in JavaScript.",
      "The original18 callers remain unchanged; no u17c=0 or time premise is added.",
      "Selected820f remains a separately reviewed dependency without a new native acceptance claim."]};
}
