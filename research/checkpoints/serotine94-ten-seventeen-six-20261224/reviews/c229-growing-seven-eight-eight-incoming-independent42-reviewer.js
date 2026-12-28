function reviewGrowingSevenEightEight(raw, source, audit, basisRaw, H) {
  const c=JSON.parse(raw), basis=JSON.parse(basisRaw), out=[];
  function check(name, pass) { out.push({name,pass:Boolean(pass)}); }
  function identity(text,p) { return H.git(text)===p.blob && H.bytes(text)===p.bytes && H.sha256(text)===p.sha256; }
  function norm(s) { return s.replace(/\s+/g," ").trim(); }
  function inputs(header) {
    const s=header.replace(/^(?:theorem\s+\S+|example)/,""), names=[];let i=0;
    while(i<s.length){if(s[i]===":")break;if(s[i]!=="("){i++;continue;}let depth=1,j=i+1;for(;j<s.length&&depth;j++){if(s[j]==="(")depth++;if(s[j]===")")depth--;}if(depth)throw Error("binder");const b=s.slice(i+1,j-1);names.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));i=j;}return names;
  }
  const pin={blob:"a7237880bf867862c0adb392baed2c00cbf80def",bytes:286233,sha256:"aad268f9f1d15aeb2ebed298277acab3e87ccc339c730867a230d42ef7ab1966"};
  check("complete subject contract identity",identity(raw,pin));
  check("complete source standalone identity",identity(source,c.source));
  check("complete audit standalone identity",identity(audit,c.audit));
  check("embedded source/audit literal standalone",source===c.complete_source&&audit===c.complete_audit);
  check("complete original-basis identity",identity(basisRaw,c.basis_pin));
  check("exact three original descriptors retained",JSON.stringify(c.accepted_original_imports)===JSON.stringify(basis.accepted_original_imports));
  check("exact source/object bindings retained",JSON.stringify(c.exact_source_object_bindings)===JSON.stringify(basis.exact_source_object_bindings));
  check("whole restoration contexts retained",JSON.stringify(c.preserved_restoration_contexts)===JSON.stringify(basis.preserved_restoration_contexts));
  const ctx=c.complete_source_context;
  check("four complete source identities",ctx.length===4&&ctx.every(r=>identity(r.complete_text,r.pin)));
  check("same three original source records",ctx.slice(0,3).every(r=>{const q=basis.complete_source_context.find(x=>x.module===r.module);return q&&q.pin.blob===r.pin.blob&&q.complete_text===r.complete_text;}));
  check("new source is final context record",ctx[3].module===c.module&&ctx[3].pin.blob===c.source.blob&&ctx[3].complete_text===source);
  const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  check("literal direct imports",ctx.every(r=>JSON.stringify(imports(r.complete_text))===JSON.stringify(r.direct_imports)));
  const edges=ctx.flatMap(r=>r.direct_imports.filter(x=>x!=="Std").map(x=>[r.module,x]));
  check("minimal four exact project edges",edges.length===4&&JSON.stringify(edges)===JSON.stringify(c.literal_import_graph));
  check("only accepted project dependencies",imports(source).length===2&&imports(source).every(m=>ctx.slice(0,3).some(r=>r.module===m)));
  check("one public theorem/two private proofs/one definition",(source.match(/^theorem /gm)||[]).length===1&&(source.match(/^private theorem /gm)||[]).length===2&&(source.match(/^def /gm)||[]).length===1);
  check("safe literal options only",JSON.stringify(source.match(/^set_option.*$/gm))===JSON.stringify(["set_option autoImplicit false","set_option Elab.async false"]));
  check("no new trust or resource options",!/\b(sorry|admit|native_decide)\b|^axiom |^set_option (?:maxHeartbeats|maxRecDepth)/m.test(source));
  const api=c.public_interfaces[0], order=["c","b","LC","LB","haC","cb","prefixB","grows"];
  check("single exact full8 interface",c.public_interfaces.length===1&&inputs(api.complete_source_header).length===8&&JSON.stringify(inputs(api.complete_source_header))===JSON.stringify(order));
  check("public header exact in source",source.includes(api.complete_source_header+" := by"));
  check("public audit type exact",norm(api.complete_source_header.replace("theorem "+api.short_name,"example"))===norm(api.complete_audit_header)&&audit.includes(api.complete_audit_header));
  check("ordered qualified audit application",norm(audit).includes(api.complete_audit_application));
  check("qualified axiom query exact",audit.includes(api.qualified_axiom_query)&&(audit.match(/^#print axioms /gm)||[]).length===1);
  check("one audit example",(audit.match(/^example /gm)||[]).length===1);
  check("caller has no fourth/clock/source-fit premise",!api.complete_source_header.includes("4 ≤")&&!api.complete_source_header.includes("clock")&&!api.complete_source_header.includes("c 3 ="));
  check("full original input fields retained",source.includes("Admissible LC c ∧ PhysicalStep c b LC LB ∧\n  Prefix b LB 7 8 8 ∧ carry c LC = 1"));
  check("derived width and full correlated source prefix retained",source.includes("3 ≤ LC ∧ LB = LC + 1 ∧\n  Prefix c LC 16 (1 + 9 * carry c 2) (7 + 9 * carry c 3)"));
  check("all three reflected/low conclusions retained",source.includes("carry c 1 = 1 ∧\n  carry c (LC - 1) = carry c 2 ∧\n  carry c (LC - 2) = carry c 3"));
  check("both low bits and free high3 bounded",source.includes("carry c 2 ≤ 1 ∧ carry c 3 ≤ 1 ∧ carry c (LC - 3) ≤ 1"));
  const helper=source.slice(source.indexOf("private theorem reflected_bit_matches"),source.indexOf("private theorem input_fits_three"));
  check("scalar helper retains both actual quotient and emission",helper.includes("(high : H = (X + J) / 10)")&&helper.includes("(sum : X + H = N + 10 * K)")&&helper.includes("H = K ∧ X = N + 9 * K"));
  check("scalar helper both bit arms retained",helper.includes("rcases cases with zero | one")&&helper.includes("have hZero : H = 0")&&helper.includes("have hOne : H = 1"));
  check("source fit derived before local/map access",source.indexOf("obtain ⟨fit, width⟩")<source.indexOf("have f0 :=")&&source.includes("have haB := physical_step_admissible c b LC LB haC cb"));
  check("width3 target symmetry contradiction uses actual endpoints",source.includes("have equality : b 0 = b 2")&&source.includes("have first := prefixB.2.1")&&source.includes("have third := prefixB.2.2.2"));
  check("three fitted local-facts applications",[0,1,2].every(i=>source.includes("local_facts c LC "+i+" haC (by omega)")));
  check("outer growing and true high quotient both retained",source.includes("have highZero : 1 = (c 0 + carry c (LC - 1)) / 10")&&source.includes("next_column_overflow_outer c LC haC.1 grows"));
  check("both exact reflected offsets normalized",source.includes("LC - 1 - 1 = LC - 2")&&source.includes("LC - 1 - 2 = LC - 3"));
  check("correct high1 recurrence uses c1",source.includes("have highOne : carry c (LC - 1) =\n      (c 1 + carry c (LC - 2)) / 10"));
  check("correct high2 recurrence uses c2",source.includes("have highTwo : carry c (LC - 2) =\n      (c 2 + carry c (LC - 3)) / 10"));
  check("second and third use same growing interior API",[1,2].every(i=>source.includes("next_column_overflow_interior c LC "+i)));
  check("both scalar calls preserve positional bit inputs",source.includes("(carry c (LC - 1)) (carry c 2) 1")&&source.includes("highTwoBound f1.low_out_le highOne secondSum")&&source.includes("(carry c (LC - 2)) (carry c 3) 7")&&source.includes("highThreeBound f2.low_out_le highTwo thirdSum"));
  check("exact final constructor preserves all thirteen fields",source.includes("exact ⟨haC, cb, prefixB, grows, fit, width,\n    ⟨fit, head, second.2, third.2⟩,\n    lowOneValue, second.1, third.1,\n    f1.low_out_le, f2.low_out_le, highThreeBound⟩"));
  check("original source/object joins independently match",c.exact_source_object_bindings.every(x=>{const r=ctx.find(y=>y.module===x.module),d=c.accepted_original_imports.find(y=>y.module===x.module);return r&&d&&r.pin.sha256===x.original_source.sha256&&r.pin.bytes===x.original_source.bytes&&JSON.stringify(d.source)===JSON.stringify(x.original_source)&&JSON.stringify(d.object)===JSON.stringify(x.original_object);}));
  check("rejected guess is not operative",c.rejected_preliminary_argument.includes("rejected before source")&&!source.includes("Prefix c LC 16 10 6"));
  return {checks:out,check_count:out.length,all_pass:out.every(x=>x.pass)};
}
