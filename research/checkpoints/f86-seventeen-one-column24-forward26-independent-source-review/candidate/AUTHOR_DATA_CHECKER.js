function verifySeventeenOneForward26Source(files, H) {
  const records = [];
  const describe = value => {
    if (typeof value === "string" && value.length > 240) return {kind:"whole-text", ...H.fingerprint(value)};
    if (value && typeof value === "object" && H.canon(value).length > 600) return {kind:"canonical-json", ...H.fingerprint(H.canon(value))};
    return value;
  };
  const j = p => JSON.parse(files[p]);
  const eq = (name, actual, expected) => {
    const pass = H.canon(actual) === H.canon(expected);
    records.push({name, pass, actual:describe(actual), expected:describe(expected)});
    return pass;
  };
  const yes = (name, value) => eq(name, Boolean(value), true);
  function decl(source, name) {
    const m = new RegExp("^(?:private )?(?:theorem|def|abbrev) " + name + "(?=\\s|\\()", "m").exec(source);
    if (!m) throw Error("Missing declaration " + name);
    const tail = source.slice(m.index);
    const next = /\n(?=(?:private )?(?:theorem|def|abbrev) |#print axioms|end )/.exec(tail);
    return tail.slice(0, next ? next.index : tail.length).replace(/\n+$/, "") + "\n";
  }
  function typeOf(source, name) {
    const start = source.indexOf("theorem " + name);
    if (start < 0) throw Error("Missing theorem " + name);
    const after = start + ("theorem " + name).length;
    const end = source.indexOf(" := by\n", after);
    return source.slice(after, end);
  }
  function conclusion(source, name) {
    const d = decl(source, name), header = d.slice(0, d.indexOf(" := by"));
    const at = header.lastIndexOf(") :\n");
    if (at < 0) throw Error("Missing conclusion " + name);
    return header.slice(at + 5);
  }
  function strip(s) {
    s = s.trim();
    while (s[0] === "(" && s[s.length - 1] === ")") {
      let depth = 0, full = true;
      for (let i = 0; i < s.length; i++) {
        if (s[i] === "(") depth++;
        if (s[i] === ")") depth--;
        if (depth === 0 && i < s.length - 1) { full = false; break; }
      }
      if (!full) break;
      s = s.slice(1, -1).trim();
    }
    return s;
  }
  function split(s, token) {
    s = strip(s);
    let depth = 0, start = 0; const out = [];
    for (let i = 0; i < s.length; i++) {
      if (s[i] === "(") depth++;
      else if (s[i] === ")") depth--;
      else if (depth === 0 && s.slice(i, i + token.length) === token) {
        out.push(s.slice(start, i).trim()); start = i + token.length; i += token.length - 1;
      }
    }
    out.push(s.slice(start).trim()); return out;
  }
  const compact = s => strip(s).replace(/\s+/g, "");
  const recipe = j("AUTHOR_DATA_INPUT_RECIPE.json");
  for (const r of recipe.inputs) {
    yes("input:" + r.path + ":present", typeof files[r.path] === "string");
    const fp = H.fingerprint(files[r.path]);
    for (const k of ["bytes", "sha256", "git_blob_sha1"]) eq("input:" + r.path + ":" + k, fp[k], r[k]);
  }
  const types = j("PUBLIC_TYPES.json"), comp = j("PUBLIC_COMPOSITION.json");
  const scope = j("SOURCE_SCOPE.json"), copies = j("EXACT_PRIVATE_COPIES.json");
  const closure = j("EXACT_SOURCE_CLOSURE.json"), components = j("COMPONENT_EVIDENCE_BINDINGS.json");
  const proofMeta = j("NEW_PROOF_BINDINGS.json"), deps = j("CURRENT_DEPENDENCY_RESOLUTION.json");
  const sourcePath = recipe.source, source = files[sourcePath], audit = files["draft/FullTypeAudit.lean.txt"];
  const ep = types.endpoint.slice(types.endpoint.lastIndexOf(".") + 1);
  const srcType = typeOf(source, ep);
  const auditType = audit.slice(audit.indexOf("example") + 7, audit.indexOf(" := by\n", audit.indexOf("example")));
  eq("source:whole-pin", H.fingerprint(source), types.source);
  eq("audit:whole-pin", H.fingerprint(audit), types.audit);
  eq("source:complete-type", srcType, types.complete_source_type);
  eq("source:full-type-alias", types.full_type, srcType);
  eq("audit:complete-literal-type", auditType, types.complete_literal_audit_type);
  eq("audit:full-literal-alias", types.full_literal_type, auditType);
  const parentTypes = j(comp.parent.public_types);
  const parentSource = files[comp.parent.source], parentAudit = files[comp.parent.audit];
  eq("parent:source-type", typeOf(parentSource, parentTypes.endpoint.slice(parentTypes.endpoint.lastIndexOf(".") + 1)), parentTypes.complete_source_type);
  eq("parent:literal-type", parentAudit.slice(parentAudit.indexOf("example") + 7, parentAudit.indexOf(" := by\n", parentAudit.indexOf("example"))), parentTypes.complete_literal_audit_type);
  eq("parent:telescope", types.public_telescope, parentTypes.public_telescope);
  eq("parent:source-prefix", parentTypes.complete_source_type.slice(0, comp.original_prefix.length), comp.original_prefix);
  eq("parent:literal-prefix", parentTypes.complete_literal_audit_type.slice(0, comp.original_prefix.length), comp.original_prefix);
  eq("source:whole-parent-conclusion", comp.entire_parent_source_conclusion, parentTypes.complete_source_type.slice(comp.original_prefix.length));
  eq("audit:whole-parent-literal-conclusion", comp.entire_parent_literal_conclusion, parentTypes.complete_literal_audit_type.slice(comp.original_prefix.length));
  eq("source:exact-additive-type", srcType, comp.original_prefix + "    (\n" + comp.entire_parent_source_conclusion + "\n    ) ∧\n" + comp.current_guarded_appendix);
  eq("audit:exact-additive-literal-type", auditType, comp.original_prefix + "    (\n" + comp.entire_parent_literal_conclusion + "\n    ) ∧\n" + comp.current_guarded_appendix);
  yes("audit:source-and-literal-remain-distinct", srcType !== auditType);
  for (const alias of ["NineteenSupport", "NinePlateau", "TwentiethMiddleRows"]) eq("audit:expanded-" + alias, auditType.includes(alias), false);
  eq("scope:original-counts", [types.original_binders, types.original_premises, types.conclusion_implications, types.new_public_premises], [17,14,5,0]);
  let depth = 0, binderCount = 0;
  for (const c of types.public_telescope) { if (c === "(") { if (depth === 0) binderCount++; depth++; } if (c === ")") depth--; }
  eq("scope:actual-telescope-binders", binderCount, 17);
  eq("scope:telescope-balance", depth, 0);
  eq("scope:source-imports", [...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]), closure.sole_current_import);
  eq("scope:audit-imports", [...audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]), [types.module]);
  eq("scope:public-declarations", [...source.matchAll(/^theorem (\S+)/gm)].map(m=>m[1]), [ep]);
  eq("scope:private-declarations", [...source.matchAll(/^private theorem (\S+)/gm)].length, 21);
  eq("scope:copied-count", copies.count, 21);
  eq("scope:visibility-only-count", copies.rows.filter(r=>r.visibility_only).length, 9);
  for (const r of copies.rows) {
    eq("copy:" + r.name + ":provider-span", decl(files[r.provider], r.name), r.before);
    eq("copy:" + r.name + ":current-span", decl(source, r.name), r.after);
    eq("copy:" + r.name + ":only-private-visibility", r.after, r.before.startsWith("private ") ? r.before : "private " + r.before);
    eq("copy:" + r.name + ":before-pin", H.fingerprint(r.before), r.before_pin);
    eq("copy:" + r.name + ":after-pin", H.fingerprint(r.after), r.after_pin);
  }
  const forbidden = /\b(?:sorry|admit|axiom|unsafe|implemented_by|native_decide|bv_decide)\b|#eval|#reduce/;
  eq("source:no-forbidden-proof-terms", forbidden.test(source), false);
  eq("audit:no-forbidden-proof-terms", forbidden.test(audit), false);
  for (const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"]) yes("source:option:" + option, source.includes(option));
  const proofStart = source.indexOf(" := by\n", source.indexOf("theorem " + ep)) + " := by\n".length;
  const proofEnd = source.indexOf("\n#print axioms", proofStart);
  const proof = source.slice(proofStart, proofEnd);
  eq("composition:exact-public-proof", proof, comp.public_proof);
  eq("composition:public-proof-binding", proof, proofMeta.new_public_proof.body);
  eq("composition:proof-pin", H.fingerprint(proof), comp.public_proof_pin);
  eq("composition:no-public-omega", (proof.match(/\bomega\b/g)||[]).length, 0);
  yes("composition:parent-exact-application", proof.includes(proofMeta.new_public_proof.direct_parent_application + "\n      t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree\n      hUfour hUfive hUseven hUeight hUnine"));
  yes("composition:same-witness-constructor", proof.includes("⟨hNotFive, hNotNine, hNotFourteen, a, p, V, W, hBody, ?_⟩"));
  eq("composition:inherited-guards", comp.guards.inherited.length, 9);
  eq("composition:column25-guard", comp.guards.column25, "Q (columnSum d L) L 23 = 1");
  eq("composition:column26-guards", comp.guards.column26, ["Q (columnSum d L) L 24 = 9","Q (columnSum d L) L 25 = 9"]);
  const exists = "∃ (a p : Nat → Nat) (V W : Nat),\n";
  const at = comp.parent_guarded_appendix.indexOf(exists) + exists.length;
  eq("composition:entire-parent-witness-body", comp.parent_same_witness_body, comp.parent_guarded_appendix.slice(at,-1));
  yes("composition:parent-witness-retained-in-new-appendix", comp.current_guarded_appendix.includes("        (\n" + comp.parent_same_witness_body + "\n        ) ∧"));
  const body = split(comp.parent_same_witness_body,"∧");
  eq("projection:parent-body-pair", body.length, 2);
  const oldBody = split(body[0],"∧"), frame=split(oldBody[0],"∧"), mirror=split(oldBody[1],"∧");
  eq("projection:old-body-four",oldBody.length,4);
  eq("projection:frame-seventeen",frame.length,17);
  eq("projection:mirror-thirteen",mirror.length,13);
  eq("projection:A0",compact(mirror[0]),"columnSumaV0=9");
  const rows23=split(oldBody[3],"∨");
  eq("projection:old-eleven-rows",rows23.length,11);
  const expected23=[1,2,6,7,8,10,11,12,15,16,17];
  rows23.forEach((r,i)=>eq("projection:Q23-row:"+i,compact(split(r,"∧")[4]),"Q(columnSumdL)L23="+expected23[i]));
  eq("projection:first-R23",compact(split(rows23[0],"∧")[3]),"R(columnSumdL)L23=0");
  const g25=conclusion(files["reference/HISTORY25_SOURCE.lean.txt"],"same_one_correlated25");
  const g26=conclusion(files["reference/COLUMN26_SOURCE.lean.txt"],"same_nine_nine_forward26_seven_rows");
  eq("ports:column25-exact-provider-conclusion",comp.column25_generic_conclusion,g25);
  eq("ports:column26-exact-provider-conclusion",comp.column26_generic_conclusion,g26);
  const instantiate=s=>s.replace(/\bA\b/g,"(columnSum a V)").replace(/\bP\b/g,"(columnSum p W)").replace(/\bU\b/g,"(columnSum d L)");
  eq("ports:column25-exact-instantiation",comp.column25_instantiated_conclusion,instantiate(g25));
  eq("ports:column26-exact-instantiation",comp.column26_instantiated_conclusion,instantiate(g26));
  yes("ports:column25-current-appendix",comp.current_guarded_appendix.includes(comp.column25_instantiated_conclusion));
  yes("ports:column26-current-appendix",comp.current_guarded_appendix.includes(comp.column26_instantiated_conclusion));
  const fields25=split(g25,"∧"),rows25=split(fields25[5],"∨");
  eq("projection:column25-six-fields",fields25.length,6);
  eq("projection:column25-two-rows",rows25.length,2);
  rows25.forEach((r,i)=>eq("projection:column25-row-fields:"+i,split(r,"∧").length,9));
  eq("projection:column25-second-Q",compact(split(rows25[1],"∧")[5]),"QUL25=1+carry(RUL)(L-26)");
  eq("projection:column25-first-P24",compact(split(rows25[0],"∧")[0]),"P24=7");
  const rows26=split(g26,"∨"),expected26=[[1,4,9,9,1,0,1],[2,6,14,9,1,1,1],[3,8,17,14,1,0,0],[3,8,17,15,1,0,1],[3,8,18,16,1,1,0],[4,9,9,9,0,0,1],[9,9,9,9,0,0,1]];
  eq("projection:column26-seven-rows",rows26.length,7);
  rows26.forEach((r,i)=>{
    const f=split(r,"∧");
    eq("projection:column26-row-fields:"+i,f.length,7);
    eq("projection:column26-values:"+i,f.map(x=>Number(/=\s*(\d+)\s*$/.exec(x)?.[1])),expected26[i]);
  });
  yes("core-api:exact-primary-header",files[proofMeta.new_core_api.file].includes(proofMeta.new_core_api.header));
  eq("core-api:complete-primary-pin",H.fingerprint(files[proofMeta.new_core_api.file]),proofMeta.new_core_api.source);
  yes("core-api:exact-bound-use",proof.includes("Nat.add_le_add_left hBit 1"));
  for(const c of components.rows) {
    const ver=j(c.verification_file),sc=j(c.scope_file),rb=j(c.readback_file);
    eq("component:"+c.key+":source",H.fingerprint(files[c.reference_source]),ver.source);
    eq("component:"+c.key+":audit",H.fingerprint(files[c.reference_audit]),ver.audit);
    eq("component:"+c.key+":scope-source",sc.source,ver.source);
    eq("component:"+c.key+":scope-audit",sc.audit,ver.audit);
    eq("component:"+c.key+":same-object",sc.object,ver.object);
    eq("component:"+c.key+":stages",ver.stages.map(x=>x.stage),["compile","official_replay","imported_audit"]);
    yes("component:"+c.key+":saved-three-PASS",ver.stages.every(x=>x.returncode===0&&x.timed_out===false));
    yes("component:"+c.key+":same-object-each-stage",ver.stages.every(x=>H.canon(x.object)===H.canon(ver.object)));
    yes("component:"+c.key+":standard-axioms-only",ver.axioms.every(x=>["propext","Quot.sound","Classical.choice"].includes(x)));
    eq("component:"+c.key+":publication-commit",rb.publication.commit,c.commit);
    eq("component:"+c.key+":publication-root",rb.publication.root,c.root);
    eq("component:"+c.key+":root-readback-status",rb.status,"PASS_ROOT_WHOLE_PUBLICATION_READBACK");
    eq("component:"+c.key+":current-reruns",c.current_lane_lean_executions,0);
  }
  for(const r of components.body_readback_joins) {
    const c=components.rows.find(x=>x.key===r.provider),rb=j(c.readback_file),actual=rb.readbacks.find(x=>x.path===r.path);
    yes("component-readback:"+r.provider+"/"+r.path,Boolean(actual)&&actual.whole_exact===true&&actual.bytes===r.pin.bytes&&actual.sha256===r.pin.sha256&&actual.git_blob_sha1===r.pin.git_blob_sha1);
  }
  const parentGraph=j("parent/EXACT_SOURCE_CLOSURE.json");
  const expectedGraph=JSON.parse(JSON.stringify(parentGraph.graph)); expectedGraph[types.module]=[closure.sole_current_import[0]];
  eq("graph:exact-one-edge-extension",closure.graph,expectedGraph);
  eq("graph:nodes",Object.keys(closure.graph).length,72);
  eq("graph:project-edges",Object.values(closure.graph).flat().filter(x=>x!=="Std").length,109);
  eq("graph:standard-edges",Object.values(closure.graph).flat().filter(x=>x==="Std").length,5);
  const seen=new Set(),visit=x=>{if(x==="Std"||seen.has(x))return;seen.add(x);for(const y of closure.graph[x]||[])visit(y);};visit(types.module);
  eq("graph:all-current-nodes-reachable",seen.size,72);
  eq("graph:historical-source-basis",[closure.accepted_inputs,closure.pending_suppliers.length,closure.target_modules],[62,9,1]);
  eq("graph:latest-global-admission-inferred",deps.latest_global_admission_inferred,false);
  eq("scope:current-executions",Object.values(scope.execution),Object.values(scope.execution).map(()=>0));
  eq("scope:native-acceptance",scope.native_acceptance,false);
  eq("scope:source-approval",scope.source_approval,null);
  eq("scope:control-approval",scope.control_approval,null);
  eq("scope:P196",scope.P196,"UNDECIDED");
  const failed=records.filter(x=>!x.pass).length;
  return {schema:"P196.SeventeenOneForward26.AuthorData.v1",status:failed?"FAIL_SOURCE_ONLY_AUTHOR_DATA":"PASS_SOURCE_ONLY_AUTHOR_DATA",check_count:records.length,failed,records,source:H.fingerprint(source),audit:H.fingerprint(audit),scope:{original_binders:17,original_premises:14,conclusion_implications:5,new_public_premises:0,private_copies:21,new_public_proofs:1,column25_alternatives:2,column26_rows:7},execution:scope.execution,qualification:"Text/provenance DATA only. No full-source or provider Lean execution, native acceptance, binary decode, historical-suite rerun, branch exclusion or P196 decision."};
}