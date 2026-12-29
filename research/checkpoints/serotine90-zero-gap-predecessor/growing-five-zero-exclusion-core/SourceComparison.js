function checkGrowingFiveZero437(input,U) {
  const checks=[];
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
  const get=role=>input.pool[input.role_refs[role]];
  for(const [role,sha] of Object.entries(input.role_refs)){
    const x=get(role),r=U.rawIdentity(U.utf8Encode(x.body,33554432));
    check("whole identity: "+role,r.computed_git_blob===sha&&r.bytes===x.record.bytes&&r.sha256===x.record.sha256,r);
  }
  const S=get("source").body,A=get("audit").body,F=get("foundation").body,P=get("prefix_obstruction").body;
  const map=JSON.parse(get("operand_map").body),inv=JSON.parse(get("creation_inverse").body);
  const first=JSON.parse(get("first_complete").body),manual=JSON.parse(get("manual").body);
  const norm=s=>s.replace(/\s+/g," ").trim();
  const header=name=>{const p=S.indexOf("theorem "+name);if(p<0)throw Error("missing declaration "+name);const e=S.indexOf(" := by",p);if(e<0)throw Error("missing proof boundary "+name);return S.slice(p,e);};
  const raw=header("five_zero_output_nongrowing"),can=header("canonical_five_zero_predecessor_nongrowing");
  const args=h=>[...h.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  const examples=[...A.matchAll(/example([\s\S]*?) := by/g)].map(m=>m[1]);
  check("selected pair identities",input.role_refs.source==="d9741b7660e589477994dcd8c16214ae4ae8c7c2"&&input.role_refs.audit==="413ef5735b6d974ab046c3f3cf346c22c299f054",{source:input.role_refs.source,audit:input.role_refs.audit});
  check("minimal canonical provider import",S.startsWith("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n")&&P.startsWith("import P196.Foundations.LychrelDigitSums\n")&&[...S.matchAll(/^import /gm)].length===1,"Exact canonical-provider route");
  check("explicit reflected namespace",S.includes("  DecimalZeroGap\n")&&F.includes("namespace DecimalZeroGap")&&F.includes("theorem next_zero_overflow"),"No inferred implicit namespace");
  check("raw exact full6",JSON.stringify(args(raw))===JSON.stringify(map.raw.arguments)&&args(raw).length===6&&raw===map.raw.header,args(raw));
  check("canonical exact full12",JSON.stringify(args(can))===JSON.stringify(map.canonical.arguments)&&args(can).length===12&&can===map.canonical.header,args(can));
  check("full imported audit statements",examples.length===2&&norm(raw.replace(/^theorem five_zero_output_nongrowing/,""))===norm(examples[0])&&norm(can.replace(/^theorem canonical_five_zero_predecessor_nongrowing/,""))===norm(examples[1]),"Both complete signatures match after whitespace normalization only");
  check("audit complete applications",A.includes("exact five_zero_output_nongrowing q L hq hL h0 h1")&&A.includes("exact canonical_five_zero_predecessor_nongrowing n t ht m l M L hm hl hL h0 h1"),"Ordered 6 and 12 operands");
  const qs=[...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("two qualified audit queries",JSON.stringify(qs)===JSON.stringify(["Direct196Nongrowth.GrowingFiveZeroExclusion.five_zero_output_nongrowing","Direct196Nongrowth.GrowingFiveZeroExclusion.canonical_five_zero_predecessor_nongrowing"]),qs);
  const helpers=[...S.matchAll(/^private theorem (\w+)/gm)].map(m=>m[1]);
  check("six bounded helper declarations",JSON.stringify(helpers)===JSON.stringify(map.helpers.map(h=>h.name))&&map.helpers.length===6&&Math.max(...map.helpers.map(h=>h.nat_arguments))===3,helpers);
  check("explicit scalar coefficient and carry bounds",S.includes("(_hx : x ≤ 18) (hc : c ≤ 1) (hb : b ≤ 1)")&&S.includes("have hCases : c = 0 ∨ c = 1 := by omega"),"Three Nat scalar parameters; explicit bit split");
  check("raw exact reflected/outer joins",S.includes("next_zero_overflow q L 1 hq.1 hGrow hRoom.2.2 h1")&&S.includes("hNextZero.2.2.2")&&S.includes("back_column_equation q L 0 hq.2.2.2.1 hq.1")&&S.includes("next_column_overflow_outer q L hq.1 hGrow"),"Same q,L and columns1/0");
  check("canonical width2 exclusion precedes raw input room",S.indexOf("have hLThree")<S.indexOf("have hMTwo")&&S.includes("columnSum l 2 0 = columnSum l 2 1")&&S.includes("rw [h0, h1] at hMirror")&&S.includes("predecessor_room M L hLThree hWidthCases"),"Symmetry then M>=2");
  check("same supplied canonical transport",S.includes("representation_next (orbit n (t - 1)) m (columnSum m M) M hm")&&S.includes("(step (orbit n (t - 1))) d l (nextWidth (columnSum m M) M) L hd hlStep")&&S.includes("(hRepresentation i hiNext).symm.trans (hSame i hiNext)"),"Temporary d is used only for canonical agreement");
  check("time1 and complete map retained",can.includes("(ht : 1 ≤ t)")&&!can.includes("(hn")&&can.includes("∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i")&&S.includes("rw [previous_time t ht]"),"No extra seed, guard, or clock premise");
  const pub=S.slice(S.indexOf("theorem five_zero_output_nongrowing"));
  check("public solver and forbidden command absence",!/\bomega\b|\bby_contra\b|\bsorry\b|\badmit\b|\bnative_decide\b|#eval/.test(pub),"Private bounded omega only; no execution command");
  check("creation pairs and bodies",inv.pairs.length===2&&inv.stages.length===2&&inv.positions.length===2&&inv.complete_bodies.length===3&&inv.pairs.every((p,i)=>p.before===null&&p.forward.operation==="create"&&p.reverse.operation==="delete_exact_file"&&p.forward.body===(i===0?S:A)&&p.reverse.expected_body===p.forward.body&&p.after.computed_git_blob===(i===0?input.role_refs.source:input.role_refs.audit)),"Exact 2/2/2/3 creation inverse");
  check("first source pair unchanged",first.selected.source.body===S&&first.selected.audit.body===A&&inv.source_corrections===0,"No selected Lean correction");
  check("manual complete source boundary",manual.topics.length===14&&manual.helper_assessments.length===6&&manual.status==="SOURCE_ONLY_UNCOMPILED"&&input.counters_at_freeze.source_comparisons===0&&input.counters_at_freeze.native===0,"14 topics; compilation and independent peer pending");
  return {schema:"p196-growing-five-zero-source-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",observations:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,limitations:"Static source/identity/API observations only; no Lean compilation, scalar evaluation, inverse or rank computation, native execution, or ancestor gate replay."};
}

