return function checkQ1(input) {
  const H = Function(input.hash.body)();
  const P = Function(input.parser.body)();
  const A = Function(input.auditReader.body + ";return audits;")();
  const F = Function(input.fieldReader.body + ";return fields;")();
  const checks = [];
  const add = (name, pass, detail) => checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq = (a,b) => JSON.stringify(a)===JSON.stringify(b);
  const norm = s => s.replace(/\s+/g," ").trim();
  const clean = s => P.scan(s).map(d=>{
    const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();
    return {...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};
  });
  const bodyAudit = x => /\brfl\b/.test(x.proof) ||
    x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits";
  const stats = s => {
    const a=A(s,P);
    return {queries:(s.match(/^#print axioms /gm)||[]).length,examples:a.length,
      arguments:a.reduce((n,x)=>n+x.args.length,0),bodies:a.filter(bodyAudit).length};
  };
  for (const [k,r] of Object.entries(input)) add("identity:"+k,eq(H.ident(r.body),r.identity));
  const src=input.source.body, own=input.public.body, full=input.full.body;
  const ds=clean(src), ps=clean(input.parentSource.body), cs=clean(input.coreDonor.body);
  const sd=new Map(ds.map(x=>[x.name,x])), pp=new Map(ps.map(x=>[x.name,x]));
  const pub=ds.filter(x=>!x.private), pa=A(own,P), fa=A(full,P), old=A(input.parentFull.body,P);
  const api=JSON.parse(input.api.body), inverse=JSON.parse(input.inverse.body), supply=JSON.parse(input.supply.body);
  add("public-counts",eq(stats(own),{queries:5,examples:5,arguments:70,bodies:3}));
  add("full-counts",eq(stats(full),{queries:306,examples:306,arguments:2554,bodies:170}));
  add("parent-counts",eq(stats(input.parentFull.body),{queries:301,examples:301,arguments:2484,bodies:167}));
  add("declaration-count",ds.length===18 && pub.length===5);
  add("single-project-import",eq(src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"]));
  add("core-options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
  add("unsupported-tactics-absent",!/\b(?:by_contra|native_decide|sorry|admit|axiom|unsafe)\b/.test(P.mask(src)));
  add("no-enumeration-in-source",!/\b(?:decide|interval_cases|fin_cases)\b/.test(P.mask(src)));
  add("no-reserved-prefix-binder",!/\b(?:have|let|def|theorem|lemma)\s+prefix\b/.test(P.mask(src)));
  add("no-trace-free-axiom-owner-substitution",!/\bFoldedDecimal\.carry\b/.test(P.mask(full)));
  for (let i=0;i<pub.length;i++){
    const d=pub[i], x=pa[i], y=api.public[i];
    add("own-query:"+d.name,x.query===d.qualified);
    add("own-binders:"+d.name,x.binders===d.binders&&eq(x.args,d.args));
    const wanted=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
    add("own-full-type:"+d.name,norm(x.type)===norm(wanted));
    add("own-proof:"+d.name,x.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
    add("own-namespace-before:"+d.name,x.opens.includes("Direct196Nongrowth.TwoEntryTenOnePhaseDeparture"));
    add("api-declaration:"+d.name,y.name===d.qualified&&y.header===d.header&&y.binders===d.binders&&eq(y.args,d.args)&&y.type===d.type&&y.source_declaration===d.declaration);
    add("api-body:"+d.name,y.body===(d.kind==="def"?d.body:null));
  }
  for(let i=0;i<old.length;i++){
    add("inherited-assertion:"+i,fa[i].block===old[i].block&&fa[i].query===old[i].query);
    add("inherited-binders:"+i,fa[i].binders===old[i].binders&&eq(fa[i].args,old[i].args));
  }
  for(let i=0;i<pa.length;i++)add("appended-assertion:"+i,fa[old.length+i].block===pa[i].block&&fa[old.length+i].query===pa[i].query);
  const sourceQueries=(src.match(/^#print axioms (.+)$/gm)||[]).map(x=>x.slice(14));
  add("all-own-source-queries",eq(sourceQueries,pub.map(x=>x.name)));
  add("all-own-public-queries",eq(pa.map(x=>x.query),pub.map(x=>x.qualified)));
  add("ordered-full-queries",eq(fa.map(x=>x.query),old.map(x=>x.query).concat(pub.map(x=>x.qualified))));
  for(const n of ["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell","flat_nine_cells"]){
    add("literal-parent-private:"+n,sd.get(n).declaration===pp.get(n).declaration);
  }
  for(const n of ["Cell","GCell","hp_small_high","growth_after_one"]){
    add("literal-core-private:"+n,sd.get(n).declaration===cs.find(x=>x.name===n).declaration);
  }
  for(const d of api.copied_private_declarations){
    add("api-private-copy:"+d.name,sd.get(d.name).declaration===d.declaration);
  }
  for(const u of api.used_imported_contracts){
    const x=old.find(a=>a.query===u.query);
    add("used-imported:"+u.query,!!x&&u.full_assertion==="example "+x.block&&u.type===x.type&&u.binders===x.binders&&eq(u.args,x.args));
  }
  const firstPairs=[["ten_phase_one_departure","ten_phase_to_existing_exit"],["seventeen_fifteen_one_transport","seventeen_fifteen_variable_transport"]];
  for(const [n,p] of firstPairs){
    const d=sd.get(n), e=pp.get(p), fields=F(d.type);
    add("same-parent-binders:"+n,d.binders===e.binders&&eq(d.args,e.args));
    add("whole-old-first:"+n,fields.length===2&&norm(fields[0].text.slice(1,-1))===norm(e.type));
    add("parent-called-once:"+n,(d.body.match(new RegExp("\\b"+p+"\\b","g"))||[]).length===1);
  }
  add("supply-generic-binders",supply.generic_input.binders===sd.get("ten_phase_one_departure").binders);
  add("supply-actual-binders",supply.actual_input.binders===sd.get("seventeen_fifteen_one_transport").binders);
  add("same-old-extraction",sd.get("seventeen_fifteen_one_transport").body.includes("have system := old.1.1.1"));
  add("original-center-room",sd.get("seventeen_fifteen_one_transport").body.includes("have center := supplied.1")&&sd.get("seventeen_fifteen_one_transport").body.includes("have room : 3 + k < W"));
  add("same-system-deconstruct",sd.get("seventeen_fifteen_one_transport").body.includes("⟨large, width, ctx, _aa, _ar, au, av, _endA, _endR, endU, endV,"));
  add("no-new-original-input",sd.get("seventeen_fifteen_one_transport").arity===17);
  const data=sd.get("TenOneDepartureData");
  add("twenty-full-data-fields",F(data.body).length===20);
  add("data-first-is-same-middle",F(data.body)[0].text==="TenPhaseMiddleAt W P q h p g u v (d - 1) m n");
  const expectedPortSpans=[
    "carry u (W - d) = (m + n) % 2 ∧ carry v (W - d) = n",
    "carry u (W - d) = m ∧ carry v (W - d) + n = 1",
    "d < W ∧ d + 1 < W",
    "u d = 10 * carry u (W - d) + 5 * carry v (W - d)",
    "v d = 10 * carry v (W - d)",
    "carry u (d + 1) = carry u (W - d) ∧ carry u (W - (d + 1)) = 0",
    "carry v (d + 1) = carry v (W - d) ∧ carry v (W - (d + 1)) = 0",
    "carry u (d + 2) = 0 ∧ carry v (d + 2) = 0",
    "q (d + 1) = 8","q (d + 1) = 17",
    "carry q (d + 2) = 0 ∧ carry q (W - (d + 1)) = 0",
    "carry q (d + 2) = 1 ∧ carry q (W - (d + 1)) = 1"
  ];
  expectedPortSpans.forEach((x,i)=>add("retained-port:"+i,norm(data.body).includes(norm(x))));
  add("current-not-ten-phase-port",data.body.includes("carry v (W - (d + 1)) = 0")&&pp.get("TenCarryPhaseAt").body.includes("carry v (W - (i + 1)) = 1"));
  add("following-not-old-middle-port",data.body.includes("carry v (d + 2) = 0")&&pp.get("TenPhaseMiddleAt").body.includes("carry v (j + 1) = 1"));
  const physical=sd.get("one_from_supplied_middle").body;
  add("both-room-before-map",physical.indexOf("have hd :")<physical.indexOf("actual_ng_cell W u d")&&physical.indexOf("have nextRoom :")<physical.indexOf("actual_ng_cell W u (d + 1)"));
  add("same-low-exit",physical.includes("have lowExit : g j ≤ 4 := exited.1.1.1"));
  add("first-room-from-same-exit",physical.includes("have interior : d < j :=")&&physical.includes("rw [same] at g9"));
  add("second-gap-from-same-exit",physical.includes("have gap : d + 2 ≤ j :=")&&physical.includes("rw [same] at gNext9"));
  add("true-growing-current",physical.includes("actual_growing_cell W q d aq qend hd0 hd"));
  add("true-growing-following",physical.includes("actual_growing_cell W q (d + 1) aq qend (by omega) nextRoom"));
  add("full-guard-current",physical.includes("nine_band_step P g (i + 1) ag gend guard"));
  add("full-guard-following",physical.includes("nine_band_step P g d ag gend guard"));
  add("same-coupling-both", (physical.match(/nine_coupled_at /g)||[]).length===2&&(physical.match(/growing_nine_at /g)||[]).length===2);
  add("real-bits-bounded",physical.includes("carry_bounded u W hu.2.2.1 (W - d)")&&physical.includes("carry_bounded v W hv.2.2.1 (W - d)"));
  const refiner=sd.get("one_refines_supplied_walk");
  add("same-count-no-selection",refiner.body.includes("walk (count - 1)")&&!/least_existing|Classical.choose/.test(refiner.body));
  add("same-index-exact",refiner.body.includes("i + 2 * (count - 1) + 2 = i + 2 * count"));
  add("universal-count-refinement",sd.get("TenOneDepartureRefinement").body.startsWith("∀ count, 0 < count →"));
  const rows=new Set(["W","P","q","h","p","g","u","v","d","m","n","i","j","k","count"]);
  for(const d of pub.filter(x=>x.kind==="def")){
    const local=new Set(d.args);
    for(const mm of d.body.matchAll(/[∀∃]\s+([^,]+),/g))for(const name of mm[1].match(/[A-Za-z_]\w*/g)||[])local.add(name);
    const tokens=[...new Set(d.body.match(/[A-Za-z_]\w*/g)||[])];
    const missing=tokens.filter(t=>rows.has(t)&&!local.has(t));
    add("bound-row-index-identifiers:"+d.name,missing.length===0,missing);
  }
  add("source-addition-inverse",inverse.source.before===null&&inverse.source.added_bytes===src&&eq(inverse.source.after,input.source.identity));
  add("public-addition-inverse",inverse.public_audit.before===null&&inverse.public_audit.added_bytes===own);
  let fwd=input.parentFull.body;
  const ops=inverse.full_audit.operations.slice().sort((a,b)=>b.offset-a.offset);
  for(const op of ops){add("forward-span:"+op.offset,fwd.slice(op.offset,op.offset+op.old.length)===op.old);fwd=fwd.slice(0,op.offset)+op.new+fwd.slice(op.offset+op.old.length);}
  add("full-inverse-forward-bytes",fwd===full);
  let back=fwd;
  for(const op of ops.slice().reverse()){add("reverse-span:"+op.offset,back.slice(op.offset,op.offset+op.new.length)===op.new);back=back.slice(0,op.offset)+op.old+back.slice(op.offset+op.new.length);}
  add("full-inverse-reverse-bytes",back===input.parentFull.body);
  add("api-selection",eq(api.selected.source,input.source.identity)&&eq(api.selected.public,input.public.identity)&&eq(api.selected.full,input.full.identity));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.q1-phase.checks.v1",status:failed.length?"CHANGES_REQUIRED_SOURCE_DATA":"PASS_TEXT_DATA_ONLY_UNCOMPILED",
    summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},
    counts:{public:stats(own),full:stats(full),source_declarations:ds.length},
    limitations:{lean_elaboration:false,native:false,host:false,enumeration:false,provider:false,refs:false},
    checks};
}