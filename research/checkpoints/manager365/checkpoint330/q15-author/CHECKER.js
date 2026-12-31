return function checkQ15(input) {
  const H=Function(input.hash.body)(), P=Function(input.parser.body)();
  const A=Function(input.auditReader.body+";return audits;")();
  const F=Function(input.fieldReader.body+";return fields;")();
  const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const norm=s=>s.replace(/\s+/g," ").trim();
  const clean=s=>P.scan(s).map(d=>{const z=d.declaration.slice(0,P.mask(d.declaration).trimEnd().length).trimEnd();return {...d,declaration:z,body:z.slice(P.top(z,":=")+2).trim()};});
  const bodyAudit=x=>/\brfl\b/.test(x.proof)||x.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits";
  const stats=s=>{const a=A(s,P);return {queries:(s.match(/^#print axioms /gm)||[]).length,examples:a.length,arguments:a.reduce((n,x)=>n+x.args.length,0),bodies:a.filter(bodyAudit).length};};
  for(const [k,v] of Object.entries(input))add("identity:"+k,eq(H.ident(v.body),v.identity));
  const src=input.source.body,own=input.public.body,full=input.full.body;
  const ds=clean(src),ps=clean(input.parentSource.body),cs=clean(input.donor75.body);
  const sd=new Map(ds.map(x=>[x.name,x])),pd=new Map(ps.map(x=>[x.name,x]));
  const pub=ds.filter(x=>!x.private),pa=A(own,P),fa=A(full,P),old=A(input.parentFull.body,P);
  const api=JSON.parse(input.api.body),inverse=JSON.parse(input.inverse.body),supply=JSON.parse(input.supply.body);
  add("public-counts",eq(stats(own),{queries:6,examples:6,arguments:80,bodies:4}));
  add("full-counts",eq(stats(full),{queries:307,examples:307,arguments:2564,bodies:171}));
  add("parent-counts",eq(stats(input.parentFull.body),{queries:301,examples:301,arguments:2484,bodies:167}));
  add("source-declarations",ds.length===18&&pub.length===6);
  add("single-parent-import",eq(src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryTenSeventeenPhaseTransport"]));
  add("source-options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false"));
  add("no-unsupported-tactic",!/\b(?:by_contra|native_decide|sorry|admit|axiom|unsafe)\b/.test(P.mask(src)));
  add("no-enumeration",!/\b(?:decide|interval_cases|fin_cases)\b/.test(P.mask(src)));
  add("no-reserved-prefix-binder",!/\b(?:have|let|def|theorem|lemma)\s+prefix\b/.test(P.mask(src)));
  add("carry-owner",!/\bFoldedDecimal\.carry\b/.test(P.mask(full)));
  for(let i=0;i<pub.length;i++){
    const d=pub[i],x=pa[i],y=api.public[i];
    add("own-query:"+d.name,x.query===d.qualified);
    add("own-binders:"+d.name,x.binders===d.binders&&eq(x.args,d.args));
    const wanted=d.kind==="def"?d.qualified+" "+d.args.join(" ")+" ↔ ("+d.body+")":d.type;
    add("own-full-type:"+d.name,norm(x.type)===norm(wanted));
    add("own-proof:"+d.name,x.proof===(d.kind==="def"?"exact Iff.rfl":"exact "+d.qualified+" "+d.args.join(" ")));
    add("own-namespace:"+d.name,x.opens.includes("Direct196Nongrowth.TwoEntryTenFifteenPhaseDeparture"));
    add("api-declaration:"+d.name,y.name===d.qualified&&y.header===d.header&&y.binders===d.binders&&eq(y.args,d.args)&&y.type===d.type&&y.source_declaration===d.declaration);
    add("api-body:"+d.name,y.body===(d.kind==="def"?d.body:null));
  }
  for(let i=0;i<old.length;i++){
    add("inherited-assertion:"+i,fa[i].block===old[i].block&&fa[i].query===old[i].query);
    add("inherited-arguments:"+i,fa[i].binders===old[i].binders&&eq(fa[i].args,old[i].args));
  }
  for(let i=0;i<pa.length;i++)add("appended-assertion:"+i,fa[old.length+i].block===pa[i].block&&fa[old.length+i].query===pa[i].query);
  add("source-queries",eq((src.match(/^#print axioms (.+)$/gm)||[]).map(x=>x.slice(14)),pub.map(x=>x.name)));
  add("ordered-full-queries",eq(fa.map(x=>x.query),old.map(x=>x.query).concat(pub.map(x=>x.qualified))));
  for(const n of ["Cell","actual_ng_cell","actual_growing_eq","GCell","actual_growing_cell"])add("literal-parent-private:"+n,sd.get(n).declaration===pd.get(n).declaration);
  add("literal75ed-fifteen-helper",sd.get("fifteen_following_nine").declaration===cs.find(x=>x.name==="fifteen_following_nine").declaration);
  for(const n of ["Cell","GCell"])add("same75ed-cell-body:"+n,sd.get(n).declaration===cs.find(x=>x.name===n).declaration);
  for(const x of api.copied_private_declarations)add("api-private:"+x.name,sd.get(x.name).declaration===x.declaration);
  for(const u of api.used_imported_contracts){
    const x=old.find(a=>a.query===u.query);
    add("used-import:"+u.query,!!x&&u.full_assertion==="example "+x.block&&u.binders===x.binders&&u.type===x.type&&eq(u.args,x.args));
  }
  for(const [n,p] of [["ten_phase_fifteen_departure","ten_phase_to_existing_exit"],["seventeen_fifteen_departure_transport","seventeen_fifteen_variable_transport"]]){
    const d=sd.get(n),e=pd.get(p),ff=F(d.type);
    add("same-binders:"+n,d.binders===e.binders&&eq(d.args,e.args));
    add("whole-old-first:"+n,ff.length===2&&norm(ff[0].text.slice(1,-1))===norm(e.type));
    add("parent-once:"+n,(d.body.match(new RegExp("\\b"+p+"\\b","g"))||[]).length===1);
  }
  add("supply-generic-binders",supply.generic_input.binders===sd.get("ten_phase_fifteen_departure").binders);
  add("supply-history-binders",supply.history_input.binders===sd.get("seventeen_fifteen_departure_transport").binders);
  const actual=sd.get("seventeen_fifteen_departure_transport").body;
  add("same-old-system",actual.includes("have system := old.1.1.1"));
  add("same-center-room",actual.includes("have center := supplied.1")&&actual.includes("have room : 3 + k < W"));
  add("same-before-supply",actual.includes("room exited supplied.2.2.1"));
  add("same-system-fields",actual.includes("⟨large, width, ctx, _aa, _ar, au, av, _endA, _endR, endU, endV,"));

  const data=sd.get("FifteenDepartureData").body,next=sd.get("FifteenFollowingAt").body;
  add("departure-fields23",F(data).length===23);
  add("following-fields11",F(next).length===11);
  add("same-middle-first",F(data)[0].text==="TenPhaseMiddleAt W P q h p g u v (s - 1) m n");
  const spans=[
    "carry u (W - s) = (m + n) % 2 ∧ carry v (W - s) = n",
    "carry u (W - s) = m ∧ carry v (W - s) + n = 1",
    "s < W ∧ s + 1 < W","q s = 15","h s = 14 ∧ p s = 9 ∧ g s = 9",
    "u s = 3 + 10 * carry u (W - s) + 5 * carry v (W - s)",
    "v s = 7 + 10 * carry v (W - s)",
    "carry u (s + 1) = carry u (W - s) ∧ carry u (W - (s + 1)) = 1",
    "carry v (s + 1) = carry v (W - s) ∧ carry v (W - (s + 1)) = 0",
    "carry q (s + 1) = 1 ∧ carry q (W - s) = 1",
    "carry h (s + 1) = 1 ∧ carry h (P - (s + 1)) = 1",
    "carry p (s + 1) = 0 ∧ carry p (P - (s + 1)) = 1",
    "j = s + 1 ∧ GrowingCoupledLowExit W P q h p g (s + 1)",
    "s + 1 < j ∧ FifteenFollowingAt W P q h p g u v s"
  ];
  spans.forEach((x,i)=>add("departure-port:"+i,norm(data).includes(norm(x))));
  const nextSpans=[
    "h (s + 1) = 14 ∧ p (s + 1) = 9 ∧ g (s + 1) = 9",
    "carry h (s + 2) = 1 ∧ carry h (P - (s + 2)) = 0",
    "carry p (s + 2) = 0 ∧ carry p (P - (s + 2)) = 1",
    "carry u (s + 2) = 1 ∧ carry v (s + 2) = 0",
    "u (s + 1) + (carry u (W - s) + carry v (W - s) + 1) / 2 = 12",
    "u (s + 1) + carry u (W - s) = 14",
    "carry q (s + 2) = 0 ∧ carry q (W - (s + 1)) = 0",
    "carry q (s + 2) = 1 ∧ carry q (W - (s + 1)) = 1"
  ];
  nextSpans.forEach((x,i)=>add("continued-port:"+i,norm(next).includes(norm(x))));
  add("no-flat-relabel",pub.filter(x=>x.kind==="def").every(x=>!/\bFlatNineAt\b/.test(x.body)));
  add("no-generic-hp-duplicate",!/\bh_one_one_p_zero_one_domain\b|\bfollowing_six_cells\b/.test(P.mask(src)));
  const phy=sd.get("fifteen_from_supplied_middle").body;
  add("current-room-before-map",phy.indexOf("have hereRoom :")<phy.indexOf("actual_growing_cell W q s"));
  add("next-room-before-map",phy.indexOf("have nextRoom :")<phy.indexOf("actual_growing_cell W q (s + 1)"));
  add("arrival-full-guard",phy.includes("nine_band_step P g (s - 1) ag gend guard"));
  add("following-full-guard",phy.includes("nine_band_step P g s ag gend guard"));
  add("low-from-same-before",phy.includes("have beforeBand := before (s + 1) (by omega) earlier")&&phy.includes("have small := nextLow.1"));
  add("full-original-exit-retained",phy.includes("exact Or.inl ⟨same, by simpa only [same] using exited⟩"));
  add("continued-same-exit-bound",phy.includes("have nextInterior : s + 1 < j :=")&&phy.includes("rw [same] at nextNine"));
  add("true-shifted-growing",phy.includes("rw [qh (s + 1) (by omega), previous, fifteen, ql1, qb1] at qc2"));
  add("donor-used-in-nine-arm",phy.indexOf("fifteen_nine_ports")>phy.indexOf("rcases nextStep with nextBand | nextLow"));
  add("exact-incoming-h-phase",phy.includes("rw [hp (s + 1) (by omega), hl1, hb1] at hc2"));
  add("conditional-nine-p-cell",phy.includes("rw [pg (s + 1) (by omega), pl0, pb1, nextNine] at pc2"));
  add("actual-uv-following",phy.includes("rw [uv (s + 1) nextRoom, ulNext, ubNext] at uc2")&&phy.includes("rw [vq (s + 1) nextRoom, vlNext, vbNext] at vc2"));
  add("same-coupling-two",(phy.match(/nine_coupled_at /g)||[]).length===2&&(phy.match(/growing_nine_at /g)||[]).length===2);
  const ref=sd.get("fifteen_refines_supplied_walk").body;
  add("same-count-only",ref.includes("walk (count - 1)")&&!/least_existing|Classical.choose/.test(ref));
  add("same-middle-index",ref.includes("i + 2 * (count - 1) + 1 = i + 2 * count - 1"));
  add("same-before-restriction",ref.includes("(fun t first last => before t (by omega) last)"));
  const rows=new Set(["W","P","q","h","p","g","u","v","s","d","m","n","i","j","k","count"]);
  for(const d of pub.filter(x=>x.kind==="def")){
    const local=new Set(d.args);
    for(const mm of d.body.matchAll(/[∀∃]\s+([^,]+),/g))for(const name of mm[1].match(/[A-Za-z_]\w*/g)||[])local.add(name);
    const missing=[...new Set(d.body.match(/[A-Za-z_]\w*/g)||[])].filter(x=>rows.has(x)&&!local.has(x));
    add("bound-identifiers:"+d.name,missing.length===0,missing);
  }
  add("source-addition-inverse",inverse.source.before===null&&inverse.source.added_bytes===src&&eq(inverse.source.after,input.source.identity));
  add("public-addition-inverse",inverse.public_audit.before===null&&inverse.public_audit.added_bytes===own);
  let fwd=input.parentFull.body;
  const ops=inverse.full_audit.operations.slice().sort((a,b)=>b.offset-a.offset);
  for(const op of ops){add("forward-span:"+op.offset,fwd.slice(op.offset,op.offset+op.old.length)===op.old);fwd=fwd.slice(0,op.offset)+op.new+fwd.slice(op.offset+op.old.length);}
  add("full-forward-exact",fwd===full);
  let back=fwd;
  for(const op of ops.slice().reverse()){add("reverse-span:"+op.offset,back.slice(op.offset,op.offset+op.new.length)===op.new);back=back.slice(0,op.offset)+op.old+back.slice(op.offset+op.new.length);}
  add("full-reverse-exact",back===input.parentFull.body);
  add("q1-immutable",eq(inverse.unchanged_q1_source,input.q1Source.identity));
  add("selected-api",eq(api.selected.source,input.source.identity)&&eq(api.selected.public,input.public.identity)&&eq(api.selected.full,input.full.identity));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196.q15-departure.checks.v1",status:failed.length?"CHANGES_REQUIRED_SOURCE_DATA":"PASS_TEXT_DATA_ONLY_UNCOMPILED",summary:{passed:checks.length-failed.length,total:checks.length,failed:failed.length},counts:{public:stats(own),full:stats(full),source_declarations:ds.length},execution:{lean:0,native:0,host:0,provider:0,enumeration:0,refs:0},checks};
}