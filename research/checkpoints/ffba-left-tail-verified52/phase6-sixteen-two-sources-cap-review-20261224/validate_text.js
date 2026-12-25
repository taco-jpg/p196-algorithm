function validate(P,H){
const checks=[],ck=(name,p)=>checks.push({name,passed:!!p}),f=P.files,s=f["RootEightPhaseSixThirteenTwelveSixteenPeel.lean"],p=f["support/RootEightPhaseSixThirteenTwelveSixteenSources.lean"],q=f["support/RootEightOpeningThirteenTwelvePhaseFourPeel.lean"];
const m=JSON.parse(f["manifest.json"]),d=JSON.parse(f["dependency_bindings.json"]),v=JSON.parse(f["file_inventory.json"]),e=JSON.parse(f["endpoint_statements.json"]);
ck("Thirteen exact author files",Object.keys(f).length===13);
for(const x of P.expected_readbacks)ck("Exact author readback "+x.path,H.sha256(f[x.path])===x.sha256&&H.utf8(f[x.path]).length===x.bytes);
for(const x of v.files)ck("Exact author inventory "+x.path,H.sha256(f[x.path])===x.sha256&&H.utf8(f[x.path]).length===x.utf8_bytes);
ck("Inventory byte total",v.utf8_bytes_excluding_inventory===Object.entries(f).filter(([k])=>k!=="file_inventory.json").reduce((n,[,t])=>n+H.utf8(t).length,0));
const si=H.inspectLeanSource(s),pi=H.inspectLeanSource(p),qi=H.inspectLeanSource(q);
const pn="UniformCapLeftTailDynamics.returning_phase0_seven_thirteen_twelve_sixteen_sources",sn="UniformCapLeftTailDynamics.returning_phase0_seven_thirteen_twelve_sixteen_two_sources",rn="UniformCapLeftTailDynamics.PhaseSixThirteenTwelveSixteenPeel.retain_two_opening_sources";
ck("Exact two theorem names",JSON.stringify(Object.keys(si.declarations))===JSON.stringify([rn,sn]));
ck("Manifest endpoint names",JSON.stringify(m.public_endpoints)===JSON.stringify([rn,sn]));
ck("Audit identities",JSON.stringify(e.audits)===JSON.stringify(si.audits)&&JSON.stringify(e.audits)===JSON.stringify(m.public_endpoints));
for(const [n,x] of Object.entries(si.declarations))ck("Exact full header "+n,e.headers.some(y=>y.endpoint===n&&y.statement===x.header.replace(/ :=$/,"")));
ck("Exact direct imports",JSON.stringify(si.imports)===JSON.stringify(d.direct_imports.map(x=>x.module)));
ck("Manifest dependency metadata",JSON.stringify(m.direct_dependencies)===JSON.stringify(d.direct_imports));
ck("Exact501 context",P.context_sha256==="794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77"&&P.context_count===501&&d.accepted_core_context_sha256===P.context_sha256);
ck("Own source outside36 and pending",m.selected_in_completion36===false&&m.native_gate==="PENDING");
for(const x of d.direct_imports){
const r=JSON.parse(f[x.review.path]);
ck("Dependency source "+x.module,H.sha256(f[x.source.path])===x.source.sha256&&H.utf8(f[x.source.path]).length===x.source.utf8_bytes);
ck("Dependency review "+x.module,H.sha256(f[x.review.path])===x.review.sha256&&H.utf8(f[x.review.path]).length===x.review.utf8_bytes);
ck("Review/current source binding "+x.module,r.source_sha256===x.source.sha256&&r.status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&x.native_gate==="PENDING");
}
const oh=pi.declarations[pn].header,nh=si.declarations[sn].header;
ck("Full parent header literal prefix",nh.startsWith(oh.replace("returning_phase0_seven_thirteen_twelve_sixteen_sources","returning_phase0_seven_thirteen_twelve_sixteen_two_sources").replace(/ :=$/,"")+" ∧"));
function fields(t){const i=t.lastIndexOf("  exact ⟨U,");return t.slice(i+9,t.indexOf("⟩",i)).replace(/\s/g,"").split(",");}
const pf=fields(p),sf=fields(s),ob=s.match(/  obtain ⟨U,([\s\S]*?)⟩ :=\n    returning_phase0_seven_thirteen_twelve_sixteen_sources/),of=ob?("U,"+ob[1]).replace(/\s/g,"").split(","):[];
ck("All154 parent fields obtained identically",pf.length===154&&JSON.stringify(pf)===JSON.stringify(of));
ck("All154 parent fields returned identically",sf.length===156&&JSON.stringify(sf.slice(0,154))===JSON.stringify(pf));
ck("Only two result additions",JSON.stringify(sf.slice(154))===JSON.stringify(["hseven","hsixteen_two"]));
const qb=q.slice(q.indexOf("  have hseven :"),q.indexOf("  have hthirteen :")),sb=s.slice(s.indexOf("  have hseven :"),s.indexOf("  have hsixteen_two :"));
ck("Reviewed same-word bridge exact except trailing blank line",qb.trimEnd()===sb.trimEnd());
ck("Original producer invoked once",(s.match(/returning_phase0_seven_thirteen_twelve_sixteen_sources Q h F7 hrow7/g)||[]).length===1);
ck("No second physical witness selection",!s.includes("returning_phase0_seven_thirteen_twelve_phase4_peel Q"));
ck("Exact raw API argument order",s.includes("C1 D1 E1 J w s hC1 hC1ne hD1 hE1 hE1ne hJne hD1f hpc.2\n        hfront h4 hC1map h2rest"));
ck("Same J lower-bound projection",s.includes("hlo,hhi⟩ := hseven ht\n      exact hlo"));
for(const row of ["(a=7 ∧ b=3 ∧ m=6 ∧ t=3 ∧ p=3 ∧ j=4 ∧ c=1)","(a=7 ∧ b=3 ∧ m=15 ∧ t=7 ∧ p=13 ∧ j=9 ∧ c=0)"])ck("Retained exact parent row "+row,p.includes(row)&&s.includes(row));
const mid="(a=7 ∧ b=3 ∧ m=15 ∧ t=7 ∧ p=13 ∧ j=4 ∧ c=0)";
ck("Only middle state omitted",p.includes(mid)&&!s.includes(mid));
ck("Raw exclusion uses actual same J",s.includes("(hword : J=j::N)")&&s.includes("simpa only [hword,List.headD_cons] using hbound"));
ck("Actual N reverse carry retained",s.includes("TwoOpeningSources a b m t p j (exitCarry N.reverse 1)"));
ck("Full terminal4 relation retained",nh.includes("PhaseSixSevenComplete.phase6Residual L 9=F7.tail++[4]"));
ck("Genuine neutral9 next inlet retained",nh.includes("N ((j+(p+t/10)/10)/10) 1")&&nh.includes("exitCarry N ((j+(p+t/10)/10)/10)=1"));
ck("Actual reverse outlets retained",nh.includes("exitCarry L.reverse 0=1")&&nh.includes("exitCarry F7.tail.reverse 0=0"));
ck("Prior F16 result instantiated once",(s.match(/:= hsixteen h16/g)||[]).length===1);
ck("Local Accounting namespace available",s.includes("open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge"));
for(const op of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ck("Unchanged option "+op,s.includes(op)&&p.includes(op));
ck("No admitted or alternate-engine proof escape",!/\b(sorry|admit|native_decide|run_tac)\b|\baxiom\s/.test(s));
return {schema:"p196-phase6-sixteen-two-sources-static-checks/v1",execution_context:"CLOUD_V8_TEXT_HASH_AND_INTERFACE_ONLY",status:checks.every(x=>x.passed)?"PASS":"FAIL",passed:checks.filter(x=>x.passed).length,total:checks.length,checks,compiler_calls:0,checker_calls:0,numeric_queries:0,accepted_replays:0};
}
