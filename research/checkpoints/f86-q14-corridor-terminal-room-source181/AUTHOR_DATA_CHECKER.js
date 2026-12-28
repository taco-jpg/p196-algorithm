function verifyQ14CorridorTerminalRoom(files,H) {
  const records=[];
  function check(name,ok,details=null){records.push({name,pass:!!ok,details});}
  function fp(name){return H.fingerprint(files[name]);}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  const src=files["source/NormalSixteenFourteenCorridorTerminalRoom.lean"];
  const aud=files["source/NormalSixteenFourteenCorridorTerminalRoomAudit.lean"];
  const parent=files["parent/NormalSixteenFourteenNineCover.lean"];
  const parentAudit=files["parent/NormalSixteenFourteenNineCoverAudit.lean"];
  const meta=JSON.parse(files["PROVENANCE.json"]);
  const api=JSON.parse(files["PUBLIC_INTERFACES.json"]).interfaces;
  const ds=decls(src),ads=decls(aud),ps=decls(parent),pas=decls(parentAudit);
  const current=ds.find(d=>d.name==="same_u26_nine_one_nine_fourteen_corridor_terminal_room");
  const literal=ads.find(d=>d.name==="literal_"+current.name);
  const old=ps.find(d=>d.name==="same_u26_nine_one_nine_fourteen_nine_supplies_cover");
  const oldLiteral=pas.find(d=>d.name==="literal_"+old.name);
  check("source exact frozen fingerprint",same(fp("source/NormalSixteenFourteenCorridorTerminalRoom.lean"),meta.source));
  check("audit exact frozen fingerprint",same(fp("source/NormalSixteenFourteenCorridorTerminalRoomAudit.lean"),meta.audit));
  check("three public declarations",ds.filter(d=>!d.private).length===3);
  check("one new private head lemma",ds.filter(d=>d.private).length===1&&ds[0].name==="one_head_first_next_carry_zero");
  check("three literal declarations",ads.length===3);
  check("source arities 15 8 51",same(ds.filter(d=>!d.private).map(d=>args(d.telescope).length),[15,8,51]));
  check("literal arities 15 8 51",same(ads.map(d=>args(d.telescope).length),[15,8,51]));
  for(const row of api){
    const d=ds.find(x=>x.name===row.name),a=ads.find(x=>x.name==="literal_"+row.name);
    check(row.name+" source header bound",d.header===row.source_header&&same(H.fingerprint(d.header),row.source_header_binding));
    check(row.name+" literal header bound",a.header===row.literal_header&&same(H.fingerprint(a.header),row.literal_header_binding));
    check(row.name+" exact source/literal telescope",d.telescope===a.telescope);
    check(row.name+" exact ordered application",a.proof.trim()==="P196.Research.NormalSixteenFourteenCorridorTerminalRoom."+row.name+" "+row.arguments.join(" "));
    check(row.name+" matching argument count",args(d.telescope).length===row.arity&&same(args(d.telescope),row.arguments));
  }
  check("actual51 source telescope unchanged",current.telescope===old.telescope);
  check("actual51 literal telescope unchanged",literal.telescope===oldLiteral.telescope);
  const sourceParts=splitTop(current.type,"∧"),literalParts=splitTop(literal.type,"∧");
  check("whole source parent conclusion retained",strip(sourceParts[0])===old.type);
  check("whole expanded literal parent retained",strip(literalParts[0])===oldLiteral.type);
  check("new source/literal appendix exact",same(sourceParts.slice(1),literalParts.slice(1)));
  check("four appended head and room facts",sourceParts.length===5&&literalParts.length===5);
  for(let i=0;i<2;i++)check("generic literal conclusion "+i+" exact",ds.filter(d=>!d.private)[i].type===ads[i].type);
  const call="P196.Research.NormalSixteenFourteenNineCover."+old.name+" "+args(old.telescope).join(" ");
  check("one entire actual parent invocation",current.proof.split(call).length===2);
  check("same previous conclusion returned",current.proof.includes("refine ⟨previous, heads.1, heads.2.1, heads.2.2, ?_⟩"));
  check("no witness re-selection in actual proof",!/(obtain|rcases|choose|Classical.choose)/.test(current.proof));
  check("strict room derived through exact width equality",current.proof.includes("rw [hLW] at room")&&current.proof.includes("one_head_reflected_next_one_forces_room"));
  check("source imports only its exact source-only parent",same([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["NormalSixteenFourteenNineCover"]));
  check("audit imports only current source",same([...aud.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["NormalSixteenFourteenCorridorTerminalRoom"]));
  check("no new axioms sorry or native decision shortcuts",!/^axiom |\bsorry\b|native_decide|unsafe|by_contra/m.test(src+"\n"+aud));
  check("three source axiom queries",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.map(x=>x.name)));
  check("three literal axiom queries",same([...aud.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),api.map(x=>"literal_"+x.name)));
  check("head proof uses two actual growing outer equations",src.split(":= next_column_overflow_outer").length===3);
  check("head proof uses same A and P emission equalities",src.includes("hAP 0 (by omega)")&&src.includes("hPU 0 (by omega)"));
  check("nongrowing first-column bound retains reflected carry bound",ds[0].proof.includes("next_column_no_overflow U L 0")&&ds[0].proof.includes("carry_bounded U L"));
  check("terminal contradiction has explicit reflected index equality",src.includes("have last : L - i = 1 := by omega")&&src.includes("rw [last, firstZero] at reflected"));
  const peer=JSON.parse(files["parent/ROOT_SOURCE_REVIEW.json"]);
  check("genuine parent source-only peer matches candidate",peer.candidate.commit==="1c844afd33e0b4248e9635e3e3ea1ef5117efd5d"&&peer.readback.commit==="a15418ab6374f938960169a1b549f0b1e7dba38c"&&peer.component_admission===false);
  check("genuine peer whole body bound",same(fp("parent/ROOT_SOURCE_REVIEW.json"),meta.genuine_parent_source_review.main));
  check("genuine sidecar whole body bound",same(fp("parent/ROOT_SOURCE_READBACK.json"),meta.genuine_parent_readback.main));
  const foundation=JSON.parse(files["reference/FOUNDATION_BINDINGS.json"]);
  for(const[name,span]of Object.entries(foundation.spans))check("foundation exact held span "+name,same(H.fingerprint(span),meta.foundation.exact_public_spans[name]));
  check("source-only no object no admission",meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.source_compiled===false&&meta.new_object===null&&meta.component_admission===false);
  check("no old corridor import or repeated recurrence",meta.old_corridor.imported===false&&meta.old_corridor.old_nine_step_or_finite_exit_reproved===false&&!src.includes("OneLowTwoBackNineCorridor.nine_step"));
  check("no native execution or global result",meta.native_calls===0&&meta.P196==="UNDECIDED");
  return {schema:1,status:records.every(r=>r.pass)?"PASS_SOURCE_ONLY_DATA":"FAIL",checks:records.length,failures:records.filter(r=>!r.pass).length,records,native_calls:0,old_author_suites_replayed:false};
}
