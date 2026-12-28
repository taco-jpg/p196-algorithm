function reviewQ14Terminal(b,foundation,parse,H,F){
 const checks=[];const check=(name,pass)=>{checks.push({name,pass:!!pass});};
 const source=b["source/NormalSixteenFourteenCorridorTerminalRoom.lean"],audit=b["source/NormalSixteenFourteenCorridorTerminalRoomAudit.lean"];
 const parent=b["parent/NormalSixteenFourteenNineCover.lean"],parentAudit=b["parent/NormalSixteenFourteenNineCoverAudit.lean"];
 const names=["same_two_growing_heads_fix_first_next_carry","one_head_reflected_next_one_forces_room","same_u26_nine_one_nine_fourteen_corridor_terminal_room"];
 const arities=[15,8,51],namespace="P196.Research.NormalSixteenFourteenCorridorTerminalRoom.";
 const appendix="P 0 = 10 ∧ U 0 = 1 ∧ carry (nextColumns U L) 1 = 0 ∧ (∀ i, i < L → carry (nextColumns U L) (L - i) = 1 → i < W)";
 check("Only declared source import",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["NormalSixteenFourteenNineCover"]));
 check("Only declared literal import",JSON.stringify([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["NormalSixteenFourteenCorridorTerminalRoom"]));
 for(const [tag,s] of [["source",source],["audit",audit]]){
  check(tag+" no unsafe proof admissions",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(s));
  check(tag+" explicit binders",s.includes("set_option autoImplicit false"));
  check(tag+" serialized elaboration",s.includes("set_option Elab.async false"));
  check(tag+" exact public declarations",JSON.stringify([...s.matchAll(/^theorem ([^\s(]+)/gm)].map(x=>x[1]))===JSON.stringify(names.map(n=>tag==="audit"?"literal_"+n:n)));
  check(tag+" exact axiom query list",JSON.stringify([...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]))===JSON.stringify(names.map(n=>tag==="audit"?"literal_"+n:n)));
 }
 const parsed=[];
 for(let i=0;i<names.length;i++){
  const n=names[i],d=parse(source,n),a=parse(audit,"literal_"+n);parsed.push(d);
  check(n+" source arity",d.arity===arities[i]);check(n+" literal arity",a.arity===arities[i]);
  check(n+" ordered literal application",H.canon(a.body)===H.canon(namespace+n+" "+d.binders.join(" ")));
  if(i<2){check(n+" exact literal telescope",H.canon(a.telescope)===H.canon(d.telescope));check(n+" exact literal conclusion",H.canon(a.conclusion)===H.canon(d.conclusion));}
 }
 check("Head result exact",H.canon(parsed[0].conclusion)===H.canon("P 0 = 10 ∧ U 0 = 1 ∧ carry (nextColumns U L) 1 = 0"));
 check("Room result exact",H.canon(parsed[1].conclusion)===H.canon("i + 1 < L"));
 const oldName="same_u26_nine_one_nine_fourteen_nine_supplies_cover";
 for(const [tag,newS,oldS,prefix] of [["source",source,parent,""],["literal",audit,parentAudit,"literal_"]]){
  const n=parse(newS,prefix+names[2]),o=parse(oldS,prefix+oldName),parts=H.firstConj(n.conclusion);
  check(tag+" exact old51 telescope",H.canon(n.telescope)===H.canon(o.telescope));
  check(tag+" entire old conclusion retained",H.canon(H.outer(parts[0]))===H.canon(H.outer(o.conclusion)));
  check(tag+" only global head and room appendix",H.canon(parts[1])===H.canon(appendix));
 }
 const actual=parsed[2];
 check("Full exact parent application once",actual.body.split("P196.Research.NormalSixteenFourteenNineCover."+oldName).length-1===1 && H.canon(actual.body).includes(H.canon("P196.Research.NormalSixteenFourteenNineCover."+oldName+" "+actual.binders.join(" "))));
 check("No witness reselection in actual attachment",!/\b(?:obtain|choose|Classical\.choose|Exists\.choose)\b/.test(actual.body));
 check("Whole previous proof retained",actual.body.includes("refine ⟨previous, heads.1, heads.2.1, heads.2.2, ?_⟩"));
 check("Actual room uses same head width and carry",H.canon(actual.body).includes(H.canon("one_head_reflected_next_one_forces_room U L i hU heads.2.1 hcU inside reflected")) && actual.body.includes("rw [hLW] at room"));
 const ref=JSON.parse(b["reference/FOUNDATION_BINDINGS.json"]),pin=F.fingerprint(foundation);
 check("Whole exact foundation",pin.bytes===ref.bytes&&pin.sha256===ref.sha256&&pin.git_blob_sha1===ref.git_blob_sha1);
 for(const [name,span] of Object.entries(ref.spans)){
  const d=parse(foundation,name);check("Exact foundation public span "+name,foundation.slice(d.start,d.start+span.length)===span && foundation.split(span).length-1===1);
 }
 const privateProof=parse(source,"one_head_first_next_carry_zero");
 check("Private carry proof arity",privateProof.arity===5);
 check("Private carry proof exact conclusion",H.canon(privateProof.conclusion)===H.canon("carry (nextColumns U L) 1 = 0"));
 check("Private proof actual nongrowing equation",H.canon(privateProof.body).includes(H.canon("next_column_no_overflow U L 0 hU.1 hU.2.2.2.1 hcU")));
 check("Private proof legal reflected bit bound",H.canon(privateProof.body).includes(H.canon("carry_bounded U L hU.2.2.1 (L - 1) (Nat.sub_le _ _)")));
 check("Head transfer first carry equations",parsed[0].body.includes("change (A 0 + 0) / 10 = 0")&&parsed[0].body.includes("change (P 0 + 0) / 10 = 1"));
 check("Head transfer exact growing outer equations",H.canon(parsed[0].body).includes(H.canon("next_column_overflow_outer A V hA.1 hGrowA"))&&H.canon(parsed[0].body).includes(H.canon("next_column_overflow_outer P W hP.1 hGrowP")));
 check("Head transfer SAME emissions",H.canon(parsed[0].body).includes(H.canon("hAP 0 (by omega)"))&&H.canon(parsed[0].body).includes(H.canon("hPU 0 (by omega)")));
 check("Strict room terminal contradiction",parsed[1].body.includes("have last : L - i = 1 := by omega")&&parsed[1].body.includes("rw [last, firstZero] at reflected"));
 const provenance=JSON.parse(b["PROVENANCE.json"]);
 check("Declared source byte identity",JSON.stringify(F.fingerprint(source))===JSON.stringify(provenance.source));
 check("Declared audit byte identity",JSON.stringify(F.fingerprint(audit))===JSON.stringify(provenance.audit));
 check("Exact retained parent source",JSON.stringify(F.fingerprint(parent))===JSON.stringify(provenance.parent.source));
 check("Exact retained parent audit",JSON.stringify(F.fingerprint(parentAudit))===JSON.stringify(provenance.parent.audit));
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_CURRENT_INDEPENDENT_SOURCE_DELTA":"REVIEW_FINDINGS",candidate:"8ef31339f08e7e2ed111d090168e108d3dc0594b",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,public_arities:arities,source_byte_changes:0,native_runs:0,author_or_historical_suite_runs:0,admitted:false,P196:"UNDECIDED"};
}
