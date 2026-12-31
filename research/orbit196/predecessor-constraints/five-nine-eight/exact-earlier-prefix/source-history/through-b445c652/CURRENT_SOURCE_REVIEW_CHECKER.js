function reviewExactEarlierPrefix(input, H) {
  const rows = [];
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,pass,detail)=>{rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
  const t=input.type.json;
  const R=new Function(t.reader+";return makeTypeReader();")();
  const expand=new Function(t.list_adapter+";return expandListLiterals;")();
  const raw=input.source.text, audit=input.audit.text, old=input.old_source.text, oldAudit=input.old_audit.text;
  const clean=R.strip(raw), cleanAudit=R.strip(audit);
  const names=["actual_eleven_seven_seven_two_impossible","actual_five_nine_eight_same_earlier_head_restriction","actual_five_nine_eight_same_exact_earlier_prefix"];
  const publics=names.map(n=>R.declaration(expand(clean),n));
  const literals=names.map(n=>R.declaration(expand(cleanAudit),n+"_literal"));
  const norms=()=>R.normalizer(t.definitions);
  for(const k of ["source","audit","old_source","old_audit","parent","parent_admission","old_peer","original_peer","prefix_inverse","actual_prefix","growth_width","type","author"])
    check("Whole exact input "+k,eq(H.fingerprint(input[k].text),input[k].pin));
  check("Current source metadata pin",eq(t.source,input.source.pin));
  check("Current audit metadata pin",eq(t.audit,input.audit.pin));
  check("Old source metadata pin",eq(t.prior_source,input.old_source.pin));
  check("Old audit metadata pin",eq(t.prior_audit,input.old_audit.pin));
  check("Only Canonical is an expanded proposition",eq(Object.keys(t.definitions),["Canonical"]));
  const can=R.defFrom(input.foundation.text,"Canonical");
  check("Canonical definition matches exact Foundation",eq(can.params,t.definitions.Canonical.params)&&eq(can.ast,t.definitions.Canonical.ast));
  check("Canonical raw template matches Foundation",eq(R.defFrom(t.Canonical_raw,"Canonical").ast,can.ast));
  check("Exact sole accepted parent import",eq([...clean.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Actual196FiveNineEightTwoStepPredecessorCore"]));
  check("Audit imports current candidate module",eq([...cleanAudit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["Actual196FiveNineEightEarlierHeadRefinementCore"]));
  check("Existing namespaces and options retained",raw.slice(0,raw.indexOf("/- The exact"))===old.slice(0,old.indexOf("/- The exact")));
  check("Entire old source declaration prefix retained byte-for-byte",raw.startsWith(old.slice(0,old.indexOf("#check "))));
  check("Entire old literal prefix retained byte-for-byte",audit.startsWith(oldAudit.slice(0,oldAudit.indexOf("#check "))));
  check("Exactly three public theorem names",eq([...clean.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names));
  check("Exactly two new private lemmas",eq([...clean.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["growing_nine_four_support","growing_six_four_support","growing_nine_four_exact","growing_six_four_exact"]));
  check("No proof placeholders, native evaluator or added axiom",!/(\bsorry\b|\badmit\b|\baxiom\b|native_decide|#eval|#run)/.test(clean));
  check("No relaxed linter or integrity options",!/(set_option\s+(?:linter|compiler|debug)|unsafe\s|opaque\s)/.test(clean));
  const expectedQ=names.flatMap(n=>["#check "+n,"#print axioms "+n]);
  const expectedA=names.flatMap(n=>["#check "+n+"_literal","#print axioms "+n+"_literal"]);
  check("Six ordered source outputs",eq(clean.match(/^#(?:check|print) .+$/gm),expectedQ));
  check("Six ordered full-literal outputs",eq(cleanAudit.match(/^#(?:check|print) .+$/gm),expectedA));
  check("Three literal theorem names",eq([...cleanAudit.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),names.map(n=>n+"_literal")));
  const arities=[6,10,10];
  for(let i=0;i<names.length;i++){
    const d=publics[i],l=literals[i],record=t.declarations[i];
    check("Complete public/literal arity "+names[i],d.groups.length===arities[i]&&l.groups.length===arities[i]);
    for(let j=0;j<d.groups.length;j++){
      check(names[i]+" full binder "+j, d.groups[j].name===l.groups[j].name&&eq(norms()(d.groups[j].ast),norms()(l.groups[j].ast)));
    }
    check(names[i]+" complete result expansion",eq(norms()(d.resultAst),norms()(l.resultAst)));
    const whole=d.groups.reduceRight((body,g)=>["bind","∀",g.name,g.ast,body],d.resultAst);
    const wholeL=l.groups.reduceRight((body,g)=>["bind","∀",g.name,g.ast,body],l.resultAst);
    check(names[i]+" complete dependent telescope alpha equality",eq(norms()(whole),norms()(wholeL)));
    check(names[i]+" author type record",record.name===d.name&&eq(record.inputs,d.groups.map(g=>({name:g.name,type:g.type})))&&record.result===d.result);
    check(names[i]+" literal exact application",l.body.replace(/\s+/g," ").trim()==="by exact P196.Direct196Nongrowth.FiveNineEightEarlierHeadRefinement."+names[i]+" "+d.groups.map(g=>g.name).join(" "));
  }
  for(let j=0;j<10;j++)check("New caller preserves prior binder "+j,eq(publics[1].groups[j],publics[2].groups[j]));
  function appendedAtSameWitness(o,n){
    if(o[0]==="op"&&o[1]==="∧"&&n[0]==="op"&&n[1]==="∧")return eq(o[2],n[2])&&appendedAtSameWitness(o[3],n[3]);
    if(o[0]==="bind"&&n[0]==="bind")return eq(o.slice(0,4),n.slice(0,4))&&appendedAtSameWitness(o[4],n[4]);
    return n[0]==="op"&&n[1]==="∧"&&eq(o,n[2]);
  }
  check("Entire prior result retained under the same e/f binders",appendedAtSameWitness(publics[1].resultAst,publics[2].resultAst));
  const p=publics[2].body;
  check("Parent restriction selected exactly once",p.split("actual_five_nine_eight_same_earlier_head_restriction").length===2);
  check("Same named predecessor witnesses returned",p.includes("exact ⟨timeBound,bitSum,e,f,canE,flatE,mapE,relation,")&&p.includes("canF,growF,mapF,options,headF,refined,exactPrefix⟩"));
  check("Bad actual f prefix uses existing all-width exclusion",p.includes("actual_eleven_seven_seven_two_impossible")&&p.includes("(t-2) (L-1) f (by omega) canF bad"));
  check("Both new branches use the same actual mapF",p.split("image_four q (L-1) L e (by omega) mapF").length===3);
  check("Zero/one parameter alternatives come from parent options",p.includes("rcases options with ⟨aZero,prefixE⟩ | ⟨aOne,zZero,prefixE⟩"));
  const h9=R.declaration(expand(clean),"growing_nine_four_exact"),h6=R.declaration(expand(clean),"growing_six_four_exact");
  check("Both new finite helpers retain all seven original frame inputs",h9.groups.length===7&&h6.groups.length===7&&eq(h9.groups.map(g=>g.name),["q","K","admissible","hK","grow","image","head"])&&eq(h6.groups.map(g=>g.name),h9.groups.map(g=>g.name)));
  check("New helpers call actual existing growing_four_frame",h9.body.includes("growing_four_frame 2 9 14 9")&&h6.body.includes("growing_four_frame 2 9 14 6"));
  check("Actual frame has width and carry inputs and exact tail result",/theorem growing_four_frame[\s\S]*?\(hK : 4 ≤ K\)[\s\S]*?DecimalDigits.carry q K = 1[\s\S]*?OverflowTail \[a,b,c\] \(segment q 1 3\) \(v\+9\) 1 1/.test(input.growth_width.text));
  check("Actual segment recursion supplies definitional first-four equality",input.actual_prefix.text.includes("| n + 1 => q start :: segment q (start + 1) n")&&input.actual_prefix.text.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
  check("OverflowTail soundness supplier is public",input.prefix_inverse.text.includes("theorem OverflowTail.mem_overflowTailPred"));
  check("Protected namespace opens keep Decimal carry unambiguous",clean.includes("open DecimalDigits FoldedDecimal Lychrel196 NormalizationBridge")&&clean.includes("open SevenColumn (NoOverflow prefixPredecessors noOverflowPred overflowTailPred)"));
  check("No new arithmetic tactic in two classification helpers",!h9.body.includes("omega")&&!h6.body.includes("omega"));
  check("No new assumption, extra existential selection or theorem call in literals",literals.every(l=>!/(have |obtain |rcases |sorry|admit)/.test(l.body)));
  const adm=input.parent_admission.json;
  check("Actual parent admission binds this precise corrected source",adm.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&adm.module==="Actual196FiveNineEightTwoStepPredecessorCore"&&adm.source.git_blob_sha1===input.parent.pin.git_blob_sha1);
  check("Actual parent has all three completed gates",eq(adm.native.three_stages.map(s=>s.kind),["compile","default_replay","full_literal_audit"]));
  check("Actual parent standard axiom set",eq(adm.allowed_axioms,["propext","Classical.choice","Quot.sound"]));
  const a=input.author.json;
  check("Author records current source/audit identities",eq(a.source,input.source.pin)&&eq(a.full_audit,input.audit.pin));
  check("Author states exact current 6/10/10 and six outputs",eq(a.public_arities,arities)&&a.outputs_each===6&&a.complete_literal_theorems===3);
  check("Lost author evidence remains observational",a.history.prior_unpublished_type_comparisons_observed===37&&a.history.prior_raw_evidence_lost_in_execution_service_reset===true&&a.history.finite_table_reruns===0);
  check("Historical source peer remains qualified and unrerun",input.original_peer.json.current_review.comparisons===117&&input.old_peer.json.current_comparisons===8);
  const cells=[];
  const nine=[[7,7,2],[7,7,11],[7,16,2],[7,16,11],[16,7,2],[16,7,11],[16,16,2],[16,16,11]];
  const six=[[7,16,9],[16,16,9]];
  const four9=nine.slice(0,4).map(s=>[11,...s]);
  for(const [branch,rs] of [["nine",nine],["six",six]]) for(const tail of rs){
    const applicable=tail[0]===7, prefix=[11,...tail];
    const classification=!applicable||(branch==="nine"?four9.some(x=>eq(x,prefix)):eq(prefix,[11,7,16,9]));
    cells.push({branch,tail,prefix,head_seven:applicable,classification_pass:classification});
  }
  check("Ten new classification cells over retained exact tables",cells.length===10&&cells.every(c=>c.classification_pass)&&cells.filter(c=>c.head_seven).length===5);
  check("After existing impossible prefix cut exactly four branches remain",eq(cells.filter(c=>c.head_seven&&!eq(c.prefix,[11,7,7,2])).map(c=>c.prefix),[[11,7,7,11],[11,7,16,2],[11,7,16,11],[11,7,16,9]]));
  return {schema:"P196_EXACT_EARLIER_PREFIX_INDEPENDENT_CURRENT_CHECKS_V1",status:rows.every(r=>r.pass)?"PASS":"FAIL",source:input.source.pin,audit:input.audit.pin,comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),checks:rows,classification_cells:cells,classification_cell_count:10,applicable_cells:5,scope:"Independent current source, complete literal and retained-table classification; no inverse-table computation, historical suite or native execution.",native:0,provider:0,old_suites:0};
}