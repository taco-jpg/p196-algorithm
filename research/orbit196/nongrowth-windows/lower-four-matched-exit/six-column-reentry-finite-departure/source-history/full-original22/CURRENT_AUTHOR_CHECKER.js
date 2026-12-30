function checkSource289(input,H){
 const R=new Function(input.reader+";return makeTypeReader();")();
 const rows=[];
 function add(label,condition,evidence){rows.push({label,pass:!!condition,evidence});}
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const defs=input.definitions;
 const norm=a=>R.normalizer(defs)(a);
 const src=R.declaration(input.source,"same_selected_six_column_reentry_finite_departure");
 const lit=R.declaration(input.full,"same_selected_six_column_reentry_finite_departure_literal");
 const parent=R.declaration(input.parentSource,"same_selected_base_one_five_zero_lower_four_return");
 const parentLit=R.declaration(input.parentFull,"same_selected_base_one_five_zero_lower_four_return_literal");
 add("source whole fingerprint",equal(H.fingerprint(input.source),input.sourcePin),input.sourcePin);
 add("full literal whole fingerprint",equal(H.fingerprint(input.full),input.fullPin),input.fullPin);
 add("exact original22 input count",src.groups.length===22&&lit.groups.length===22,src.groups.map(g=>g.name));
 for(let i=0;i<22;i++){
  add("original input "+(i+1)+" retained",equal(src.groups[i],parent.groups[i]),src.groups[i].name);
  add("full literal input "+(i+1),src.groups[i].name===lit.groups[i].name&&equal(norm(src.groups[i].ast),norm(lit.groups[i].ast)),src.groups[i].name);
 }
 add("entire parent source result is first conjunct",src.resultAst[0]==="op"&&src.resultAst[1]==="∧"&&equal(src.resultAst[2],parent.resultAst),H.fingerprint(parent.result));
 add("entire old full result is literal first conjunct",equal(lit.resultAst[2],parentLit.resultAst)&&input.full.includes("("+parentLit.result+") ∧"),H.fingerprint(parentLit.result));
 add("complete new full result equality",equal(norm(src.resultAst),norm(lit.resultAst)),H.fingerprint(JSON.stringify(norm(src.resultAst))));
 add("sole direct import is actual268",equal([...input.source.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["OneEightLow111BaseOneFiveZeroLowerFourReturnCore"]),null);
 add("audit imports only current source",equal([...input.full.matchAll(/^import\s+(.+)$/gm)].map(m=>m[1]),["OneEightLow111SixColumnReentryFiniteDepartureCore"]),null);
 add("actual268 source admission join",input.admission.source.git_blob_sha1===H.fingerprint(input.parentSource).git_blob_sha1&&input.admission.source.sha256===H.fingerprint(input.parentSource).sha256,input.admission.source);
 add("actual268 full-audit admission join",input.admission.full_literal_audit.git_blob_sha1===H.fingerprint(input.parentFull).git_blob_sha1,input.admission.full_literal_audit);
 add("actual268 three-gate admission retained",input.admission.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT",input.admission.native);
 const guard=defs.SixColumnReentryGuard.raw.body;
 const expectedGuard="let Q := nextColumns (nextColumns (nextColumns U L) L) L\nP (finish+1)=1 ∧ Q (finish+1)=11 ∧ U ((finish+1)+1)=9 ∧ Q ((((finish+1)+1)+1)+1)=15 ∧ U (((((finish+1)+1)+1)+1)+1)=5 ∧ Q (((((finish+1)+1)+1)+1)+1)=0";
 add("six exact Source268 dispatch premises",equal(norm(R.parse(guard)),norm(R.parse(expectedGuard))),guard);
 function flatten(a,op){return a[0]==="op"&&a[1]===op?[...flatten(a[2],op),...flatten(a[3],op)]:[a];}
 const atoms=flatten(norm(R.parse(expectedGuard)),"∧");
 const terminal=flatten(norm(defs.SixColumnDeparture.ast),"∨");
 add("six explicit ordered departure alternatives",terminal.length===6,terminal.length);
 function conjunction(xs){return xs.length===1?xs[0]:["op","∧",xs[0],conjunction(xs.slice(1))];}
 for(let i=0;i<6;i++){
  const neg=["op","≠",atoms[i][2],atoms[i][3]];
  const expected=conjunction([...atoms.slice(0,i),neg]);
  add("terminal alternative "+(i+1)+" preserves its successful prefix",equal(terminal[i],expected),null);
 }
 const first=defs.SixColumnFirstDeparture.raw.body;
 const firstNeed=[
  "(finish+6*count)+2<W",
  "LowerFourMatchedExit P U W L (finish+6*count)",
  "(SixColumnReentryGuard P U L (finish+6*count) → False)",
  "SixColumnDeparture P U L (finish+6*count)",
  "(count=0 ∨ P ((finish+6*count)+1)=0 ∨",
  "(∀ t,t≤count → LowerFourMatchedExit P U W L (finish+6*t))",
  "BaseOneFiveZeroLowerFourReturn P U W L (finish+6*t)",
  "W-(finish+6*(t+1))<W-(finish+6*t)"
 ];
 firstNeed.forEach((text,i)=>add("SAME finite-chain field "+(i+1),first.includes(text),text));
 const privateNames=[...input.source.matchAll(/^private theorem\s+(\w+)/gm)].map(m=>m[1]);
 add("ten bounded private proof helpers",privateNames.length===10,privateNames);
 const exact=R.declaration(input.source,"exact_return_step");
 add("actual selected return equality used",exact.body.includes("have sameIndex : returnFinish=finish+6 := same"),exact.body);
 add("complete chosen return is retained before index transport",exact.body.includes("rcases returned with ⟨_,_,returnFinish,packet,same,base⟩")&&exact.body.includes("rw [sameIndex] at state room base"),null);
 const prepend=R.declaration(input.source,"prepend_return");
 add("finite witness prepend retains original count and all fields",prepend.body.includes("⟨count,room,lastEntry,lastNot,lastDeparture,lastBase,entries,edges⟩"),null);
 add("zero-step branch retained",R.declaration(input.source,"immediate_departure").body.includes("⟨0,entry_room")&&R.declaration(input.source,"immediate_departure").body.includes("Or.inl rfl"),null);
 add("later raw-base0-or1 alternative retained",prepend.body.includes("rcases lastBase with zero | positive")&&prepend.body.includes("exact current.2.2"),null);
 const fuel=R.declaration(input.source,"finite_departure_by_fuel");
 add("actual Nat fuel induction",fuel.body.includes("induction fuel with")&&fuel.result.includes("W-finish≤fuel"),null);
 add("recursive call uses actual plus-six entry",fuel.body.includes("ih (finish+6)")&&fuel.body.includes("current.1"),null);
 add("public initial fuel is W-finish",src.body.includes("(W-finish) finish (Nat.le_refl (W-finish)) atExit"),null);
 add("public proof builds a reusable SAME-context step",src.body.includes("P U W L i hP hU hT hR hQ hLW hGrowP hPU hP0")&&src.body.includes("hcU hcT hcR hcQ hcB hcC hsmall state"),null);
 add("all six exact branch proofs passed to accepted268",src.body.includes("current.2 guard.1 guard.2.1 guard.2.2.1\n      guard.2.2.2.1 guard.2.2.2.2.1 guard.2.2.2.2.2"),null);
 add("public proof has no omega",!/\bomega\b/.test(src.body),null);
 add("arithmetic tactics isolated to four Nat-only helpers",privateNames.filter(n=>/\bomega\b/.test(R.declaration(input.source,n).body)).join(",")==="index_shift,no_zero_fuel,advance_fuel,advance_rank",null);
 add("no unsafe proof placeholders",!/(^|\s)(sorry|admit|axiom|native_decide)(\s|$)/m.test(R.strip(input.source))&&!/(^|\s)(sorry|admit|axiom|native_decide)(\s|$)/m.test(R.strip(input.full)),null);
 add("one public source endpoint",equal([...input.source.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["same_selected_six_column_reentry_finite_departure"]),null);
 add("one public full literal endpoint",equal([...input.full.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["same_selected_six_column_reentry_finite_departure_literal"]),null);
 add("exact source2 queries",equal([...input.source.matchAll(/^#(?:check|print axioms)\s+(.+)$/gm)].map(m=>m[0]),["#check same_selected_six_column_reentry_finite_departure","#print axioms same_selected_six_column_reentry_finite_departure"]),null);
 add("exact audit2 queries",equal([...input.full.matchAll(/^#(?:check|print axioms)\s+(.+)$/gm)].map(m=>m[0]),["#check same_selected_six_column_reentry_finite_departure_literal","#print axioms same_selected_six_column_reentry_finite_departure_literal"]),null);
 add("bounded unchanged proof resources",input.source.includes("set_option maxHeartbeats 8000000")&&input.full.includes("set_option maxHeartbeats 8000000")&&input.source.includes("set_option maxRecDepth 2048")&&input.full.includes("set_option maxRecDepth 2048"),null);
 return {schema:"p196-source289-current-author-comparisons-v1",scope:"current source, exact full literal and accepted268 joins",count:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass),records:rows,native_execution:0,old_suite_execution:0,scalar_screen_execution:0};
}