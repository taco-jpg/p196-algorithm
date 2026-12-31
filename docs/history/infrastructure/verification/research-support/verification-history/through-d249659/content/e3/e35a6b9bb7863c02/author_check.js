function verify(I,SNAPSHOT,ORIGIN,H) {
 const checks=[];
 function need(id,ok,detail){checks.push({id,pass:!!ok,detail});}
 const P=JSON.parse(I.plan_text),O=JSON.parse(ORIGIN),S=JSON.parse(SNAPSHOT).provider_sources;
 const same=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const imports=s=>[...s.matchAll(/^import[ \t]+([A-Za-z0-9_. \t]+)/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 const sorted=x=>x.slice().sort();
 for(const k of ["source","audit"]){
  need(k+".bytes",H.utf8(I[k]).length===I.pins[k].bytes,"complete string");
  need(k+".sha256",H.sha256(I[k])===I.pins[k].sha256,"complete string");
 }
 need("origin.bytes",H.utf8(ORIGIN).length===I.origin_plan.bytes,"complete existing origin plan");
 need("origin.sha256",H.sha256(ORIGIN)===I.origin_plan.sha256,"whole literal plan");
 need("snapshot.bytes",H.utf8(SNAPSHOT).length===I.accepted_source_snapshot.bytes,"complete retained source snapshot");
 need("snapshot.sha256",H.sha256(SNAPSHOT)===I.accepted_source_snapshot.sha256,"whole literal snapshot");
 need("count.accepted",Object.keys(P.providers).length===138,"exact minimal accepted closure");
 need("count.pending",Object.keys(P.pending_providers).length===0,"no pending mathematical parent");
 need("count.target",P.targets.length===1,"single new module");
 for(const [n,r] of Object.entries(P.providers)){
  need(n+".literalRow",same(r,O.providers[n]),"original qualification and all metadata preserved");
  need(n+".sourceBytes",typeof S[n]==="string"&&H.utf8(S[n]).length===r.source.bytes,"actual complete existing source");
  need(n+".sourceSHA",typeof S[n]==="string"&&H.sha256(S[n])===r.source.sha256,"existing source identity only");
  need(n+".imports",same(sorted(imports(S[n])),sorted(r.imports)),"actual source import set");
 }
 const t=P.targets[0],g=Object.fromEntries([...Object.entries(P.providers).map(([n,r])=>[n,r.imports]),[t.module,t.imports]]);
 need("target.imports",same(imports(I.source),t.imports),"actual new source imports");
 need("graph.literal",same(g,P.graph),"selected graph");
 const seen=new Set(),active=new Set(),order=[],roots=new Set();let cycle=false;
 function visit(n){if(!g[n]){roots.add(n);return;}if(active.has(n)){cycle=true;return;}if(seen.has(n))return;active.add(n);for(const v of g[n])visit(v);active.delete(n);seen.add(n);order.push(n);}
 visit(t.module);
 need("graph.acyclic",!cycle,"depth-first traversal");
 need("graph.reachable",seen.size===139&&seen.size===Object.keys(g).length,"every selected provider used");
 need("graph.order",same(order,P.topological_order),"actual dependency order");
 need("graph.projectEdges",Object.values(g).flat().filter(x=>x.startsWith("P196.")).length===210&&P.project_import_edges===210,"210 project edges");
 need("graph.standardRoots",same(sorted([...roots]),["Lean","Std"]),"only existing standard roots");
 for(const a of I.accepted_apis){
  need(a.module+"."+a.name+".wholeDeclaration",S[a.module].includes(a.declaration),"entire retained declaration text");
  need(a.module+"."+a.name+".pin",same(a.source_pin,P.providers[a.module].source),"same selected supplier source");
 }
 const privateNames=["NgCell","ng_cell","ng_old_inverse","growing_emission","actual_room_five_of_three","nongrowing_next_cut","growing_next_cut"];
 for(const n of privateNames){
  const a=I.accepted_apis.find(x=>x.name===n);
  need("alias.Ten."+n,!!a&&/^private (?:theorem|def) /.test(a.declaration)&&I.source.includes("accepted103119Ten["+n+"]"),"official direct private-name reference");
 }
 need("alias.Escape",I.source.includes("accepted103119Escape[ten_head_growing_four_frame]")&&I.accepted_apis.some(a=>a.name==="ten_head_growing_four_frame"&&a.declaration.startsWith("private theorem")),"exact accepted special head10 frame");
 need("macro.mechanism",(I.source.match(/Lean\.mkPrivateNameCore/g)||[]).length===2,"two exact module/namespace pairs");
 need("no.privateCopies",I.accepted_apis.filter(a=>a.declaration.startsWith("private ")).every(a=>!I.source.includes(a.declaration)),"zero copied accepted private proof bodies");
 need("scope.fullHeader",I.source.includes(I.contracts.theorem_header+" := by"),"complete unguarded theorem type");
 need("scope.fullPredicate",I.source.includes(I.contracts.predicate_decl),"complete source predicate");
 const rhs=I.contracts.predicate_decl.slice(I.contracts.predicate_decl.indexOf(":=")+2).trim();
 need("audit.expandedBody",I.audit.includes("("+rhs+") := rfl"),"whole expanded predicate, not a partial projection");
 need("audit.fullTheorem",I.audit.includes(I.contracts.theorem_audit),"complete typed theorem assertion");
 for(const n of ["previous_ten_three_eleven_nine","TenThreeElevenNineEarlierAt"]){
  const p="#print axioms Direct196Overflow.BTenThreeElevenNineReturn."+n;
  need("print."+n,I.source.includes(p)&&I.audit.includes(p),"source and full audit");
 }
 need("public.count",(I.source.match(/^theorem /gm)||[]).length===1&&(I.source.match(/^def /gm)||[]).length===1,"one theorem, one predicate");
 need("no.admission",!/(^|\s)(sorry|admit|axiom)(\s|$)/m.test(I.source),"source text only");
 need("no.nativeTactic",!/native_decide|run_tac|\bby_contra\b/.test(I.source),"no native or unsupported contradiction shortcut");
 need("no.reservedBinder",!/(?:have|let|intro|obtain|rcases)\s+prefix\b/.test(I.source),"measured bare-prefix parser issue absent");
 need("same.selectedOnce",(I.source.match(/ZeroGapASecondActual\.previous_columns/g)||[]).length===1,"one canonical predecessor selection");
 need("same.mapInBody",rhs.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"),"full own-width map");
 need("same.modeRelations",rhs.includes("NoOverflow [10,3,11,9]")&&rhs.includes("OverflowTail [3,11,9]"),"both complete relations retained");
 need("same.freeBits",rhs.includes("∃ a b f : Nat,a<2 ∧ b<2 ∧ f<2"),"all three growing bits quantified");
 need("same.boundary7",rhs.includes("(R=7 → b=0 ∧ f=a)"),"live width7 correlation retained");
 need("same.boundary8",rhs.includes("(R=8 → f=b)"),"live width8 correlation retained");
 const result=new Function(I.scalar_program)();
 need("scalar.reproducible",same(result,I.scalar_results),"execute original finite carry equations");
 need("scalar.NG",result.nongrowing_match&&result.exact_nongrowing.length===1,"exact [5,1,15,14] profile");
 need("scalar.G",result.growing_match&&result.exact_growing.length===8,"all eight bits, low1 zero");
 need("scalar.neutral9",result.ng_cell_match,"unique low1/high1 emitted9 cell");
 for(const c of result.corners){
  const expected={NG:{5:0,6:0,7:0,8:0,9:5},G:{5:0,6:0,7:2,8:4,9:40}}[c.mode][c.R];
  need("corner."+c.mode+"."+c.R,c.count===expected,{count:c.count,qualification:"admissible local arrays, not orbit occurrences"});
 }
 need("failed.approaches",I.failed_approaches.observations.length===5,"remaining branches and failed stronger claims recorded");
 need("ownership.comment",I.coordination.owned_comment===8195182063&&I.coordination.root8136809071_untouched,"exact owned comment, Root ledger untouched");
 need("english.argument",!/[\u4e00-\u9fff]/.test(I.argument),"English repository document");
 need("limits",I.limits.source_only&&Object.entries(I.limits).filter(([k])=>!["source_only","independent_peer"].includes(k)).every(([,v])=>v===0),"static source review only");
 const assessments=[
  "The entry has exactly t,n,d, canonical actual row and head4; no age, width or selected-fourth hypothesis.",
  "Nongrowing10/3/11 use accepted inverse; the remaining9 cell retains its low/high1/1 state and uniquely gives14.",
  "The legal growing head9/low1zero case is retained and its actual reverse carry selects second13.",
  "The two accepted growing balances retain all a,b,f and the final physical reverse equation.",
  "The predecessor is selected once; both modes use its complete same-width map and actual canonical witness.",
  "Current width5 is excluded by its own odd center11; no predecessor parity is substituted.",
  "Nongrowing R6 reflection and R7/R8 physical carry collisions give R>=9.",
  "Growing R5/R6 reflection gives R>=7, while its live R7 andR8 implications remain in the body.",
  "Actual predecessor width>=5 supplies age3; natural subtraction yields current age>=4.",
  "The full audit checks the only public theorem and the entire literal predicate; no exclusion beyond the stated incoming return is claimed.",
  "Exact138 existing rows preserve all original authority qualifications; no supplier gate or binary action is inferred from this source packet."
 ];
 return {schema:"p196-103119-author-review-v1",status:"AUTHOR_STATIC_SOURCE_CHECKS_ONLY_NATIVE_PENDING",
  checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,assessments,
  counts:{accepted:138,pending:0,nodes:139,project_edges:210,theorems:1,predicates:1,apis:19},
  native_actions:0,accepted_proof_replays:0,object_reads:0,source_mutations_by_checker:0};
}
return verify(INPUT,SOURCE_SNAPSHOT,ORIGIN_PLAN,HASH);