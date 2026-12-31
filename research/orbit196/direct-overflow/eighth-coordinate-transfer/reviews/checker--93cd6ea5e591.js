return function reviewEighthLift(files,refs,definitions,pin){
 const checks=[];const ok=(name,value,detail=null)=>checks.push({name,pass:!!value,...(detail===null?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,""),strip=s=>s.replace(/\/-![\s\S]*?-\//g,"").replace(/\/--[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),queries=s=>[...s.matchAll(/^#(check|print axioms)\s+(\S+)\s*$/gm)].map(x=>[x[1],x[2]]);
 for(const [k,p]of Object.entries(refs.files))ok("pin."+k,eq(pin(files[k]),p));
 for(const [k,p]of Object.entries(refs.selected))ok("selected."+k,pin(files[k]).git_blob===p);
 const src=files.source,clean=strip(src),p=JSON.parse(files.plan),b=JSON.parse(files.basis),original=JSON.parse(files.originalPlan),ready=JSON.parse(files.ready),target=p.targets[0],ns="Direct196Overflow.EighthBoundaryLift",mod="P196."+ns,names=["inferredGrowth_actual","actual_eighth_lift"],allNames=definitions.map(x=>x.name).concat(names),fullNames=allNames.map(n=>ns+"."+n);
 ok("source.public.definitions",eq([...clean.matchAll(/^def\s+(\w+)/gm)].map(x=>x[1]),definitions.map(x=>x.name)));
 ok("source.public.theorems",eq([...clean.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),names));
 ok("source.private.helper",eq([...clean.matchAll(/^private theorem\s+(\w+)/gm)].map(x=>x[1]),["growing_emission"]));
 ok("source.no.bypass",!/\b(sorry|admit|axiom|opaque|unsafe|native_decide|run_tac|implemented_by|extern|by_contra)\b/.test(clean));
 ok("source.autoImplicit.false",src.includes("set_option autoImplicit false"));
 ok("source.async.false",src.includes("set_option Elab.async false"));
 for(const d of definitions){
  const i=src.indexOf("def "+d.name),a=src.indexOf(":=",i),end=src.indexOf("\n\n",a);
  ok("definition.signature."+d.name,norm(src.slice(i+("def "+d.name).length,a))===norm(d.parameters+" : "+d.type));
  ok("definition.body."+d.name,norm(src.slice(a+2,end))===norm(d.body));
  ok("full.definition.body."+d.name,norm(files.full).includes(norm("example : "+d.name+" = (fun "+d.parameters+" => "+d.body+") := rfl")));
 }
 const types=[
 "(n m : Nat) (q r : Nat → Nat) (room : 8≤n) (ad : Admissible n q) (width : nextWidth q n=m) (maps : ∀ i,i<m → nextColumns q n i=r i) : inferredGrowth (wordPrefix q 7) (wordPrefix r 7)=carry q n",
 "(n m : Nat) (q r : Nat → Nat) (allowed : List Nat) (room : 8≤n) (ad : Admissible n q) (width : nextWidth q n=m) (maps : ∀ i,i<m → nextColumns q n i=r i) (permitted : r 7 ∈ allowed) : (q 7,carry q (n-7)) ∈ liftCandidates (wordPrefix q 7) (wordPrefix r 7) allowed"
 ];
 names.forEach((n,k)=>{const i=src.indexOf("theorem "+n),a=src.indexOf(":= by",i);ok("source.theorem.type."+n,norm(src.slice(i+("theorem "+n).length,a))===norm(types[k]));ok("full.theorem.type."+n,norm(files.full).includes(norm("example "+types[k]+" :=")));});
 ok("full.theorem.applications",files.full.includes("inferredGrowth_actual n m q r room ad width maps")&&files.full.includes("actual_eighth_lift n m q r allowed room ad width maps permitted"));
 ok("full.literal.examples",(files.full.match(/^example\b/gm)||[]).length===7);
 ok("source.queries",eq(queries(src),allNames.map(n=>["print axioms",n])));
 ok("full.queries",eq(queries(files.full),fullNames.map(n=>["print axioms",n])));
 ok("imported.queries",eq(queries(files.imported),fullNames.flatMap(n=>[["check",n],["print axioms",n]])));
 ok("events",eq(p.ordered_native_events,[7,0,14,7]));
 ok("source.import",eq(imports(src),["P196.Agent104P620Witness.ActualPrefix"]));
 ok("full.import",eq(imports(files.full),[mod]));
 ok("imported.import",eq(imports(files.imported),[mod]));
 ok("growing.helper.original.emission",src.includes("folded_emission_overflow q n i inside one"));
 ok("growing.helper.reflection",src.includes("ad.2.2.2.1 (i-1) (by omega)")&&src.includes("show n-1-(i-1)=n-i by omega"));
 ok("growing.helper.output",src.includes("simpa only [extended,reflectedInside,if_true,output,←symmetric] using emitted"));
 ok("mode.full.outer.carry",src.includes("carry_bounded q n ad.2.2.1 n")&&src.includes("folded_carry_transition q n 0"));
 ok("mode.ambiguous.nongrowing",src.includes("have target : r 0=18 := by omega"));
 ok("mode.ambiguous.growing",src.includes("have target : r 0=10 := by omega"));
 ok("mode.other.heads",src.includes("have small : ¬10≤q 0 := by omega")&&src.includes("have large : 10≤q 0 := by omega"));
 ok("both.mode.actual.outer.maps",(src.match(/rw \[maps 0 \(by omega\)\] at emitted/g)||[]).length===2);
 ok("target.room.from.width",(src.match(/have roomNext : n≤m := by/g)||[]).length===2);
 ok("state.x.bound",src.includes("have xBound := ad.2.2.1 7 (by omega)"));
 ok("state.h.bound",src.includes("carry_bounded q n ad.2.2.1 (n-7)"));
 ok("state.k.bound",src.includes("carry_bounded q n ad.2.2.1 (n-8)"));
 ok("state.high.equation",src.includes("have highEquation : (q 7+carry q (n-8))/10=carry q (n-7)")&&src.includes("using reverse.symm"));
 ok("seventh.source.width.index",src.includes("show n-1-6=n-7 by omega"));
 ok("eighth.source.width.index",src.includes("show n-1-7=n-8 by omega"));
 ok("seventh.original.NG",src.includes("folded_emission_no_overflow q n 6"));
 ok("seventh.original.G",src.includes("growing_emission q n 6 ad"));
 ok("seventh.delayed.reverse",src.includes("rw [reverse] at emitted"));
 ok("eighth.original.NG",src.includes("folded_emission_no_overflow q n 7"));
 ok("eighth.original.G",src.includes("growing_emission q n 7 ad"));
 ok("seventh.same.maps",(src.match(/rw \[maps 6 \(by omega\)\] at emitted/g)||[]).length===2);
 ok("eighth.same.maps",(src.match(/rw \[maps 7 \(by omega\)\] at emitted/g)||[]).length===2);
 ok("actual.witness.k",src.includes("refine ⟨carry q (n-8),by omega,highEquation,?_,?_⟩"));
 ok("actual.successor.permitted",src.includes("rw [eighth]\n      exact permitted"));
 ok("finite.list.witnesses",src.includes("refine ⟨q 7,List.mem_range.mpr (by omega),?_⟩")&&src.includes("refine ⟨carry q (n-7),List.mem_range.mpr (by omega),?_⟩"));
 ok("finite.any.original.precedent",files.prefixInverse.includes("simp only [List.any_eq_true, List.mem_range, beq_iff_eq]"));
 ok("finite.decide.original.precedent",files.prefixInverse.includes("decide_eq_true_eq"));
 ok("finite.singleton.original.precedent",files.prefixInverse.includes("List.mem_singleton"));
 ok("if.reflexivity.original.precedent",files.foundation.includes("simp only [nextColumns, hc, ite_true, columnSum, reflected, output]"));
 for(const [name,body]of Object.entries({
  reflected:"carry q (L - i) = (q i + carry q (L - 1 - i)) / 10",
  NG:"nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
  G:"nextColumns q L i = (q i + carry q i) % 10 + extended q L (L - i)",
  bounded:"theorem carry_bounded (q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1"
 }))ok("foundation.API."+name,norm(files.foundation).includes(norm(body)));
 ok("prefix.finite.definition",files.actualPrefix.includes("def wordPrefix")&&files.actualPrefix.includes("def segment"));
 ok("kernel.record.pin",eq(p.parents.recorded_scalar_kernel,pin(files.kernel)));
 for(const [name,needle]of Object.entries({
  domain:"if(g<0)throw Error",
  low:"Math.floor((x+a.at(-1))/10)",
  high:"Math.floor((state.x+k)/10)!==state.h",
  seventhG:"(source[5]+Math.floor((source[6]+state.h)/10))%10",
  eighthG:"(state.x+l[7])%10+(source[6]+state.h)%10",
  eighthNG:"(state.x+l[7])%10+(state.x+k)%10",
  projected:"allowed.some(t=>t.x===image7)",
  dedup:"out.set(key(state),state)"
 }))ok("kernel.literal."+name,files.kernel.includes(needle));
 ok("basis.pin",eq(p.parents.literal_provider_basis,pin(files.basis)));
 ok("original.plan.pin",eq(p.parents.original_source_plan,pin(files.originalPlan)));
 for(const [m,row]of Object.entries(p.providers)){
  ok("basis.row."+m,eq(row,b.providers[m]));
  ok("original.row."+m,eq(row,original.providers[m]));
  ok("original.graph."+m,eq(p.graph[m],original.graph[m]));
  const r=ready.restored_accepted_objects.find(x=>x.module===m);
  ok("ready.identity."+m,!!r&&r.source_git_blob===row.source.git_blob&&r.object_git_blob===row.object.git_blob&&r.source_identity.bytes===row.source.bytes&&r.source_identity.sha256===row.source.sha256&&r.bytes===row.object.bytes&&r.sha256===row.object.sha256);
 }
 for(const [k,m]of Object.entries({foundation:"P196.Foundations.LychrelDigitSums",actualPrefix:"P196.Agent104P620Witness.ActualPrefix",prefixInverse:"P196.Agent104P620Witness.PrefixInverse"})){const x=pin(files[k]),r=p.providers[m].source;ok("source.API.identity."+k,x.git_blob===r.git_blob&&x.bytes===r.bytes&&x.sha256===r.sha256);}
 ok("target.pins",eq(target.source,pin(src))&&eq(target.audit,pin(files.full))&&eq(target.imported_audit,pin(files.imported)));
 ok("target.endpoints",eq(target.query_names,fullNames)&&eq(target.definition_endpoints,definitions.map(d=>ns+"."+d.name))&&eq(target.theorem_endpoints,names.map(n=>ns+"."+n)));
 ok("target.full.declarations",target.full_theorem_count===2&&target.predicate_bodies===5&&target.full_literal_declarations===7);
 ok("target.no.object",target.object===null&&target.status==="SOURCE_ONLY_UNCOMPILED");
 ok("plan.no.pending",Object.keys(p.pending_providers).length===0&&p.pending_provider_count===0);
 const mods=Object.keys(p.graph),roots=new Set(p.standard_roots),pos=new Map(p.topological_order.map((x,i)=>[x,i]));let edges=0,bad=[];
 for(const [m,ds]of Object.entries(p.graph))for(const d of ds){if(roots.has(d))continue;edges++;if(!mods.includes(d)||pos.get(d)>=pos.get(m))bad.push([m,d]);}
 ok("graph.counts",Object.keys(p.providers).length===3&&mods.length===4&&edges===3&&p.node_count===4&&p.project_import_edges===3);
 ok("graph.order",pos.size===4&&bad.length===0,bad);
 const seen=new Set();const visit=m=>{if(seen.has(m)||roots.has(m))return;seen.add(m);for(const d of p.graph[m]||[])visit(d);};visit(mod);ok("graph.reachable",seen.size===4&&p.reachable_node_count===4);
 ok("graph.target.imports",eq(p.graph[mod],imports(src))&&eq(target.imports,imports(src)));
 ok("no.native",p.native_actions===0&&p.provider_replays===0&&p.object_acquisitions===0);
 return {schema:"p196-eighth-lift-distinct-peer-result-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_IDENTITY_REVIEW_ONLY":"FINDINGS",checks:checks.length,failed:checks.filter(x=>!x.pass).length,results:checks,native_calls:0,inverse_evaluations:0,old_dp_replays:0,provider_replays:0};
};