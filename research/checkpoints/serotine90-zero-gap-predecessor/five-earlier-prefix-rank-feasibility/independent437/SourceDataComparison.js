function compareFivePrefixCertificates437(J,U){
 const out=[];
 const add=(id,label,f)=>{try{out.push({id,label,status:f()?"PASS":"FAIL"});}catch(e){out.push({id,label,status:"ERROR",error:String(e)});}};
 const norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const same=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 const auth=w=>same(U.rawIdentity(U.utf8Encode(w.body,33554432)),w.record);
 const I=JSON.parse(J.author_input.body),R=JSON.parse(J.author_review.body);
 const C=JSON.parse(I.computational_input.body),F=JSON.parse(I.finite_closure.body),Y=JSON.parse(I.cycle_data.body);
 const E=JSON.parse(I.lean_entry_correction.body),V=JSON.parse(J.creation_inverse.body),O=JSON.parse(J.first_outcome.body),FC=JSON.parse(J.first_complete.body);
 const M=JSON.parse(I.result_manifest.body),S=I.certificate_source.body,A=I.certificate_audit.body,PC=J.prefix_certificate.body;
 const AP=Function(J.audit_parser.body+";return parseZeroSixteenAudits437;")(),P=Function(J.parser.body+";return parseDH16Declaration;")();
 const names=["checked_rows","checked_widths","root_ranks","checked_local_cycle_edges","local_cycle_closed"];
 // Bound each theorem before invoking the unchanged parser: its generic proof
 // terminator does not include a following public def.
 function decl(name){
  const m=new RegExp("^theorem "+name+"\\b","m").exec(S);if(!m)throw Error("Missing theorem "+name);
  const rest=S.slice(m.index+m[0].length),n=/^(?:theorem|def|#print|end)\b/m.exec(rest);
  const end=n?m.index+m[0].length+n.index:S.length;
  return P(S.slice(m.index,end),name);
 }
 const ds=names.map(decl),ads=AP(A);
 const rootsMatch=/^def finiteRoots : List Word := (\[.*\])$/m.exec(S);
 const roots=rootsMatch?JSON.parse(rootsMatch[1]):null;
 const nodes=[...S.matchAll(/RankTree\.node\s+(\d+)\s+(\[[^\]]*\])\s+(\d+)/g)].map(m=>({pivot:m[1],word:JSON.parse(m[2]),rank:Number(m[3])}));
 const cycleMatch=/def localCycle : List Word :=([\s\S]*?)\ndef localCycleEdges/m.exec(S);
 const cycle=cycleMatch?JSON.parse(cycleMatch[1].trim()):null;
 const edgeMatch=/def localCycleEdges : List \(Word × Word\) :=([\s\S]*?)\ntheorem checked_local_cycle_edges/m.exec(S);
 const edges=edgeMatch?[...edgeMatch[1].matchAll(/\(\s*(\[[^\]]*\])\s*,\s*(\[[^\]]*\])\s*\)/g)].map(m=>({from:JSON.parse(m[1]),to:JSON.parse(m[2])})):null;
 const actual=JSON.parse(J.actual_supplier_peer_review.body),manual=JSON.parse(J.manual.body);
 const direct=["computational_input","driver","lean_executable","certificate_source","certificate_audit","actual_five_source","intent","dispatch","result_manifest","result_loader","finite_closure","cycle_data","lean_entry_correction"];
 const dependencyWrappers=[C.port,C.lean_provider,C.saved_row_source,...Object.values(C.anchor_sources)];
 add("01","All frozen independent wrappers authenticate",()=>[J.author_input,J.author_index,J.author_review,J.prefix_certificate,J.first_complete,J.first_outcome,J.creation_inverse,J.actual_supplier_peer_index,J.actual_supplier_peer_review,J.parser,J.audit_parser,J.manual].every(auth));
 add("02","All direct computation/projection/dependency bodies authenticate",()=>direct.every(k=>auth(I[k]))&&dependencyWrappers.every(auth));
 add("03","Exact selected certificate source/audit pins",()=>I.certificate_source.record.computed_git_blob==="8f9b0d8a6a69ab274e27580cd71e63da7df2a97b"&&I.certificate_audit.record.computed_git_blob==="cf7b56fc8d2d72c82fcd0b8fc80214560bd67461");
 add("04","FirstComplete preserves complete selected source/audit",()=>auth(FC.source)&&auth(FC.audit)&&FC.source.body===S&&FC.audit.body===A);
 add("05","Actual five-word source joins closed32 without replay",()=>same(actual.selected.source,I.actual_five_source.record)&&actual.comparison.observations===32&&eq(C.roots,actual.interface.words.map(w=>w.coefficients)));
 add("06","Unchanged single-run port and bounded input pins",()=>C.port.record.computed_git_blob==="2ce48c85ac154d8747a85c5ff3e8d5bdecae70c3"&&C.max_new_expansions===4096&&R.execution_history.driver_entries===1&&R.execution_history.old_rows_recomputed===0);
 add("07","Whole result identity shared by both projections and receipts",()=>same(F.result,I.result_whole)&&same(Y.result,I.result_whole)&&same(O.result_record,I.result_whole)&&same(M.whole,I.result_whole)&&I.result_assembly_only===true);
 add("08","Root-held17-part recovery retained without reassembly",()=>M.parts.length===17&&J.result_custody.independent_reassembly_calls===0&&J.result_custody.reused_Root_whole_assembly===true&&I.result_whole.bytes===12438979);
 add("09","Exactly18 literal tree word/rank labels match saved rows",()=>nodes.length===18&&F.rows.length===18&&nodes.every(n=>F.rows.some(r=>eq(r.word,n.word)&&r.rank===n.rank))&&F.rows.every(r=>nodes.some(n=>eq(n.word,r.word)&&n.rank===r.rank)));
 add("10","Distinct width5 literal row labels",()=>new Set(nodes.map(n=>n.word.join(","))).size===18&&nodes.every(n=>n.word.length===5));
 add("11","Finite roots are exactly the first three actual words",()=>eq(roots,C.roots.slice(0,3))&&eq(F.root_ranks.map(r=>r.word),roots)&&eq(F.root_ranks.map(r=>r.rank),[2,2,4]));
 add("12","Saved complete row projections retain their target and predecessors",()=>F.rows.every(r=>eq(r.complete_computed_row.target,r.word)&&eq(r.complete_computed_row.predecessors,r.predecessors))&&F.projection_only===true&&F.inverse_reexecutions===0);
 add("13","CheckedRows quantifies over every stored node",()=>norm(PC).includes(norm("def CheckedRows (tree : RankTree) (pred : Word → List Word) : Prop := tree.All (fun p r => checkRow tree pred p r = true)")));
 add("14","checkRow uses complete predecessor enumeration and strict rank",()=>norm(PC).includes(norm("(pred p).all (checkBelow tree r)"))&&norm(PC).includes(norm("| some s => decide (s < r)"))&&PC.includes("theorem checkedRows_closed"));
 add("15","Lookup validates whole word and exposes sound node interface",()=>PC.includes("else if w = p then some r else none")&&PC.includes("theorem lookupKey_all")&&PC.includes("theorem lookup_all"));
 add("16","Structural decidability for tree-wide propositions is present",()=>PC.includes("instance RankTree.decAll")&&PC.includes("inferInstanceAs (Decidable (left.All P ∧ P p r ∧ right.All P))"));
 add("17","checked_rows exact public interface and ordinary proof",()=>ds[0].args.length===0&&norm(ds[0].result)==="CheckedRowsrankTreeprefixPredecessors"&&norm(ds[0].proof)==="byunfoldCheckedRowsdecide");
 add("18","checked_widths exact predicate and existing width definition",()=>norm(ds[1].result)===norm("rankTree.All (fun p _r => p.length=5 ∧ EarlierFiveAncestryCuts.shortWidthConflict p=true)")&&C.anchor_sources.earlier_cuts.body.includes("def shortWidthConflict (w : Word) : Bool := decide"));
 add("19","root_ranks exposes only2/2/4 lookup results",()=>norm(ds[2].result)===norm("finiteRoots.map (lookup rankTree) = [some 2,some 2,some 4]"));
 add("20","All18 cycle vertices match the saved cycle projection",()=>cycle?.length===18&&eq(cycle,Y.cycle)&&eq(Y.root_path,[C.roots[4]]));
 add("21","All17 literal edges are exactly consecutive cycle pairs",()=>edges?.length===17&&eq(edges,Y.edges.map(e=>({from:e.from,to:e.to})))&&edges.every((e,k)=>eq(e.from,cycle[k])&&eq(e.to,cycle[k+1])));
 add("22","Saved edge witness labels retain the same target predecessor",()=>Y.edges.every(e=>[...(e.nonOverflow??[]),...(e.overflow??[])].some(w=>eq(w.word,e.to)))&&Y.inverse_reexecutions===0);
 add("23","Membership declaration uses correct from-to orientation",()=>norm(ds[3].result)===norm("localCycleEdges.all (fun pq => (prefixPredecessors pq.1).contains pq.2)=true"));
 add("24","Cycle closure declaration retains endpoints and17-edge count",()=>norm(ds[4].result)===norm("localCycle.headD []=[5,7,12,9,9] ∧ localCycle.reverse.headD []=[5,7,12,9,9] ∧ localCycleEdges.length=17")&&eq(cycle[0],C.roots[4])&&eq(cycle[17],C.roots[4]));
 add("25","All five proofs use ordinary decide without native escape",()=>ds.slice(1).every(d=>norm(d.proof)==="bydecide")&&!/\b(native_decide|sorry|admit)\b/.test(S)&&!/^\s*axiom\b/m.test(S));
 add("26","All five imported audit propositions and terms match",()=>ads.length===5&&ads.every((a,k)=>a.args.length===0&&norm(a.result.replaceAll("P196.Direct196Nongrowth.EarlierFiveAncestryCuts","EarlierFiveAncestryCuts"))===norm(ds[k].result)&&a.proof.trim()===names[k]));
 add("27","Exact imports and all source/audit axiom query declarations",()=>eq(S.split("\n").filter(l=>l.startsWith("import ")),["import P196.Agent104P620Witness.PrefixInverse","import P196.Agent104P620Witness.PrefixCertificate","import P196.Direct196Nongrowth.EarlierFiveAncestryCuts"])&&names.every(n=>S.includes("#print axioms "+n+"\n")&&A.includes("#print axioms P196.Direct196Nongrowth.FiveEarlierPrefixFreshCertificates."+n)));
 add("28","Complete two-file creation inverse",()=>V.counts.pairs===2&&V.counts.stages===2&&V.counts.positions===2&&V.counts.whole_bodies===3&&V.pairs.length===2&&V.pairs.every(x=>auth(x.before)&&auth(x.after)&&x.before.body==="")&&V.pairs[0].after.body===S&&V.pairs[1].after.body===A);
 add("29","Diagnostic entry correction is only preserved global-main append",()=>auth(E.before)&&auth(E.after)&&E.edit.removed===""&&E.edit.offset===E.before.body.length&&E.after.body===E.before.body+E.edit.inserted&&same(E.after.record,I.lean_executable.record)&&same(E.driver_unchanged,I.driver.record)&&E.source_execution_before===0&&E.source_execution_after===0);
 add("30","Fourth frontier and fifth local-cycle qualifications retained",()=>R.root_results[3].rank===null&&R.root_results[3].status==="UNRESOLVED_AT_FRESH_ROW_CAP"&&R.root_results[4].rank===null&&R.root_results[4].status==="EXPLICIT_REACHABLE_LOCAL_CYCLE_17_EDGES"&&Y.qualification.includes("not actual196 occurrence"));
 add("31","Original first execution history and costs are preserved",()=>O.counts.new_expansions===4096&&O.counts.frontier===1204&&O.counts.port_calls===4096&&R.execution_history.preparation_aborts_before_dispatch===4&&R.execution_history.lean_native_entries===0&&R.execution_history.comparison_replays===0);
 add("32","Complete manual review and zero reviewer computation boundary",()=>manual.topics.length===14&&manual.interfaces.length===5&&J.inverse_calls===0&&J.rank_computation_calls===0&&J.native_calls===0&&J.ancestor_replays===0);
 return{schema:"p196-independent437-five-prefix-certificates-checks-v1",status:out.every(r=>r.status==="PASS")?"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED":"QUALIFIED_SOURCE_DATA_OBSERVATIONS",invocations:1,total:out.length,passed:out.filter(r=>r.status==="PASS").length,failed:out.filter(r=>r.status!=="PASS").length,rows:out,inverse_calls:0,rank_computation_calls:0,native_calls:0,ancestor_replays:0};
}
