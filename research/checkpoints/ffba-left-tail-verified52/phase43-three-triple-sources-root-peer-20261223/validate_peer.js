function validateTriplePeer(files,binding,clar,clarBinding,h,D){
 const checks=[],ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);},json=p=>JSON.parse(files[p]);
 const src=files["RootEightPhaseFortyThreeThreeTripleSources.lean"],core=json("accepted607/core607.json"),dep=json("dependency_bindings.json");
 const byCore=new Map(core.pairs.map(r=>[r.module,r])),byDep=new Map(dep.sources.map(r=>[r.module,r]));
 ck("f6f172 source exact",h.sha256(src)==="f6f1720c2b8800458724de6a9851484bff80fba2dcef160e97e81bcb2b2f3a24"&&h.utf8(src).length===15649);
 ck("accepted607 exact",core.accepted_count===607&&core.pairs.length===607&&h.sha256(files["accepted607/core607.json"])==="cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a");
 ck("83 author files",Object.keys(files).length===83&&binding.files.length===83);
 for(const r of binding.files){ck("file hash "+r.path,h.sha256(files[r.path])===r.sha256);ck("file length "+r.path,h.utf8(files[r.path]).length===r.bytes);}
 ck("30 supplier texts",dep.sources.length===30&&byDep.size===30);
 ck("23 accepted suppliers",dep.sources.filter(r=>r.accepted_tuple).length===23);
 for(const r of dep.sources){const t=files[r.path];ck("supplier full hash "+r.module,h.sha256(t)===r.sha256&&h.utf8(t).length===r.utf8_bytes);
 ck("supplier exact imports "+r.module,JSON.stringify([...t.matchAll(/^import (\S+)/gm)].map(m=>m[1]))===JSON.stringify(r.imports));
 if(r.accepted_tuple)ck("accepted source/object tuple "+r.module,JSON.stringify(byCore.get(r.module))===JSON.stringify(r.accepted_tuple));
 else ck("pending source not accepted "+r.module,!byCore.has(r.module));}
 const macro=(t,n)=>{const at=t.indexOf('macro "'+n+'"');if(at<0)throw Error("missing macro "+n);const q=t.slice(at),m=/\n(?=(?:\/--|\/-!|(?:private )?(?:theorem|def|abbrev)\s|macro\s|namespace\s|end\s|#print\s))/.exec(q);return(m?q.slice(0,m.index):q).trimEnd();};
 const apis=json("api_contracts.json");ck("68 author complete APIs",apis.length===68);
 for(const a of apis){const r=byDep.get(a.module),t=files[r.path];ck("API source identity "+a.name+" "+a.kind,r.sha256===a.source_sha256&&r.git_blob===a.source_git_blob);
 const actual=a.kind==="macro"?macro(t,a.name):D(t,a.name,a.kind==="header"?"header":"body");ck("complete extracted API "+a.name+" "+a.kind,actual===a.full_text);}
 const ps=files["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeTrailingPairs.lean"];
 const extraMacros=[["ffba_three_trailing_pairs_snoc","PhaseFortyThreeThreeTrailingSources.nonempty_snoc"],["ffba_three_trailing_pairs_aligned_snoc","PhaseFortyThreeThreeTrailingSources.aligned_snoc"]];
 for(const[n,target]of extraMacros){const m=macro(ps,n);ck("additional full alias "+n,m.includes("Lean.mkPrivateNameCore")&&m.includes("RootEightPhaseFortyThreeThreeTrailingSources")&&m.includes(target));}
 ck("seven full body entries",Object.keys(json("complete_headers.json")).length===7);
 for(const [n,r]of Object.entries(json("complete_headers.json")))ck("full new header "+n,D(src,n.split(".").pop())===r.header);
 for(const r of json("complete_definitions.json"))ck("full new definition "+r.name,D(src,r.name,"body")===r.full_text);
 ck("three exact new definitions",json("complete_definitions.json").length===3);
 ck("no placeholder or escape",!/\b(sorry|admit|axiom|native_decide)\b/.test(src));
 ck("two audit requests",(src.match(/^#print axioms /gm)||[]).length===2);
 for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])ck(option,src.includes(option));
 const parent=files["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeThreeTargetPairs.lean"],old=D(parent,"returning_phase43_three_target_pairs"),now=D(src,"returning_phase43_three_triple_sources");
 ck("actual full old header inverse",now.replace("returning_phase43_three_triple_sources","returning_phase43_three_target_pairs").replace(" ∧ ThreeTripleSourcesTrace Q","")===old);
 const pres=json("prior_result_preservation.json"),flat=src.replace(/\s/g,"");
 ck("fifteen constructor entries retained",flat.includes("exact⟨"+pres.constructor_prefix.join(",")+",hnew⟩"));
 ck("raw original four full predicates retained",D(src,"Phase50TripleSources","body").includes("Phase50TrailingPairs D X J ∧ Phase52TargetPairs J Y S ∧\n    phase50SevenResidual X 15=J++[16] ∧\n    phase52FifteenResidual Y=S++[10]"));
 ck("actual same J final-cell transport",src.includes("(hJtwo.symm.trans hJshape)")&&src.includes("rw [hj2] at hJtwo hfamily"));
 ck("true earlier aligned prefix inlet",src.includes("aligned E 0 ((q+p/10)/10)"));
 ck("true residual high inlet",src.includes("(digits (C++[b,a]).reverse (x/10)).reverse)=J"));
 ck("actual source quotient",src.includes("TrailingPairRows d p ((q+exitCarry E 0)/10) a x j"));
 ck("full existing target carry",src.includes("TargetPrecedingRows j g (exitCarry H 0)"));
 ck("nonempty old prefix derived from full map",src.includes("have hPne : P≠[] := preceding_prefix_nonempty")&&src.includes("have hgbad : g=10 ∨ g=14"));
 ck("no extra E/C/H nonempty premise",!/\(h(?:E|C|H)ne\s*:/.test(src));
 ck("ordinary full last-cell cancellation",src.includes("A.reverse.tail.reverse")&&src.includes("(hfactor.symm.trans hmap)"));
 ck("explicit equal zip-prefix lengths",src.includes("have hlen : (digits P low++[d]).length=")&&src.includes("List.zipWith_append"));
 for(const r of dep.pending_parent_reviews){ck("full pending peer hash "+r.source,h.sha256(files[r.path])===r.review_sha256);ck("pending peer subject "+r.source,files[r.path].includes(r.source));}
 for(const r of json("standard_contracts.json")){ck("full official standard source "+r.module,h.sha256(files[r.path])===r.sha256);if(r.full_header)ck("exact standard signature "+r.name,files[r.path].includes(r.full_header));}
 ck("four documentary clarification files",Object.keys(clar).length===4);
 for(const r of clarBinding.files){ck("clarification full hash "+r.path,h.sha256(clar[r.path])===r.sha256);ck("clarification bytes "+r.path,h.utf8(clar[r.path]).length===r.bytes);}
 const cc=JSON.parse(clar["clarification.json"]);ck("H nonempty clarification retained",cc.corrected_statement.includes("H.length=E.length+1")&&cc.lean_edits===0);
 ck("author source remains unchanged",clarBinding.source.sha256===h.sha256(src)&&clarBinding.source.changed===false);
 const acc=new Set(),pen=new Set(),external=new Set();function visit(n){if(!n.startsWith("P196.")){external.add(n);return;}if(acc.has(n)||pen.has(n))return;const a=byCore.get(n),p=byDep.get(n);if(a){acc.add(n);a.imports.forEach(visit);}else{ck("full pending closure source "+n,!!p);pen.add(n);p.imports.forEach(visit);}}
 [...src.matchAll(/^import (\S+)/gm)].map(m=>m[1]).forEach(visit);
 ck("254 accepted reachable",acc.size===254);ck("seven pending reachable",pen.size===7);
 return{schema:"p196-independent-full-source-text-api-validation/v1",status:"PASS",checks:checks.length,results:checks,accepted_reachable:[...acc].sort(),pending_reachable:[...pen].sort(),external_imports:[...external].sort(),extra_complete_macro_contracts:extraMacros.map(([n])=>({name:n,text:macro(ps,n)})),execution:{compiler:0,checker:0,source:0,scalar_enumeration:0,object:0,archive:0,accepted_replay:0,ref:0}};
}
