function verifyFourteenThirdSource(input,H,T){
 const {files:f,git:g,coverage,apis,author}=input,checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ck=(id,v)=>checks.push({id,passed:!!v}),J=p=>JSON.parse(f[p]),paths=Object.keys(f).sort();
 const pins=Object.fromEntries(paths.map(p=>[p,H.fingerprint(f[p])]));
 const srcPath="OuterElevenTenEightSeventeenFourteenThirdColumn.lean",audPath="AUDIT_OuterElevenTenEightSeventeenFourteenThirdColumn.lean",s=f[srcPath],a=f[audPath];
 const c=J("CURRENT_ENDPOINT_CONTRACT.json"),old=J("authority/Fourteen_INDEPENDENT_SOURCE_REVIEW.json"),m=J("SOURCE_MANIFEST.json"),cl=J("EXACT_SOURCE_CLOSURE.json");
 ck("raw.candidate",g.raw.sha==="bc3b7b6302a5896fc3f24e619c1d33dc4e1feb1b");
 ck("raw.tree",g.raw.tree.sha==="8ae771026c1b7b93975f24b6c6f46b00fc9d8e65");
 ck("raw.sole_early_parent",g.raw.parents.length===1&&g.raw.parents[0].sha==="f3cf2d5624d99ed6a53afb5460d35a78b85b03d4");
 ck("early.sole_genuine_review_parent",g.early.parents.length===1&&g.early.parents[0].sha==="c840d53f89c33f012649545d4534907fc8390eb2");
 const ar=g.packet.tree.filter(x=>x.type==="blob"),rows=paths.map(path=>({path,...pins[path]}));
 ck("packet.actual_untruncated",g.packet.truncated===false&&g.packet.sha==="aa4995bf4c002f4d1e00eeda744a9f5a32887915");
 ck("packet.88_complete",paths.length===88&&ar.length===88);
 ck("packet.inventory",eq(paths,ar.map(x=>x.path).sort()));
 for(const r of ar){const p=pins[r.path];ck("body.size:"+r.path,p?.bytes===r.size);ck("body.git:"+r.path,p?.git_blob_sha1===r.sha);ck("body.mode:"+r.path,r.mode==="100644"&&p?.mode===r.mode);}
 const rebuilt=T.buildGitTree(rows,H);ck("packet.recomputed",rebuilt.sha===g.packet.sha);
 for(const x of rebuilt.trees.filter(x=>x.path))ck("packet.subtree:"+x.path,g.packet.tree.some(y=>y.path===x.path&&y.type==="tree"&&y.sha===x.sha));
 ck("tree.root",T.hashEntries(g.root.tree,H)===g.raw.tree.sha);
 ck("tree.research",T.hashEntries(g.research.tree,H)===g.root.tree.find(x=>x.path==="research").sha);
 ck("tree.checkpoints",T.hashEntries(g.checkpoints.tree,H)===g.research.tree.find(x=>x.path==="checkpoints").sha);
 const leaf=g.checkpoints.tree.find(x=>x.path==="f86-fourteen-third-column-same-history-source-20261225");
 ck("tree.attachment",leaf?.sha===g.packet.sha);
 const cp=T.hashEntries(g.checkpoints.tree.filter(x=>x.path!==leaf.path),H),rs=T.hashEntries(g.research.tree.map(x=>x.path==="checkpoints"?{...x,sha:cp}:x),H),rt=T.hashEntries(g.root.tree.map(x=>x.path==="research"?{...x,sha:rs}:x),H);
 ck("tree.exact_outside_inverse",rt===g.ancestor.tree.sha&&rt==="43c73b2b79202efa48caee89a2aaaee75e65e3c2");
 ck("delta.83_additions",g.delta.length===83&&g.delta.every(x=>x.status==="added"));
 for(const x of g.delta){const p=x.filename.slice(g.identity.root.length+1);ck("delta:"+p,x.filename.startsWith(g.identity.root+"/")&&pins[p]?.git_blob_sha1===x.sha);}
 const ed=J("EARLY_ACTUAL_DELTA.json").files;ck("early.five",ed.length===5);
 for(const x of ed){const p=x.filename.slice(g.identity.root.length+1);ck("early.unchanged:"+p,x.status==="added"&&pins[p]?.git_blob_sha1===x.sha&&!g.delta.some(y=>y.filename===x.filename));}
 ck("manifest.self_excluding87",m.files.length===87&&m.excluded_self==="SOURCE_MANIFEST.json"&&new Set(m.files.map(x=>x.path)).size===87);
 for(const r of m.files)for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("manifest."+k+":"+r.path,pins[r.path]?.[k]===r[k]);
 ck("readback.88",g.author_readback.body_count===88&&g.author_readback.complete_readbacks.length===88);
 for(const r of g.author_readback.complete_readbacks)ck("readback:"+r.path,r.passed===true&&["bytes","sha256","git_blob_sha1","mode"].every(k=>pins[r.path]?.[k]===r[k]));
 ck("coverage.88_unique_complete_recovery",coverage.length===88&&new Set(coverage.map(x=>x.path)).size===88);
 for(const r of coverage)ck("coverage:"+r.path,["bytes","sha256","git_blob_sha1"].every(k=>pins[r.path]?.[k]===r[k]));
 ck("source.exact",pins[srcPath].bytes===35489&&pins[srcPath].sha256==="3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31");
 ck("audit.exact",pins[audPath].bytes===6460&&pins[audPath].sha256==="a4fd192a6ee4452c2b40b99e619bb849d35d912bbca6b56189b8b7d30e4150bf");
 const n=c.endpoint.split(".").at(-1),start=s.indexOf("theorem "+n),head=s.slice(start,s.indexOf(" := by",start)),st=head.slice(("theorem "+n).length),ai=a.indexOf("example")+7,at=a.slice(ai,a.indexOf(" :=",ai));
 ck("type.exact_declaration",head===c.full_declaration);ck("type.source_exact",st===c.literal_type);ck("type.audit_exact",at===c.audit_literal_type);
 ck("type.leading_newlines",st.startsWith("\n")&&at.startsWith("\n"));ck("type.source_hash",H.fingerprint(st).sha256===c.literal_type_sha256);ck("type.audit_hash",H.fingerprint(at).sha256===c.audit_literal_type_sha256);
 ck("type.original_telescope",c.public_telescope===old.public_telescope&&st.startsWith(old.public_telescope)&&at.startsWith(old.public_telescope));
 const ns=[...c.public_telescope.matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(x=>x[1]);
 ck("type.original17",ns.length===17&&new Set(ns).size===17);ck("type.original14",ns.filter(x=>x.startsWith("h")).length===14);ck("type.no_added_premise",c.additional_public_premises===0);
 function five(t){let p=c.public_telescope.length;for(let i=0;i<5;i++){const q=t.indexOf("→",p);if(q<0)throw Error("missing implication");p=q+1;}return{prefix:t.slice(0,p),goal:t.slice(p).trim()};}
 const x=five(st),y=five(old.complete_source_type),u=five(at),v=five(old.complete_literal_audit_type);
 ck("type.five_antecedents_source",x.prefix===y.prefix);ck("type.five_antecedents_audit",u.prefix===v.prefix);ck("type.entire_old_source",x.goal.includes(y.goal));ck("type.entire_old_audit",u.goal.includes(v.goal));
 ck("type.only_new_source_conjunct",x.goal==="(\n    "+y.goal+"\n    ) ∧\n    (columnSum d L 10 = 14 → FourteenThirdColumn (columnSum d L) L)");
 const def="def FourteenThirdColumn (U : Nat → Nat) (L : Nat) : Prop :=\n  U 13 = 9 ∧ T U L 13 = 9 ∧ R U L 13 = 9 ∧\n  carry U (L - 14) = 0 ∧ carry (T U L) (L - 14) = 0 ∧\n  ((Q U L 9 = 1 ∧ Q U L 13 = 9 ∧ carry (R U L) (L - 14) = 0) ∨\n   (Q U L 9 = 2 ∧ Q U L 13 = 0 ∧ carry (R U L) (L - 14) = 1))";
 ck("type.definition_exact",s.includes(def));
 ck("type.literal_new_audit",at.endsWith("(columnSum d L 10 = 14 →\n      (columnSum d L) 13 = 9 ∧ T (columnSum d L) L 13 = 9 ∧ R (columnSum d L) L 13 = 9 ∧\n      carry (columnSum d L) (L - 14) = 0 ∧ carry (T (columnSum d L) L) (L - 14) = 0 ∧\n      ((Q (columnSum d L) L 9 = 1 ∧ Q (columnSum d L) L 13 = 9 ∧\n          carry (R (columnSum d L) L) (L - 14) = 0) ∨\n       (Q (columnSum d L) L 9 = 2 ∧ Q (columnSum d L) L 13 = 0 ∧\n          carry (R (columnSum d L) L) (L - 14) = 1)))"));
 ck("audit.same_complete_endpoint",a.includes(":=\n  "+c.endpoint+"\n    t ht d L hcan hL hcU hcT hcR hQ hg h0 h1 h2 hpal hQone hUthree"));
 const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"];
 ck("source.options",eq(s.match(/^set_option .+$/gm),opts));ck("audit.options",eq(a.match(/^set_option .+$/gm),opts));
 ck("source.no_trust_bypass",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(s));
 ck("source.declarations",(s.match(/^private theorem /gm)||[]).length===23&&(s.match(/^theorem /gm)||[]).length===1&&(s.match(/^def /gm)||[]).length===1);
 const pending="P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport";
 ck("source.only_import",eq([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[pending]));ck("audit.only_import",eq([...a.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[c.module]));
 const copies=J("COPIED_PRIVATE_SPANS.json");ck("copies.16",Object.keys(copies).length===16);
 for(const[name,body]of Object.entries(copies)){ck("copy.current:"+name,s.includes(body));ck("copy.prior:"+name,f["dependency/FourteenSource.lean.txt"].includes(body));ck("copy.boundary:"+name,body.startsWith("private theorem "+name)&&/\s/.test(body.charAt(("private theorem "+name).length)));}
 ck("prior.current_uncompiled_schema",old.schema===1&&old.status==="PASS_UNCOMPILED"&&old.native_acceptance===null);
 ck("prior.current_candidate",old.candidate.commit==="5a6db092725b1c316a3f1565768217edafe9816e");
 for(const[path,pin]of [["dependency/FourteenSource.lean.txt",old.source],["dependency/FourteenAudit.lean.txt",old.audit]])for(const k of ["bytes","sha256","git_blob_sha1"])ck("prior."+k+":"+path,pins[path][k]===pin[k]);
 const prep=J("authority/Fourteen_NATIVE_PREPARATION.json").authority;
 ck("prior.genuine_review_binding",prep.review_commit==="c840d53f89c33f012649545d4534907fc8390eb2"&&prep.sha256===pins["authority/Fourteen_INDEPENDENT_SOURCE_REVIEW.json"].sha256);
 ck("prior.genuine_companion_binding",prep.bindings_sha256===pins["authority/Fourteen_INDEPENDENT_BINDINGS.json"].sha256);
 const accepted=J("authority/accepted_imports49.json"),old48=J("authority/accepted_imports48_original.json"),tw=accepted.imports[48],ad=J("authority/Twelve_ROOT_NATIVE_ACCEPTANCE.json");
 ck("inputs.exact49",accepted.imports.length===49&&new Set(accepted.imports.map(x=>x.module)).size===49&&old48.imports.length===48);
 for(let i=0;i<48;i++)ck("inputs.old48:"+old48.imports[i].module,eq(accepted.imports[i],old48.imports[i]));
 for(const k of Object.keys(old48).filter(k=>!["purpose","accepted_roots","imports","authority","twelve_extension_authority"].includes(k)))ck("inputs.preserved_field:"+k,eq(accepted[k],old48[k]));
 ck("inputs.genuine_twelve",tw.original_acceptance.commit==="a2c6ef2e9834e1642b38eaff7c35e7c6f25ef772"&&tw.original_acceptance.sha256===pins["authority/Twelve_ROOT_NATIVE_ACCEPTANCE.json"].sha256);
 ck("inputs.prefix_only",ad.status==="ACCEPTED_TWELVE_ORIGINAL_THREE_STAGE_PREFIX_FOURTEEN_FAILED_EXCLUDED");
 ck("inputs.twelve_source",tw.source.sha256===ad.targets[0].source_sha256&&tw.source.sha256===pins["prior_fourteen/pending/Twelve/Source.lean.txt"].sha256);
 ck("inputs.twelve_audit",ad.targets[0].audit_sha256===pins["prior_fourteen/pending/Twelve/FullTypeAudit.lean.txt"].sha256);
 ck("inputs.twelve_object",tw.object.bytes===4250688&&tw.object.sha256===ad.targets[0].object.sha256&&tw.object.git_blob===ad.targets[0].object.git_blob_sha1&&tw.object.original_mode===420);
 ck("inputs.no_pending_promotion",!accepted.imports.some(x=>x.module===pending));
 for(const r of accepted.imports){ck("inputs.source:"+r.module,/^[0-9a-f]{64}$/.test(r.source.sha256)&&r.source.bytes>0);ck("inputs.object:"+r.module,/^[0-9a-f]{64}$/.test(r.object.sha256)&&r.object.bytes>0);ck("inputs.graph:"+r.module,eq(cl.graph[r.module],r.imports)&&eq(cl.accepted_graph[r.module],r.imports));}
 ck("closure.counts",cl.accepted_inputs===49&&cl.pending_inputs===1&&cl.pending_admission_inputs===1&&cl.new_modules===1&&cl.endpoints===1&&cl.total_nodes===51);
 ck("closure.nodes",Object.keys(cl.graph).length===51&&cl.topological_order.length===51&&new Set(cl.topological_order).size===51);
 const edges=Object.entries(cl.graph).flatMap(([from,ds])=>ds.map(to=>({from,to})));
 ck("closure.edge_counts",edges.filter(x=>x.to!=="Std").length===87&&edges.filter(x=>x.to==="Std").length===5&&cl.project_edges===87&&cl.standard_edges===5);
 for(const{from,to}of edges)ck("closure.edge:"+from+"->"+to,to==="Std"||(Object.prototype.hasOwnProperty.call(cl.graph,to)&&cl.topological_order.indexOf(to)<cl.topological_order.indexOf(from)));
 for(const[k,ds]of Object.entries(J("authority/PRIOR_OPERATIVE_CLOSURE50.json").graph))ck("closure.previous50:"+k,eq(cl.graph[k],ds));
 ck("closure.new_edge",eq(cl.target_graph,{[c.module]:[pending]}));
 ck("closure.pending_status",cl.pending_authority.native_acceptance===null&&cl.pending_authority.independent_source_review==="c840d53f89c33f012649545d4534907fc8390eb2"&&cl.native_acceptance===false&&cl.new_object===null);
 const origins=J("INPUT_BINDINGS.json").rows;ck("origins.69",origins.length===69&&new Set(origins.map(x=>x.path)).size===69);
 for(const r of origins){for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("origin."+k+":"+r.path,pins[r.path][k]===r[k]);ck("origin.immutable:"+r.path,/^[0-9a-f]{40}$/.test(r.commit)&&r.repository==="taco-jpg/p196-algorithm");}
 const priorTree=J("ACTUAL_PRIOR_PACKET.json"),pr=priorTree.tree.filter(x=>x.type==="blob");
 ck("prior55.actual",priorTree.sha==="a9c80a301d4b9c91104153310e2f78f60d21d805"&&priorTree.truncated===false&&pr.length===55);
 for(const r of pr)ck("prior55:"+r.path,pins["prior_fourteen/"+r.path].bytes===r.size&&pins["prior_fourteen/"+r.path].git_blob_sha1===r.sha&&r.mode==="100644");
 ck("prior55.subtree",g.packet.tree.find(x=>x.path==="prior_fourteen")?.sha===priorTree.sha);
 ck("api.nine",apis.rows.length===9);
 for(const r of apis.rows){ck("api.source:"+r.name,pins[r.path].sha256===r.source.sha256);ck("api.header:"+r.name,f[r.path].includes(r.header)&&H.fingerprint(r.header).sha256===r.header_binding.sha256);ck("api.declaration:"+r.name,f[r.path].includes(r.declaration)&&H.fingerprint(r.declaration).sha256===r.declaration_binding.sha256);ck("api.accepted:"+r.name,accepted.imports.some(x=>x.source.sha256===r.source.sha256));}
 const markers=["a, p, V, W, ha, hp, hVeight, hWV, hLW, hGrowA, hGrowP,","have hV15 : 15 ≤ V := grand_width_fifteen","have hW14 : 14 ≤ W := by","have hL14 : 14 ≤ L := by","obtain ⟨hP9,hPHigh10⟩ := h17 hUnine","have hP12 : P 12 = 5 :=","have hA12 : A 12 = 3 ∨ A 12 = 12 :=","have hP13Positive : 2 ≤ P 13 :=","exact next_lower_six (P 13) (carry P (W - 14)) (U 13)","have hURec13 : 0 = (U 13 + carry U (L - 14)) / 10 := by","have hTRec13 : 0 = (T U L 13 + carry (T U L) (L - 14)) / 10 := by","hURec13.symm hT13form hTRec13.symm hR13form","carry (R U L) (L - 14) = carry (R U L) (L - 13)","exact ⟨hq9, hq13, hc13.trans hc12⟩","refine ⟨hOld, ?_⟩","hUfour hUfive hUseven hUeight hUnine (hOld.2 hu14) hu14"];
 for(const x of markers)ck("proof_binding:"+x,s.includes(x));
 const cont=apis.rows.find(x=>x.name==="actual196_0001000_ten_ninth_eight_continuation").header;
 for(const x of ["Canonical (orbit 196 (t - 2)) a V","Canonical (orbit 196 (t - 1)) p W","8 ≤ V ∧ W = V + 1 ∧ L = W + 1","∀ i, i < V + 1 → nextColumns (columnSum a V) V i = columnSum p W i","∀ i, i < W + 1 → nextColumns (columnSum p W) W i = columnSum d L i"])ck("same_history.api:"+x,cont.includes(x));
 ck("author.reproduced218",author.checks===218&&author.failed.length===0&&author.whole_report_exact===true);
 ck("author.checker_binding",author.checker.sha256===pins["AUTHOR_DATA_CHECKER.js"].sha256);ck("author.report_binding",author.expected_report.sha256===pins["AUTHOR_DATA_CHECKS.json"].sha256);
 const scope=J("CURRENT_SCOPE.json"),h=J("author_history/PREPARATION_HISTORY.json");
 ck("status.source_only",scope.native_executions===0&&scope.model_executions===0&&scope.old_proof_reruns===0&&scope.original_provider_requests===0&&scope.independent_review_pending===true);
 ck("history.author_selector_only",h.source_changed===false&&h.audit_changed===false&&h.initial.failed.length===1&&h.final.failed.length===0);
 ck("status.no_native_acceptance",m.native_acceptance===false&&scope.P196==="UNDECIDED");
 return{schema:1,status:checks.every(x=>x.passed)?"PASS_INDEPENDENT_SOURCE_DATA":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.passed),checks,qualification:"Immutable DATA/type/API/closure and source-text checks; separate complete mathematical reading is not compilation or kernel verification. No Lean, model, controller, original provider or ref action."};
}
