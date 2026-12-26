
function bindBaa97ReviewFiles(index, readText) {
 const I={...index,files:{}};
 for(const [name,path]of Object.entries(index.file_map)) I.files[name]=readText(path);
 return I;
}

function validateBaa97(I,H) {
 const checks=[],ck=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const p=I.files,b=I.binding,m=JSON.parse(p["manifest.json"]),d=JSON.parse(p["dependency_bindings.json"]),reg=JSON.parse(p["registry.json"]);
 const s=p["RootEightPhaseTwentyNineTenPreimage.lean"],ins=H.inspectLeanSource(s),core=JSON.parse(p["evidence/accepted537/core537.json"]);
 ck("actual author commit",I.actual_commit.sha===I.expected.commit);
 ck("actual author root",I.actual_commit.tree.sha===I.expected.tree&&I.actual_root.sha===I.expected.tree);
 ck("exact ordered parents",eq(I.actual_commit.parents.map(x=>x.sha),b.parents));
 ck("full binding hash",H.sha256(I.binding_text)===I.expected.binding);
 ck("source hash and UTF8",H.sha256(s)===I.expected.source&&H.utf8(s).length===I.expected.source_bytes);
 ck("146 current files",Object.keys(p).length===146&&b.actual_tree_file_readbacks.length===146&&I.actual_rows.length===146);
 ck("all current bytes",Object.values(p).reduce((n,t)=>n+H.utf8(t).length,0)===I.expected.bytes);
 ck("untruncated actual tree",I.actual_subtree.truncated!==true);
 for(const e of b.actual_tree_file_readbacks){
  const t=p[e.path],a=I.actual_rows.find(x=>x.path===e.path);
  ck("full content "+e.path,typeof t==="string"&&H.sha256(t)===e.sha256&&H.utf8(t).length===e.utf8_bytes);
  ck("actual path/blob/size "+e.path,!!a&&a.sha===e.git_blob&&a.size===e.utf8_bytes&&a.mode==="100644");
 }
 ck("manifest listed count",m.inventory.length===145&&m.file_count===146&&m.inventory_excludes_only==="manifest.json");
 ck("manifest listed bytes",m.inventory.reduce((n,x)=>n+x.utf8_bytes,0)===m.listed_utf8_bytes);
 for(const e of m.inventory){
  const a=I.actual_rows.find(x=>x.path===e.path);
  ck("manifest entry "+e.path,!!a&&a.sha===e.git_blob&&H.sha256(p[e.path])===e.sha256&&H.utf8(p[e.path]).length===e.utf8_bytes);
 }
 ck("registry source identity",reg.sha256===I.expected.source&&reg.utf8_bytes===I.expected.source_bytes&&reg.git_blob===b.source.git_blob&&reg.module===b.source.module);
 ck("exact own full headers",eq(JSON.parse(p["complete_headers.json"]),ins));
 ck("own four headers",Object.keys(ins.declarations).length===4);
 ck("own three audits",ins.audits.length===3&&eq(reg.endpoints,ins.audits));
 ck("direct imports",eq(ins.imports,reg.imports)&&eq(ins.imports,d.direct_imports));
 ck("source not executed by author",d.own_native_status==="PENDING"&&Object.values(d.own_operations).every(x=>x===0));
 ck("historical core537 exact",H.sha256(p["evidence/accepted537/core537.json"])===I.expected.core537&&core.accepted_count===537&&core.pairs.length===537);
 ck("unique base tuples",new Set(core.pairs.map(x=>x.module)).size===537);
 ck("38 exact supplied base tuples",d.accepted_base_support.length===38);
 for(const x of d.accepted_base_support){
  const t=p[x.path],q=core.pairs.find(y=>y.module===x.module);
  ck("support content "+x.module,H.sha256(t)===x.source_sha256&&H.utf8(t).length===x.utf8_bytes);
  ck("base accepted tuple "+x.module,!!q&&eq(q,x.tuple)&&q.source_sha256===x.source_sha256);
  ck("support imports "+x.module,eq(x.imports,[...t.matchAll(/^import\s+([^\s]+)\s*$/gm)].map(a=>a[1]))&&eq(q.imports,x.imports));
 }
 const graph=new Map(core.pairs.map(x=>[x.module,x.imports]));
 for(const x of d.verified_supplier_originals) graph.set(x.module,[...p[x.source_path].matchAll(/^import\s+([^\s]+)\s*$/gm)].map(a=>a[1]));
 const reachable=new Set(),external=new Set(),missing=[],todo=[...d.direct_imports];
 while(todo.length){const n=todo.pop();if(reachable.has(n))continue;if(!n.startsWith("P196.")){external.add(n);continue;}reachable.add(n);const im=graph.get(n);if(!im){missing.push(n);continue;}todo.push(...im);}
 ck("complete project metadata closure",missing.length===0);
 ck("all support reachable",d.accepted_base_support.every(x=>reachable.has(x.module)));
 ck("external imports explicit",eq([...external].sort(),["Init","Lean.PrivateName","Std"]));

 const ap=JSON.parse(p["api_contracts.json"]);
 ck("six exact supplier headers",ap.theorem_headers.length===6);
 for(const a of ap.theorem_headers){const t=p[a.path];ck("supplier header "+a.name,H.sha256(t)===a.source_sha256&&t.includes(a.header)&&H.sha256(a.header)===a.header_sha256);}
 ck("eight full definition contracts",ap.definitions.length===8);
 for(const a of ap.definitions)ck("definition "+a.name,H.sha256(p[a.path])===a.source_sha256&&p[a.path].includes(a.text)&&H.sha256(a.text)===a.sha256);
 const pa=ap.private_api,mt=p[pa.macro_source],tt=p[pa.target_source];
 ck("actual inherited private macro",mt.includes('macro "'+pa.macro+'" : term =>')&&mt.includes(pa.target_module)&&mt.includes(pa.target_name));
 ck("private target full header",tt.includes(pa.complete_header));
 ck("exact actual reverse-digit call",s.includes("ffba_twelve_nine_nine_reverse_digits_cons m L 0"));
 const prefixParent=p["support/RootEightPhaseTwentyThreeSeventeenSuffix.lean"];
 const ph=H.inspectLeanSource(prefixParent).declarations["UniformCapLeftTailDynamics.PhaseTwentyThreeSeventeenSuffix.returning_nine_nine_seventeen_suffix"].header;
 const nh=ins.declarations["UniformCapLeftTailDynamics.PhaseTwentyNineTenPreimage.returning_nine_nine_seventeen_ten_preimage"].header;
 const result=t=>t.slice(t.indexOf(":\n    PhaseFifteenNineteenHeadTrace")+2).replace(/\s*:=\s*$/,"");
 ck("complete physical result literal prefix",result(nh).startsWith(result(ph)+" ∧"));
 const cons=t=>t.slice(t.lastIndexOf("\n  exact ⟨")+1).match(/^  exact ⟨([\s\S]*?)⟩/)[1].split(",").map(x=>x.trim());
 const pc=cons(prefixParent),nc=cons(s),rename={s:"a",hs:"ha",h31:"h31trace"};
 ck("old18/current22 constructor counts",pc.length===18&&nc.length===22);
 ck("all old constructor entries preserved",eq(pc.map(x=>rename[x]||x),nc.slice(0,pc.length)));
 ck("four exact added fields",eq(nc.slice(pc.length),["hpre.1","hpre.2.1","hpre.2.2","hearlier"]));
 ck("same suffix supplier once",s.split("PhaseTwentyThreeSeventeenSuffix.returning_nine_nine_seventeen_suffix").length===2);
 ck("same current preimage supplier once",s.split("phase31_trace_phase33_ten_preimage Q h31trace h10").length===2);
 ck("N identified from actual Q31 tail",s.includes("have hNsame : N=n::T := by\n    simpa only [hAword,List.tail_cons] using htail.symm"));
 ck("actual s retained",s.includes("s=exitCarry (Q 31).tail.reverse 0 ∧ s≤1"));
 ck("full actual aligned suffix",s.includes("L=N152CarrySeparation.NeutralRunInverse.aligned Y 1 1"));
 ck("full phase30 residual",s.includes("T=phase30AfterThird L m"));
 ck("both true quotient ports",s.includes("(m+1)/10=(m+exitCarry L.reverse 0)/10"));
 ck("nil full residual",s.includes("have hNnil : N=[5+4*s]"));
 ck("no Y nonempty premise",!ins.declarations["UniformCapLeftTailDynamics.PhaseTwentyNineTenPreimage.phase30_ten_preimage_words"].header.includes("≠[]"));
 const before=p["history/unexecuted_preflight_e982.lean"],delta=JSON.parse(p["history/empty_alignment_preflight_delta.json"]);
 ck("unexecuted preflight exact inverse",s.split(delta.new_text).length===2&&s.replace(delta.new_text,delta.old_text)===before&&H.sha256(before)===delta.previous_sha256&&H.sha256(s)===delta.current_sha256);
 const bi=H.inspectLeanSource(before),headerOnly=i=>Object.fromEntries(Object.entries(i.declarations).map(([k,v])=>[k,v.header]));
 ck("preflight all headers/imports/audits unchanged",eq(headerOnly(bi),headerOnly(ins))&&eq(bi.imports,ins.imports)&&eq(bi.audits,ins.audits));
 ck("preflight own failure not claimed",delta.native_calls===0&&delta.reason.includes("No compiler attempt or failure"));
 const ep=d.current_preimage;
 ck("current b1d source exact",H.sha256(p[ep.path])===ep.source_sha256&&H.utf8(p[ep.path]).length===ep.source_utf8_bytes&&ep.source_sha256==="b1d679fbd5a55330513fe015f527064e7fb9637c2eb3cbb085079fbaf0aebb62");
 ck("adopt full current repair peer",H.sha256(p["preimage_repair_peer/review.json"])===ep.peer_sha256&&JSON.parse(p["preimage_repair_peer/review.json"]).status==="PASS_INDEPENDENT_NARROW_PROOF_DELTA_AND_API");
 ck("retain full prior Root peer",JSON.parse(p["preimage_prior_root_review/review.json"]).status==="PASS_STATIC_SOURCE_MATHEMATICS_AND_API"&&JSON.parse(p["preimage_prior_root_review/review.json"]).source_sha256==="277ad35ed2068c2cf49e678b2eb112384b6f8e1a926f2b5a27e59230a9720d37");
 ck("failed277 history preserved",H.sha256(p["history/preimage_original_failed/source.lean"])==="277ad35ed2068c2cf49e678b2eb112384b6f8e1a926f2b5a27e59230a9720d37"&&!JSON.parse(p["history/preimage_original_failed/receipt.json"]).passed);
 ck("exact repair source aliases",p["preimage_author_repair/RootEightPhaseThirtyOneTenPreimage.lean"]===p[ep.path]&&p["preimage_original_success/source.lean"]===p[ep.path]&&p["preimage_repair_peer/source.lean"]===p[ep.path]);

 ck("four actual original suppliers",d.verified_supplier_originals.length===4);
 for(const x of d.verified_supplier_originals) {
  const r=JSON.parse(p[x.receipt_path]),o=JSON.parse(p[x.result_path]),si=H.inspectLeanSource(p[x.source_path]);
  ck("original source/receipt/result hashes "+x.module,H.sha256(p[x.source_path])===x.source_sha256&&H.sha256(p[x.receipt_path])===x.receipt_sha256&&H.sha256(p[x.result_path])===x.result_sha256);
  ck("original source/module/object bindings "+x.module,r.module===x.module&&r.source_sha256===x.source_sha256&&r.olean_sha256===x.object_sha256&&o.module===x.module&&o.source_sha256===x.source_sha256&&o.object_sha256===x.object_sha256&&o.receipt_sha256===x.receipt_sha256);
  ck("original compile/replay both pass "+x.module,r.passed===true&&r.source_unchanged===true&&r.steps.length===2&&r.steps[0].name==="compile"&&r.steps[0].exit_code===0&&r.steps[1].name==="official_kernel_replay"&&r.steps[1].exit_code===0);
  const base=x.receipt_path.slice(0,x.receipt_path.lastIndexOf("/")+1);
  ck("original exact logs "+x.module,r.steps.every(step=>H.sha256(p[base+step.log.split("/").at(-1)])===step.log_sha256));
  ck("original exact endpoint audits "+x.module,r.axiom_audit_passed===true&&eq(Object.keys(r.axioms).sort(),si.audits.slice().sort())&&eq(Object.keys(o.axioms).sort(),si.audits.slice().sort())&&Object.entries(r.axioms).every(([name,a])=>Array.isArray(a)&&new Set(a).size===a.length&&a.every(z=>["propext","Classical.choice","Quot.sound"].includes(z))&&eq(a.slice().sort(),o.axioms[name].slice().sort())));
  ck("original tool binaries "+x.module,r.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&r.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
  ck("actual original execution context "+x.module,o.accepted_context.count===x.actual_execution_context&&o.accepted_context.accepted_compilations===0&&o.accepted_context.accepted_replays===0&&o.accepted_context.source_sha256===x.source_sha256&&o.separate_imported_audit_claimed===false);
 }
 ck("same b1d original72542 adoption",JSON.parse(p["preimage_original_success/adoption.json"]).original_session===72542&&JSON.parse(p["preimage_original_success/adoption.json"]).receipt_sha256===ep.original_receipt_sha256);
 ck("no admitted proof or unsupported tactic",!/\b(?:sorry|admit|by_contra|native_decide)\b/.test(s)&&!/\baxiom\s/.test(s)&&!s.includes("Nat.reduceEq"));
 ck("fixed original source options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 10000")&&s.includes("set_option maxHeartbeats 4000000"));
 const rowsText=s.slice(s.indexOf("abbrev EarlierTenRows"),s.indexOf("private theorem actual_earlier_scalar"));
 const rows=[...rowsText.matchAll(/\(s=(\d+) ∧ w=(\d+) ∧ h=(\d+) ∧ m=(\d+) ∧ n=(\d+) ∧ r=(\d+)\)/g)].map(a=>a.slice(1).map(Number));
 ck("four literal necessary rows",eq(rows,[[0,11,1,3,6,0],[0,16,0,12,6,0],[1,12,0,4,11,1],[1,16,1,13,11,1]]));
 ck("symbolic low/high split retained",s.includes("by_cases hsmall : m≤8")&&s.includes("have hm9 : m≠9")&&s.includes("have hw_eq")===false&&s.includes("by_cases hw_eq : w=9"));
 return {schema:"p196-baa97-independent-data-review/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks_passed:checks.filter(x=>x.pass).length,checks,import_closure:{project_count:reachable.size,external:[...external].sort(),missing},actions:{compiler_calls:0,checker_calls:0,proof_replays:0,object_reads:0,archive_reads:0,intake_calls:0,ref_mutations:0,scalar_enumeration_calls:0}};
}
