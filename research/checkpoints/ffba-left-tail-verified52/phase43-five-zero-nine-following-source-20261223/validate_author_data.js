function validate(F,H,D) {
 const checks=[];const ok=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const s=F["RootEightPhaseFortyThreeFiveZeroNineFollowing.lean"];
 const core=JSON.parse(F["authority/core605.json"]);
 const deps=JSON.parse(F["dependency_bindings.json"]);
 ok("exact current source SHA",H.sha256(s)==="aa8911c14200183c868d340854e4b9f998f439adb250bd85fea2aad61420b7d9");
 ok("exact current source bytes",H.utf8(s).length===17703);
 ok("exact current Git blob",H.gitBlobOfText(s,H.utf8)==="30d93acc5edc9977cad92bc8d2a66c97015700dd");
 ok("exact full605 core",H.sha256(F["authority/core605.json"])==="f9c771457b7aaf543c5b2cad0375943b38c243889f9934631cfb727b540f9c19"&&core.pairs.length===605);
 ok("seventeen full accepted suppliers",deps.sources.length===17);
 for(const d of deps.sources){
  const t=F[d.path],p=core.pairs.find(x=>x.module===d.module);
  ok(d.module+" exact SHA",H.sha256(t)===d.sha256);
  ok(d.module+" exact bytes",H.utf8(t).length===d.bytes);
  ok(d.module+" exact Git blob",H.gitBlobOfText(t,H.utf8)===d.git_blob);
  ok(d.module+" exact605 tuple",JSON.stringify(p)===JSON.stringify(d.accepted605_tuple)&&p.source_sha256===d.sha256);
 }
 const api=JSON.parse(F["api_contracts.json"]);ok("twenty-seven full contracts",api.length===27);
 for(const a of api){
  const d=deps.sources.find(x=>x.module===a.module);
  ok(a.name+" complete contract",D(F[d.path],a.name,a.kind==="header"?"header":"body")===a.text);
  ok(a.name+" accepted defining source",a.source_sha256===d.sha256);
 }
 const macros=JSON.parse(F["complete_macros.json"]);ok("four inherited macros",macros.length===4);
 for(const a of macros){
  const d=deps.sources.find(x=>x.module===a.module),t=F[d.path],start=t.indexOf('macro "'+a.name+'"'),end=t.indexOf("\n\n",start);
  ok(a.name+" exact macro",start>=0&&t.slice(start,end<0?t.length:end)===a.text);
  ok(a.name+" exact defining SHA",a.source_sha256===d.sha256);
  ok(a.name+" used",s.includes(a.name));
 }
 const hs=JSON.parse(F["complete_headers.json"]),ds=JSON.parse(F["complete_definitions.json"]),reg=JSON.parse(F["registry.json"]);
 ok("seven own theorem bodies",hs.length===7&&[...s.matchAll(/^(?:private )?theorem /gm)].length===7);
 for(const h of hs)ok(h.name+" full header",D(s,h.name)===h.header);
 ok("three own definitions",ds.length===3);
 for(const d of ds)ok(d.name+" full definition",D(s,d.name,"body")===d.text);
 ok("five public audits",reg.endpoints.length===5&&[...s.matchAll(/^#print axioms /gm)].length===5);
 for(const e of reg.endpoints){const n=e.name.split(".").at(-1);ok(n+" registry",D(s,n)===e.header&&!e.private&&s.includes("#print axioms "+n));}
 ok("registry pins match exact source",reg.source.sha256===H.sha256(s)&&reg.source.bytes===H.utf8(s).length&&reg.source.git_blob===H.gitBlobOfText(s,H.utf8));
 const imports=[...s.matchAll(/^import (\S+)/gm)].map(x=>x[1]);
 ok("accepted605 direct import only",JSON.stringify(imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFour","Lean.PrivateName"]));
 ok("no pending headfive assumption",!s.includes("import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroHeadFive"));
 ok("no placeholder/new axiom/eval/induction",!/\b(?:sorry|admit|induction)\b|^axiom |^#eval /m.test(s));
 for(const row of JSON.parse(F["source_control_checks.json"]))ok(row.name,s.includes(row.exact_text));
 const parent=F["support/P196/UniformCapLeftTailDynamics/RootEightPhaseFortyThreeFiveZeroHeadFour.lean"];
 const extraction="obtain ⟨B,C,N,U,W,hCeq,hNword,hB,hC,hN,hCr,h40,h41,h42,h43,\n    hm40,hm42,hrows,hL3,hL8,h45,hFive,hUword,hW,hWne,hWf,hWr,\n    h44,h46,h47,h48,hmap48,hA15,hZrows,h49port⟩ := hwords";
 ok("complete old producer extraction literal",s.includes(extraction)&&parent.includes(extraction));
 const sc=D(s,"nine_source_scalar","body");
 ok("scalar context contains no physical/list predicate",!sc.includes("List")&&!sc.includes("ReturningLeftCap"));
 const raw=D(s,"phase47_nine_head_five_words","body");
 ok("remaining tails have no invented nonempty premise",!raw.includes("T≠[]")&&!raw.includes("Y≠[]")&&!raw.includes("R≠[]"));
 const hist=JSON.parse(F["history/author_transport_correction.json"]),old=F["history/first_unexecuted_source.lean.txt"];
 ok("first draft hash preserved",H.sha256(old)===hist.original_sha256&&H.sha256(s)===hist.current_sha256);
 ok("two narrow preventive changes",hist.changes.length===2);
 ok("whole-source inverse exact",hist.changes.reduceRight((t,x)=>t.replace(x.new_text,x.old_text),s)===old);
 ok("all seven headers unchanged",hs.every(h=>D(old,h.name)===h.header));
 const cor=JSON.parse(F["constructor_correspondence.json"]);
 ok("exact parent in correspondence",cor.accepted605_source_sha256===H.sha256(parent));
 ok("no pending dependency in correspondence",cor.pending_dcbde_used===false);
 ok("original605 report exact",H.sha256(F["authority/review605.json"])==="239de177881d6321abd171b24b4108387eb934b974ab617b09ff1752bb4b0092");
 ok("original605 receipt exact",H.sha256(F["authority/original605_receipt.json"])==="8c0bc526a5cbf25059d245db123968e684b6bf7b638d936d4efd74d8fb7f3a5f");
 ok("full parent peer exact",H.sha256(F["adopted_reviews/head_four_root_peer.json"])==="288074c1ff2c69ca098cf5e01062182f7e51d8cc98696788cb895cb1c3199ba6");
 return {schema:"p196-author-source-data-validation/v1",status:"PASS_STATIC_DATA_ONLY",check_count:checks.length,checks,source_sha256:H.sha256(s),compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,acceptance_assessments:0,scalar_enumeration:0};
}
