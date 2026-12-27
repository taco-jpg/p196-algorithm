((files,H,P) => {
  const checks=[], add=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});};
  const old=files["history/failed24cbd.lean"],cur=files["RootEightPhaseFortyThreeSevenSixZeroLeading.lean"];
  const O=P.sourceFacts(old),N=P.sourceFacts(cur),D=JSON.parse(files["proof_delta.json"]);
  add("failed source exact",H.id(old).sha256==="24cbd2175cc0574176df1ca46bc4884a1356e350e3fee506768682e8bfd98fe6");
  add("repair exact",H.id(cur).sha256==="d0b314d9a6584f583f5561d453d64758cca4cde55f59061dc91ea6370b4769ac");
  let forward=old,inverse=cur;
  for(const e of D.edits){add(e.theorem+" old fragment unique",forward.split(e.old_body).length===2);forward=forward.replace(e.old_body,e.new_body);add(e.theorem+" old fragment pin",H.id(e.old_body).sha256===e.old_identity.sha256);add(e.theorem+" new fragment pin",H.id(e.new_body).sha256===e.new_identity.sha256);}
  for(const e of [...D.edits].reverse()){add(e.theorem+" new fragment unique",inverse.split(e.new_body).length===2);inverse=inverse.replace(e.new_body,e.old_body);}
  add("whole forward exact",forward===cur);add("whole inverse exact",inverse===old);
  add("exactly two body edits",D.edits.length===2 && D.edits.map(e=>e.theorem).join("|")==="leading_zero_scalar|phase46_zero_scalar");
  add("declaration inventory",O.declarations.length===21&&N.declarations.length===21);
  for(let i=0;i<O.declarations.length;i++){
    const a=O.declarations[i],b=N.declarations[i];
    add(a.name+" identity",a.name===b.name&&a.kind===b.kind&&a.private===b.private);
    add(a.name+" header literal",a.header===b.header);
    if(!D.edits.some(e=>e.theorem===a.name))add(a.name+" complete unchanged body",a.complete===b.complete);
  }
  add("15 bodies",N.bodies.length===15);add("nine audits",N.audits.length===9);
  add("six definitions",N.declarations.filter(d=>["def","abbrev"].includes(d.kind)).length===6);
  add("imports literal",JSON.stringify(O.imports)===JSON.stringify(N.imports));
  add("audits literal",JSON.stringify(O.audits)===JSON.stringify(N.audits));
  const opts=s=>(s.match(/^set_option .*$/gm)||[]);
  add("all options literal",JSON.stringify(opts(old))===JSON.stringify(opts(cur)));
  add("heartbeats unchanged",cur.includes("set_option maxHeartbeats 4000000"));
  add("no new holes or declarations",!/(^|\s)(sorry|admit|axiom|native_decide)(\s|$)/m.test(P.maskLean(cur)));
  const macros=s=>(s.match(/macro[\s\S]*?\n\n/g)||[]);
  add("pure macros literal",JSON.stringify(macros(old))===JSON.stringify(macros(cur)));
  const expectedContext=[
    ["leading_zero_scalar","clear hd he hr hR hx hv hj hJ hu ht hf hz"],
    ["leading_zero_scalar","clear hk hK hd he hr hR hx hv hj hJ hkset"],
    ["phase46_zero_scalar","clear hq hv ha he hk hset"],
    ["phase46_zero_scalar","clear hP ha he hk hset hpset"]];
  for(const [n,s]of expectedContext)add(n+" isolated context "+s,N.declarations.find(d=>d.name===n).complete.includes(s));
  for(const [n,pred]of [["leading_zero_scalar","SixZeroLeadingRows"],["phase46_zero_scalar","SixZeroPhase46Rows"]]){
    const b=N.declarations.find(d=>d.name===n).complete;
    add(n+" explicit predicate unfold",b.includes("all_goals unfold "+pred));
    add(n+" closed decide",b.endsWith("all_goals decide"));
    add(n+" no final broad omega",!b.slice(b.indexOf("rcases")).includes("omega"));
  }
  const am=JSON.parse(files["history/full_original_author_map.json"]);
  add("old author map exact",H.id(files["history/full_original_author_map.json"]).sha256==="865986e2ed3959dc168e2c122cea64b32adcd3a6929e39b623ecf8db9dbe6fd5");
  add("old author same failed source",am.files["RootEightPhaseFortyThreeSevenSixZeroLeading.lean"]===old);
  for(const r of JSON.parse(am.files["CONTENT_BINDING.json"]).files){const t=am.files[r.path];add("old author member "+r.path,typeof t==="string"&&H.id(t).bytes===r.bytes&&H.id(t).sha256===r.sha256&&H.id(t).git_blob===r.computed_git);}
  const pr=JSON.parse(files["adopted_peers/tail468_full_review.json"]);
  add("complete prior peer exact",H.id(files["adopted_peers/tail468_full_review.json"]).sha256==="d12901059efaafd8a1d4c81eb813550417fa7e98daa2ec081b0dd738ce709b57");
  add("prior 468 full source authority",pr.subject.sha256===D.old.sha256&&pr.validation.checks===468&&pr.findings.length===15&&pr.decision==="PASS_NO_LEAN_SOURCE_CORRECTION");
  for(const c of JSON.parse(files["standard_contracts.json"])){
    const src=files["standard/"+c.path];add("standard "+c.name+" excerpt exact",src.includes(c.text)&&H.id(c.text).sha256===c.sha256);
    add("standard "+c.name+" full defining source",H.id(src).sha256===c.full_source.sha256);
  }
  const log=files["evidence/compile.log"],stamp=files["evidence/timestamped_failure_slice.txt"],consoleText=files["evidence/saved_original_console.txt"];
  add("saved console exact",H.id(consoleText).sha256==="90235ff7a7b74e36a4783b436952c918b71693b6cc4868d52920beac50f43c46");
  add("failure log exact",H.id(log).bytes===6213&&H.id(log).sha256==="aa2fcc237024e456fc935554119919d7d78d41c3de80f5ee9728aa0cea3d6113");
  add("timestamped slice contiguous",consoleText.includes(stamp));
  add("timestamp removal exact",stamp.replace(/^\d{4}-\d\d-\d\dT[\d:.]+Z /gm,"")===log);
  add("two heartbeat diagnostics",(log.match(/timeout at .whnf./g)||[]).length===2);
  add("exact failure sites",log.includes(".lean:76:50: error:")&&log.includes(".lean:117:34: error:"));
  add("two missing helper cascades",log.includes("unknown identifier 'leading_zero_scalar'")&&log.includes("unknown identifier 'phase46_zero_scalar'"));
  add("no OOM or wall diagnostic",!log.includes("out of memory")&&!log.includes("WALL_TIMEOUT"));
  const step=JSON.parse(files["evidence/compile_step.json"]);add("original compile summary exact",step.exit_code===1&&step.seconds===793.355256752&&step.maxrss_kib===6804624&&step.log_sha256===H.id(log).sha256);
  const core=JSON.parse(files["authority/core667.json"]);add("accepted667 exact authority",core.accepted_count===667&&core.pairs.length===667&&H.id(files["authority/core667.json"]).sha256==="9cdf11268859e344fa99f6e7b89cf9012d6b236307306a8f8a74ee5a3f96f4a9");
  const module="P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLeading";
  add("failed source not accepted",!core.pairs.some(p=>p.module===module));
  const parent=core.pairs.find(p=>p.module.endsWith(".RootEightPhaseFortyThreeSevenSixReverseZero"));
  add("complete direct parent matches667",parent.source_sha256===H.id(files["support/RootEightPhaseFortyThreeSevenSixReverseZero.lean"]).sha256);
  const parents=JSON.parse(files["whole_parent_retention.json"]);
  for(const r of parents){
    const child=N.declarations.find(d=>d.name===r.child),parentText=files["support/RootEightPhaseFortyThreeSevenSixReverseZero.lean"];
    add(r.child+" unchanged full parent header",child.header===r.child_header&&parentText.includes(r.parent_header));
    add(r.child+" literal retained parent constructor",child.complete.includes(r.constructor_literal));
  }
  const sanity=JSON.parse(files["validation/scalar_sanity.json"]);
  add("sanity no counterexample",sanity.bad.length===0);
  add("sanity original bounded input counts",sanity.leading_domain===480&&sanity.phase46_domain===40);
  add("sanity all row cases retained",sanity.leading_observed_rows.length===7&&sanity.phase46_observed_rows.length===8);
  add("sanity surviving scalar inputs",sanity.leading_survivors===48&&sanity.phase46_survivors===16);
  return {schema:"p196-leading-zero-repair-static-validation/v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks:checks.length,failed:checks.filter(c=>!c.pass),rows:checks,native_executed:false,scope:"Source/interface/inverse/metadata checks only. The separate finite arithmetic sanity does not check Lean elaboration or runtime performance."};
})
