function compareThreeStdLeastRepairs437(I,U) {
  const checks=[],c=(name,pass)=>checks.push({name,pass:pass===true});
  const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  let error=null;const start=Date.now();
  try {
    c("fixed bounded input",I.schema==="P196_THREE_UNIFORM_STD_LEAST_COMPLETE_INPUT_437_V1");
    for(const role of ["inverse","provider_provenance","manual","first_complete","parser"])
      c("whole "+role,eq(id(I[role].body),I[role].record));
    const V=JSON.parse(I.inverse.body),D=JSON.parse(I.provider_provenance.body),F=JSON.parse(I.first_complete.body);
    const P=Function(I.parser.body+";return parseDH16Declaration;")();
    c("three one-span pairs",V.pairs.length===3&&V.pairs.every(p=>p.spans.length===1)&&V.counts.pairs===3&&V.counts.positions===3);
    c("provider source exact",eq(id(D.provider_source.body),D.provider_source.record)&&D.provider_source.record.computed_git_blob==="7c597397ce047d5cb13d7e40647a070c8220ed9e");
    c("provider author and peer whole",eq(id(D.provider_author.body),D.provider_author.record)&&eq(id(D.provider_independent_peer.body),D.provider_independent_peer.record));
    const author=JSON.parse(D.provider_author.body),peer=JSON.parse(D.provider_independent_peer.body);
    c("provider author source binding",author.source.git_blob===D.provider_source.record.computed_git_blob);
    c("provider independent source binding",peer.status==="PASS_SOURCE_REVIEW_NATIVE_UNCOMPILED"&&peer.selectedSources.some(x=>x.git_blob===D.provider_source.record.computed_git_blob));
    const begin=D.provider_source.body.indexOf("  have hLeast : ∀ b,",D.provider_source.body.indexOf("theorem nine_incoming_uniform_first_exit"));
    const end=D.provider_source.body.indexOf("  have hInlets",begin);
    c("complete provider block exact",begin>=0&&end>begin&&D.exact_provider_block===D.provider_source.body.slice(begin,end));
    const first=D.exact_provider_block.replaceAll("4 ≤","2 ≤");
    const guarded=D.exact_provider_block.replaceAll("4 ≤","1 ≤").replace(/\bu\b/g,"G").replace(/\bN\b/g,"W").replace(/\bj\b/g,"q").replace(/\bhj\b/g,"hq").replace(/\bhkj\b/g,"hkq").replace(/\bhPrefix\b/g,"hBefore");
    const expectedAudits={first_exit:"d7becac440d36e798dc8559763ccde8ee29951ac",four_guarded:"0bedca7ded8b662915469f03c73bbc5bbaa14d9b",seven_guarded:"ac549f56011e0a737aa8f3f864b0758b06b60caf"};
    let publics=0;
    for(const pair of V.pairs){
      const {role,before,after,unchanged_audit:audit}=pair,sp=pair.spans[0];
      c(role+" complete before/after",eq(id(before.body),before.record)&&eq(id(after.body),after.record));
      c(role+" exact unchanged audit",eq(id(audit.body),audit.record)&&audit.record.computed_git_blob===expectedAudits[role]);
      c(role+" exact forward delta",before.body.slice(sp.at,sp.at+sp.before.length)===sp.before&&before.body.slice(0,sp.at)+sp.after+before.body.slice(sp.at+sp.before.length)===after.body);
      c(role+" exact reverse delta",after.body.slice(sp.at,sp.at+sp.after.length)===sp.after&&after.body.slice(0,sp.at)+sp.before+after.body.slice(sp.at+sp.after.length)===before.body);
      c(role+" only declared predicate adaptation",sp.after===(role==="first_exit"?first:guarded));
      c(role+" selected Nat.find uses removed",before.body.includes("Nat.find")&&!after.body.includes("Nat.find"));
      const oldPrivate=P(before.body,pair.private_declaration),newPrivate=P(after.body,pair.private_declaration);
      c(role+" private type unchanged",oldPrivate.header===newPrivate.header&&oldPrivate.result===newPrivate.result);
      c(role+" imports unchanged",eq(before.body.split("\n").filter(x=>x.startsWith("import ")),after.body.split("\n").filter(x=>x.startsWith("import "))));
      const beforeNames=[...before.body.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
      const afterNames=[...after.body.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
      c(role+" public inventory unchanged",eq(beforeNames,afterNames));
      for(const n of beforeNames){publics++;c(role+" whole public "+n,P(before.body,n).declaration===P(after.body,n).declaration);}
      const oldCount=(before.body.match(/Nat\.strongRecOn/g)||[]).length,newCount=(after.body.match(/Nat\.strongRecOn/g)||[]).length;
      c(role+" one reused least-witness induction",newCount===oldCount+1&&sp.after.includes("have hLeast : ∀ b")&&sp.after.includes("exact ih k hkb hk"));
      c(role+" FirstComplete exact joins",F.pairs.some(x=>x.role===role&&x.before.body===before.body&&x.after.body===after.body&&x.unchanged_audit.body===audit.body));
    }
    c("all four whole public declarations retained",publics===4);
    c("no native ancestor or ref operation",I.actions.native===0&&I.actions.finite_search===0&&I.actions.ancestor_replay===0&&I.actions.ref_mutations===0);
  } catch(e) {error=String(e&&e.stack||e);}
  return {schema:"P196_THREE_UNIFORM_STD_LEAST_DELTA_COMPARISON_437_V1",
    status:error?"ERROR":checks.some(x=>!x.pass)?"FAIL_SOURCE_DELTA":"PASS_SOURCE_ONLY_STD_LEAST_REPAIR",
    error,checks,check_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,
    local_clock:{start_ms:start,end_ms:Date.now()},native:0,ancestor_replay:0};
}

