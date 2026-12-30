function checkFourFourthRepair(A,I,R,E,H,extract,base){
  const out=base(A,H),checks=[...out.checks],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const current=A.whole_sources.find(s=>s.role==="CURRENT_NOT_INVOKED"),old=A.whole_sources.find(s=>s.role==="FAILED_ORIGINAL_463e");
  ck("inverse-old-pin",eq(H.pin(I.old_source),I.before));ck("inverse-new-pin",eq(H.pin(I.new_source),I.after));
  ck("inverse-current-whole",I.new_source===current.source_text);ck("inverse-old-whole",I.old_source===old.source_text);
  let f="",pos=0;
  for(const [j,r] of I.regions.entries()){
    ck("region-before-"+j,I.old_source.slice(r.old_char_start,r.old_char_start+r.before.length)===r.before);
    ck("region-old-byte-"+j,H.utf8(I.old_source.slice(0,r.old_char_start)).length===r.old_byte_start);
    ck("region-after-"+j,I.new_source.slice(r.new_char_start,r.new_char_start+r.after.length)===r.after);
    ck("region-new-byte-"+j,H.utf8(I.new_source.slice(0,r.new_char_start)).length===r.new_byte_start);
    f+=I.old_source.slice(pos,r.old_char_start)+r.after;pos=r.old_char_start+r.before.length;
  }f+=I.old_source.slice(pos);ck("forward-whole",f===I.new_source);
  let rev=I.new_source;for(const r of [...I.regions].reverse())rev=rev.slice(0,r.new_char_start)+r.before+rev.slice(r.new_char_start+r.after.length);
  ck("inverse-whole",rev===I.old_source);
  for(const p of A.prior_public_contracts){
    const n=extract(current,p.name,H);ck("type-exact-"+p.name,p.type===n.type);
    if(p.kind==="def")ck("definition-exact-"+p.name,p.full===n.full);
    ck("prior-contract-span-"+p.name,H.sha256Bytes(H.utf8(old.source_text).slice(p.span.byte_start,p.span.byte_end))===p.full_pin.sha256);
  }
  const prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[0]);
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[0]);
  const opts=s=>[...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[0]);
  ck("four-audits-unchanged",eq(prints(old.source_text),prints(current.source_text))&&prints(current.source_text).length===4);
  ck("Std-only-import-exact",eq(imports(old.source_text),imports(current.source_text))&&eq(imports(current.source_text),["import Std"]));
  ck("all-options-exact",eq(opts(old.source_text),opts(current.source_text)));
  ck("five-private-additions",A.own.filter(x=>x.visibility==="private").length===5);
  ck("six-public-declarations",A.own.filter(x=>x.visibility==="public").length===6);
  ck("no-by-contra-tactic",!current.source_text.includes("by_contra"));
  ck("original-source-exact",R.source.git_blob===I.before.git_blob);
  ck("original-failed",R.status==="FAILURE"&&R.returncode===1);
  ck("original-single-invocation",R.compiler_invocations===1);
  ck("original-empty-audits",R.printed_axioms.length===0);
  ck("original-no-object",R.object===null&&R.adoptable_object===false);
  ck("original-empty-stdout",R.stdout.bytes===0);
  ck("original-OOM-exact",E==="INTERNAL PANIC: out of memory\n");
  ck("original-limits-retained",R.limits.wall_seconds_per_source===1200&&R.limits.address_space_bytes===6442450944&&R.limits.threads===1);
  ck("no-theorem-attribution",I.diagnostic_attribution===null&&A.qualification.cause_attribution===null);
  return {schema:"p196-four-fourth-oom-repair-author-comparison-v1",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,execution:{native:0,physical_predicate:0,query:0,compiler:0}};
}
