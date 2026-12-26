function verifyFifteenLintRepair(I,U,G) {
  const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass});
  const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
  const same=(p,q)=>p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===q.git_blob;
  const decls=s=>{const starts=[...s.matchAll(/^(?:(?:private|protected) )?(?:def|theorem|lemma) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(starts.map((m,i)=>{const from=m.index,lim=i+1<starts.length?starts[i+1].index:s.length,rest=s.slice(from,lim),stop=rest.search(/^#print axioms|^end /m),body=(stop<0?rest:rest.slice(0,stop)).trimEnd();return [m[1],body];}));};
  ck("unique exact old line",I.old_source.split(I.before).length===2);
  ck("unique exact new line",I.source.split(I.after).length===2);
  ck("whole-file exact forward",I.old_source.replace(I.before,I.after)===I.source);
  ck("whole-file exact inverse",I.source.replace(I.after,I.before)===I.old_source);
  ck("one UTF8 byte removed",U.utf8encode(I.old_source).length-U.utf8encode(I.source).length===1);
  ck("exact unchanged audit",I.audit===I.old_audit);
  ck("new source pin",same(pin(I.source),I.source_pin));
  ck("audit pin",same(pin(I.audit),I.audit_pin));
  ck("old source pin",same(pin(I.old_source),I.old_source_pin));
  const old=decls(I.old_source),cur=decls(I.source),names=Object.keys(cur);
  ck("all declaration names retained",JSON.stringify(names)===JSON.stringify(Object.keys(old)));
  const changed=names.filter(n=>old[n]!==cur[n]);
  ck("only named private block",JSON.stringify(changed)===JSON.stringify(["fifteen_two_seven_own_cuts"]));
  for(const n of names)ck("unchanged declaration header "+n,old[n].slice(0,old[n].indexOf(":="))===cur[n].slice(0,cur[n].indexOf(":=")));
  for(const n of names.filter(n=>n!=="fifteen_two_seven_own_cuts"))ck("complete unchanged declaration "+n,cur[n]===old[n]);
  ck("private carry goal retained",cur.fifteen_two_seven_own_cuts.includes("have hl1 : carry p 1 = 1 := by\n"+I.after.trimEnd()));
  ck("full2 inventory",I.inventory.endpoints.length===2&&Object.keys(I.inventory.raw_public_types).length===2);
  const callers="k W a c d hk hcanon hW hab hcb h0 h1 h2";
  for(const ep of I.inventory.endpoints) {
    const n=ep.split(".").pop(),raw=I.inventory.raw_public_types[ep],auditRaw=I.inventory.raw_expanded_types[ep];
    ck("public complete raw type "+n,I.source.includes("theorem "+n+raw+":= by"));
    ck("audit complete raw type "+n,I.audit.includes("example"+auditRaw+":=\n  "+ep+" "+callers+"\n"));
    ck("exact13-call application "+n,I.audit.includes(":=\n  "+ep+" "+callers+"\n"));
    ck("source axiom request "+n,I.source.includes("#print axioms "+ep));
    ck("audit axiom request "+n,I.audit.includes("#print axioms "+ep));
  }
  ck("two complete exact source readbacks",I.readbacks.length===2&&I.readbacks.every(r=>r.exact));
  ck("original failure preserved",I.original.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT"&&I.original.checks_failed===0&&I.original.partition.failed.length===1&&I.original.partition.failed[0]===I.inventory.module&&I.original.partition.accepted.length===2);
  ck("exact diagnostic",I.diagnostic.includes("FifteenTwoSevenAffineIncomingProfile.lean:471:4: error: try 'simp' instead of 'simpa'"));
  ck("no proof escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(I.source));
  ck("imports unchanged",JSON.stringify(I.source.split("\n").filter(s=>s.startsWith("import ")))===JSON.stringify(I.old_source.split("\n").filter(s=>s.startsWith("import "))));
  return {schema:"p196-fifteen-private-lint-author-checks-v1",status:"AUTHOR_SOURCE_CHECKS_PASS_NATIVE_PENDING",source_pair:I.pair,checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,declaration_count:names.length,changed_declarations:changed,full_endpoints:2,callers_per_endpoint:13,source_byte_delta:-1,accepted_proof_reexecutions:0,new_scalar_census:0,native_executions:0,native_acceptance:false,P196_status:"UNDECIDED"};
}
