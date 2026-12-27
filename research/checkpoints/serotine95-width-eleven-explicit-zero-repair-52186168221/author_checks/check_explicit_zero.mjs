export function checkExplicitZero(T,I,H) {
  const C=[]; const c=(name,ok)=>C.push({name,ok:Boolean(ok)});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  c("one unique measured old frame",T.before.split(I.frame.before).length===2);
  c("one unique repaired frame",T.after.split(I.frame.after).length===2);
  c("exact one-frame forward edit",T.before.replace(I.frame.before,I.frame.after)===T.after);
  c("exact one-frame inverse edit",T.after.replace(I.frame.after,I.frame.before)===T.before);
  c("source pin",eq(H(T.after),I.api.source_pin));
  c("baseline source pin",eq(H(T.before),I.previous.source_pin));
  c("exact insertion is closed zero proposition",I.frame.after===I.frame.before.replace("      decide\n","      change (0 : Nat) < 1\n      decide\n"));
  c("27-byte insertion",H(T.after).bytes===H(T.before).bytes+27);
  c("original audit retained",eq(H(T.audit),I.api.audit_pin)&&eq(I.api.audit_pin,I.previous.audit_pin));
  c("original audit origin retained",I.api.audit_origin_commit===I.previous.audit_origin_commit&&I.api.audit_origin_path===I.previous.audit_origin_path);
  for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])c(key+" literal",eq(I.api[key],I.previous[key]));
  c("two full endpoint maps",Object.keys(I.api.full_public_types).length===2&&I.api.full_type_count===2);
  c("endpoint metadata literal",eq(I.api.endpoints,I.previous.endpoints));
  for(const e of I.api.endpoints){
    const short=e.name.split(".").at(-1);const start=T.after.indexOf("theorem "+short);
    const raw=T.after.slice(start+("theorem "+short).length,T.after.indexOf(":= by",start));
    c(short+" exact raw public type",start>=0&&raw===e.raw_public_type&&eq(H(raw),e.raw_type_pin));
    const ex="example"+e.raw_expanded_type+":= by";
    c(short+" exact full audit type",T.audit.includes(ex));
    c(short+" exact audit caller",T.audit.includes("exact "+e.name+"\n    "+e.callers.join(" ")));
  }
  c("callers3/5",I.api.endpoints[0].callers.length===3&&I.api.endpoints[1].callers.length===5);
  c("no sorry admit or axiom declaration",!(/\b(sorry|admit)\b/.test(T.after))&&!(/^\s*axiom\s/m.test(T.after)));
  c("source-only acceptance",I.api.native_acceptance===false);
  c("source snapshot actual binding",I.api.source_origin_commit===I.source_commit&&I.api.reviewed_snapshot_commit===I.source_commit);
  return {schema:"p196-explicit-zero-author-checks-v1",checks:C,passed:C.filter(x=>x.ok).length,failed:C.filter(x=>!x.ok).length,native_acceptance:false};
}
