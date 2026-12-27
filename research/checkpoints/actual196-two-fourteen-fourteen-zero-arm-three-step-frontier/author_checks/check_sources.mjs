export function checkZeroArmSources(T,I,H) {
 const C=[],c=(name,ok)=>C.push({name,ok:Boolean(ok)}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const key of ["b","z"]){
  const a=I.apis[key],s=T[key+"Source"],u=T[key+"Audit"],name=a.endpoints[0],short=name.split(".").at(-1),raw=a.raw_public_types[name];
  const start=s.indexOf("theorem "+short),end=s.indexOf(":= by",start);
  c(key+" source pin",eq(H(s),a.source_pin));c(key+" audit pin",eq(H(u),a.audit_pin));
  c(key+" full raw public declaration",start>=0&&s.slice(start+("theorem "+short).length,end)===raw);
  c(key+" full raw imported declaration",u.includes("example"+raw+":= by"));
  c(key+" expanded type equal",a.full_expanded_types[name]===raw.trim()&&a.raw_expanded_types[name]===raw);
  c(key+" full public type equal",a.full_public_types[name]===raw.trim());
  c(key+" one complete public endpoint",a.full_type_count===1&&a.explicit_imported_types===1&&[...s.matchAll(/^theorem /gm)].length===1);
  c(key+" caller exactly supplied",u.includes("exact "+name+"\n    "+a.argument_order[name].join(" ")));
  c(key+" no sorry admit or axioms",!(/\b(sorry|admit)\b/.test(s))&&!(/^\s*axiom\s/m.test(s)));
  c(key+" source-only status",a.native_acceptance===false&&a.genuine_independent_review===false);
 }
 const b=I.apis.b.raw_public_types[I.apis.b.endpoints[0]];
 c("one unique parent extension",I.parentRaw.split(I.frame.before).length===2&&b.split(I.frame.after).length===2);
 c("entire9251 parent recovered",b.replace(I.frame.after,I.frame.before)===I.parentRaw&&H(I.parentRaw).bytes===9251);
 c("only2618 new guarded bytes",H(b).bytes-H(I.parentRaw).bytes===2618&&I.parentRaw.replace(I.frame.before,I.frame.after)===b);
 c("same e0 and canonical supplier",T.bSource.includes("(k-7) (W-3) e0 hcanE (by omega)"));
 c("all three strict new clocks",b.includes("(k-10) < (k-9) ∧ (k-9) < (k-8) ∧ (k-8) < (k-7)"));
 c("correlated zero endpoint",b.includes("[1,5,9,5+2*j0]")&&b.includes("[0,0,0,0,1-j0]"));
 c("both exact caller counts",Object.values(I.apis.b.explicit_argument_counts)[0]===9&&Object.values(I.apis.z.explicit_argument_counts)[0]===11);
 for(const [name,body]of Object.entries(I.helpers))c("literal utility "+name,T.zSource.includes(body)&&T.thirdSource.includes(body));
 c("direct scalar lemma trio",["one_five_second_scalar","one_five_third_scalar","one_five_fourth_scalar"].every(n=>T.zSource.includes("private theorem "+n)));
 c("correlation retained in public type",I.apis.z.raw_public_types[I.apis.z.endpoints[0]].includes("(j = 0 → c ≤ b ∧ c ≤ t)"));
 c("same actual growing predecessor",T.zSource.includes("actual_predecessor k W d hkpos hcanon hW")&&T.zSource.includes("have hLW : L = W-1 := by omega"));
 return {schema:"p196-zero-arm-source-author-checks-v1",checks:C,passed:C.filter(x=>x.ok).length,failed:C.filter(x=>!x.ok).length,native_acceptance:false};
}
