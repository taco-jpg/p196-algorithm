function verifyCombined(I,H){
 const rows=[];function check(id,ok,evidence){rows.push({id,pass:!!ok,evidence});if(!ok)throw Error("FAILED "+id);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),M=I.mapping,T=I.type;
 const R=new Function(T.reader+";return makeTypeReader();")(),E=new Function(T.list_adapter+";return expandListLiterals;")();
 const norm=R.normalizer(T.definitions),wrap=d=>d.groups.slice().reverse().reduce((b,g)=>["bind","∀",g.name,g.ast,b],d.resultAst);
 const S=R.strip(I.source),A=R.strip(I.audit);
 check("CURRENT_SOURCE_PIN",same(H.fingerprint(I.source),M.current_source),M.current_source);
 check("CURRENT_AUDIT_PIN",same(H.fingerprint(I.audit),M.current_full_audit),M.current_full_audit);
 check("LITERAL_LF_SEPARATOR",M.join_separator==="\n","one actual LF byte");
 function apply(raw,groups,inverse){let out=raw;for(const g of (inverse?groups.slice().reverse():groups)){const before=inverse?g.after:g.before,after=inverse?g.before:g.after;if(out.slice(g.start_utf16,g.start_utf16+before.length)!==before)throw Error("delta span");out=out.slice(0,g.start_utf16)+after+out.slice(g.start_utf16+before.length);}return out;}
 function normalizeParts(parts,originals,prefix){
  const out=[];
  for(const p of parts){
   const raw=originals[p.id];check(prefix+"_ORIGIN_"+p.id,same(H.fingerprint(raw),p.original),p.original);
   const forward=apply(raw,p.normalization_groups,false);
   check(prefix+"_FORWARD_"+p.id,same(H.fingerprint(forward),p.normalized_slice_computed_pin),"whole normalized constituent");
   check(prefix+"_INVERSE_"+p.id,apply(forward,p.normalization_groups,true)===raw,"whole predecessor bytes");
   const allowed=p.normalization_groups.every(g=>{
    if(/^import [A-Za-z0-9_.]+\n$/.test(g.before))return g.after==="";
    const q=/^#(check|print axioms) ([A-Za-z0-9_]+)\n$/.exec(g.before);
    return q&&g.after==="#"+q[1]+" "+p.namespace+"."+q[2]+"\n";
   });
   check(prefix+"_ONLY_IMPORT_QUERY_"+p.id,allowed,"all theorem headers/proof bodies/options unchanged");
   out.push(forward);
  }
  return out.join(M.join_separator);
 }
 check("SOURCE_COMPLETE_CONCAT",normalizeParts(M.source_constituents,I.source_originals,"SOURCE")===I.source,"three exact mathematical constituents");
 check("AUDIT_COMPLETE_CONCAT",normalizeParts(M.audit_constituents,I.audit_originals,"AUDIT")===I.audit,"old three/a1/corrected a0 literals");
 check("SINGLE_ACCEPTED_IMPORT",same(S.match(/^import .*$/gm),["import Actual196FiveNineEightTwoStepPredecessorCore"]),"no self import or unadmitted parent object");
 check("AUDIT_SAME_MODULE",same(A.match(/^import .*$/gm),["import Actual196FiveNineEightEarlierHeadRefinementCore"]),"same original module filename");
 check("NO_UNCHECKED_TERM",!/^axiom\s|\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b/m.test(S+"\n"+A),"ordinary Lean sources");
 check("OLD_PARENT_COMPLETE",M.source_constituents[0].original.git_blob_sha1==="2e16089134cac44fca303684c51f9f5f43542d33","all exact old source declarations retained");
 const correction=M.a0_literal_correction;
 check("A0_BAD_AUDIT_ORIGIN",same(H.fingerprint(I.a0_bad),correction.original),"preserved uncompiled literal defect");
 check("A0_CORRECTED_ORIGIN",same(H.fingerprint(I.a0_good),correction.current),"current complete explicit applications");
 check("A0_CORRECTION_FORWARD",apply(I.a0_bad,correction.groups,false)===I.a0_good,"one import and three literal declarations");
 check("A0_CORRECTION_INVERSE",apply(I.a0_good,correction.groups,true)===I.a0_bad,"entire f70 preimage recovered");
 const names=[...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);
 check("SEVEN_PUBLIC_ENDPOINTS",names.length===7&&same(names,T.endpoints.map(r=>r.name)),"old3+a1one+a0three");
 check("SEVEN_FULL_LITERALS",(A.match(/^theorem /gm)||[]).length===7,"one complete literal per endpoint");
 let canonical=0;
 for(const name of names){
  const s=R.declaration(E(S),name),a=R.declaration(E(A),name+"_literal");
  check("FULL_TYPE_"+name,same(norm(wrap(s)),norm(wrap(a))),"all explicit inputs and entire result");
  check("FULL_ARITY_"+name,s.groups.length===a.groups.length,"matching complete telescopes");
  canonical+=(s.header.match(/\bCanonical\b/g)||[]).length;
  check("CANONICAL_EXPANDED_"+name,!a.header.includes("Canonical"),"literal original definition");
 }
 check("EIGHTEEN_CANONICAL_OCCURRENCES",canonical===18,"all original/new actual row predicates expanded");
 check("SOURCE_ORDERED_FOURTEEN",same(S.match(/^#(?:check|print axioms).*$/gm),T.source_ordered_commands)&&T.source_ordered_commands.length===14,"exact fully qualified check/axiom inventory");
 check("AUDIT_ORDERED_FOURTEEN",same(A.match(/^#(?:check|print axioms).*$/gm),T.audit_ordered_commands)&&T.audit_ordered_commands.length===14,"exact full-literal inventory");
 check("ALL_QUERIES_FULLY_QUALIFIED",[...T.source_ordered_commands,...T.audit_ordered_commands].every(q=>/^#(?:check|print axioms) P196\./.test(q)),"multiple namespaces explicitly bound");
 check("CANONICAL_SOURCE_ORIGIN",same(R.defFrom(I.foundation,"Canonical").ast,T.definitions.Canonical.ast),"complete original Foundation definition");
 for(const row of correction.application_arguments){
  const old=R.declaration(E(R.strip(I.a0_bad)),row.theorem+"_literal"),cur=R.declaration(E(R.strip(I.a0_good)),row.theorem+"_literal");
  const fq="P196.Direct196Nongrowth.FiveNineEightHighElevenSixColumnExclusions."+row.theorem;
  check("A0_FORMER_BARE_TERM_"+row.theorem,old.body===fq,"static defect, not a native failure");
  check("A0_EXPLICIT_ARGUMENTS_"+row.theorem,cur.body.replace(/\s+/g," ").trim()==="by exact "+fq+" "+row.args.join(" "),"all explicit parameters now applied");
  check("A0_TYPE_UNCHANGED_"+row.theorem,same(norm(wrap(old)),norm(wrap(cur))),"only definitional Canonical expansion and corrected proof application");
 }
 check("ACTUAL_PARENT_FAILURE",I.parent_failure.status==="FAILED_SELECTED_PROVIDER_TRANSPORT_BEFORE_LEAN_ZERO_ADMISSION"&&I.parent_failure.source.git_blob_sha1===M.source_constituents[0].original.git_blob_sha1,"exact failed 2e160 source origin");
 check("PRIOR_CLAIM_SPENT",I.parent_failure.permanent_source_claim_spent===true&&I.parent_failure.whole_control_seconds===null,"no retry/refund or invented zero cost");
 check("NEW_MATHEMATICS_SOURCE",M.current_source.git_blob_sha1!==I.parent_failure.source.git_blob_sha1&&names.length===7,"genuine additional a1 ancestry and a0 exclusions");
 return {schema:"P196_CONSOLIDATED_EARLIER_PREFIX_CURRENT_AUTHOR_COMPARISONS_V1",comparisons:rows.length,passes:rows.filter(r=>r.pass).length,rows,qualification:"SOURCE/DATA COMPOSITION CHECKS ONLY; constituent proof suites and finite table experiments not replayed; no Lean, native, provider, ref, claim or activation action."};
}
