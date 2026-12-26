function(d,U){
 const checks=[];const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name)};
 const git=s=>U.rawIdentity(U.utf8Encode(s)).computed_git_blob;
 check("Selected complete source identity",git(d.source)==="bc23388c86253756654f3a700f5020d77d2904ce");
 check("Unchanged complete raw profile",git(d.raw)==="953e2a9c29e662ca596912aa62629669be44cda3");
 check("Accepted complete Foundation",git(d.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
 check("Only raw profile imported",d.source.match(/^import .+$/gm)?.join("\n")==="import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile");
 check("Two ordinary public endpoints",(d.source.match(/^theorem /gm)||[]).length===2);
 check("No admissions or custom axioms",!/\b(?:sorry|admit|axiom|unsafe|opaque)\b/.test(d.source));
 check("Explicit caller hypotheses",d.source.includes("set_option autoImplicit false")&&!/^(?:variable|axiom) /m.test(d.source));
 check("Nine accepted signatures unchanged",Object.values(d.api.accepted_api_signatures).length===9&&Object.values(d.api.accepted_api_signatures).every(s=>d.foundation.includes(s)));
 for(const ep of d.api.endpoints){
  const i=d.source.indexOf("theorem "+ep.short_name),j=d.source.indexOf(" := by",i),h=d.source.slice(i,j);
  check(ep.short_name+": exact full type",h===ep.full_public_type&&d.types.types[ep.name]===h);
  check(ep.short_name+": ten inputs",ep.argument_order.length===10&&ep.explicit_argument_count===10);
  check(ep.short_name+": three witnesses22fields",ep.witnesses.length===3&&ep.output_conjuncts.length===22&&(h.slice(h.indexOf("∃ ")).match(/∧/g)||[]).length===21);
  check(ep.short_name+": full imported statement/application",d.audit.includes(h.replace("theorem "+ep.short_name,"example")+" := by\n  exact "+ep.short_name+" "+ep.argument_order.join(" ")));
  check(ep.short_name+": complete markers",d.source.includes("#print axioms "+ep.short_name)&&d.audit.includes("#check @"+ep.name));
 }
 check("Exact numeric predecessor",d.source.includes("DecimalDigits.canonical_exists n hn")&&d.source.includes("let v : Nat → Nat := columnSum a V")&&d.source.includes("n a v V ha (fun _ _ => rfl)"));
 check("Width from two canonical representations",d.source.includes("(step n) e (nextWidth v V) he).symm.trans")&&d.source.includes("(step n) d L hdStep)"));
 check("Pair columns for same represented number",d.source.includes("(step n) (step n) d e L hdStep he).mp rfl"));
 check("Full supplied target join",d.source.includes("exact (hsame i hi).trans (hrep i hi)")&&d.source.includes("∀ i, i < L → columnSum d L i = nextColumns v V i"));
 check("All four raw coefficient inputs",["h0","h1","h2","h3"].every((h,i)=>d.source.includes("((hjoin "+i+" (by omega)).symm.trans "+h+")")));
 check("Nongrowth derives width equality",d.source.includes("have hVL : V = L := by\n    simpa [nextWidth, hNG] using hW"));
 check("Exact actual age-one arithmetic",d.source.includes("have hage : k - 1 + 1 = k := by omega")&&d.source.includes("(LychrelCertificates.orbit_add 196 (k - 1) 1).symm"));
 check("Actual positivity and unchanged target",d.source.includes("(DecimalDigits.orbit_positive 196 (by decide) (k - 1))")&&d.source.includes("(orbit 196 (k - 1)) d L")&&d.source.includes("hcan hL h0 h1 h2 h3"));
 for(const f of d.inverse.files){
  let s=f.before;
  for(const st of f.stages){if(git(s)!==st.before_git_blob)throw Error("Stage before");for(const sp of [...st.spans].sort((a,b)=>b.offset-a.offset)){if(s.slice(sp.offset,sp.offset+sp.before.length)!==sp.before)throw Error("Forward span");s=s.slice(0,sp.offset)+sp.after+s.slice(sp.offset+sp.before.length);}if(git(s)!==st.after_git_blob)throw Error("Stage after");}
  check(f.filename+": full forward creation",s===f.after&&s===d.bodies[f.filename]&&git(s)===f.selected_git_blob);
  for(const st of [...f.stages].reverse())for(const sp of [...st.spans].sort((a,b)=>b.offset-a.offset)){if(s.slice(sp.offset,sp.offset+sp.after.length)!==sp.after)throw Error("Reverse span");s=s.slice(0,sp.offset)+sp.before+s.slice(sp.offset+sp.after.length);}
  check(f.filename+": full inverse restoration",s===f.before&&s===""&&git(s)===f.baseline_git_blob);
 }
 return {schema:"p196-r179-independent-incoming104189-numeric-review-v1",status:"PASS_SOURCE_REVIEW_NATIVE_PENDING",check_count:checks.length,checks,native_executed:false};
}
