function checkComposition(I,H,parse,U){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=U.same,norm=s=>s.replace(/\s+/g,"");
 function pinned(name,r){
  const p=H(r.content);
  check(name+": complete returned UTF-8 record",r.complete===true);
  check(name+": byte count",p.bytes===r.bytes);
  check(name+": Git blob",p.git_blob===r.git_blob);
  check(name+": SHA256",p.sha256===r.sha256);
 }
 pinned("current source",I.source);pinned("standalone audit",I.audit);pinned("retained Foundation",I.foundation);
 const source=I.source.content,audit=I.audit.content,decls=parse(source),pub=decls.filter(d=>!d.private);
 check("one public theorem and no private donor copies",pub.length===1&&decls.length===1&&decls[0].kind==="theorem");
 check("actual combined source origin",I.source.commit==="1c025ff01f7734ff7ea5130867304be8f4d13e36"&&I.identity.source_origin===I.source.commit);
 check("actual combined audit origin",I.audit.commit===I.source.commit&&I.identity.audit_origin===I.source.commit);
 check("no invented standalone source pair",I.identity.source_pair===null&&I.identity.publication_kind.includes("no separate pair"));
 check("whole source unchanged from immutable checkpoint",source===I.initial_checkpoint.files["sources/ThirteenSixteenNineThreePredecessorProfile.lean.txt"]);
 check("whole audit unchanged from immutable checkpoint",audit===I.initial_checkpoint.files["sources/ImportedAudit.lean.txt"]);
 const module=I.identity.module,endpoint=module+"."+I.identity.endpoint;
 const apis=U.fullAudit(source,audit,module,parse),api=apis[0];
 check("one literal standalone example",apis.length===1&&[...audit.matchAll(/^example\b/gm)].length===1);
 check("literal complete public/audit type equality",api.raw_public_type===api.raw_audit_type);
 check("raw type2121 bytes",H(api.raw_public_type).bytes===2121);
 check("trimmed type2115 bytes",H(api.raw_public_type.trim()).bytes===2115);
 check("exact nine public callers",same(api.arguments,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
 check("exact full-name direct audit application",norm(api.application)===norm(endpoint+" k W d hk hcanon hW h0 h1 h2"));
 check("source axiom print in its declared namespace",source.includes("namespace "+module)&&source.includes("#print axioms "+I.identity.endpoint)&&source.includes("end "+module));
 check("audit full-name axiom print",audit.includes("#print axioms "+endpoint));
 const expectedImports=["P196.Foundations.LychrelDigitSums",...I.providers.map(p=>p.module)];
 const imports=[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),auditImports=[...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 check("exact Foundation plus four public-provider imports",same(imports,expectedImports));
 check("standalone audit imports exactly the new module",same(auditImports,[module]));
 for(const [name,text] of [["source",source],["audit",audit]]){
  check(name+": explicit namespace opens",/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(text));
  check(name+": autoImplicit false",/^set_option autoImplicit false$/m.test(text)&&!/^set_option autoImplicit true$/m.test(text));
  check(name+": asynchronous elaboration disabled",/^set_option Elab.async false$/m.test(text));
  check(name+": no sorry/admit/axiom/unsafe replacement",!/(?:\bsorry\b|\badmit\b|^\s*(?:axiom|opaque|constant|unsafe)\b)/m.test(text));
  check(name+": no native_decide or admitted axiom claim",!/(?:native_decide|sorryAx)/.test(text));
 }
 const raw=api.raw_public_type;
 check("positive current clock retained",raw.includes("(hk : 0 < k)"));
 check("actual canonical current row retained",raw.includes("(hcanon : Canonical (orbit 196 k) d W)"));
 check("width-at-least-four premise retained",raw.includes("(hW : 4 ≤ W)"));
 check("current prefix exactly13,16,9",["(h0 : columnSum d W 0 = 13)","(h1 : columnSum d W 1 = 16)","(h2 : columnSum d W 2 = 9)"].every(s=>raw.includes(s)));
 check("unconditional final width-at-least-seven",raw.includes("7 ≤ W ∧ 0 < k-1 ∧ 0 < k-2 ∧ 0 < k-3"));
 check("one shared bit and three correlated rows",raw.includes("∃ z : Nat, ∃ r s t : Nat → Nat, z ≤ 1"));
 check("redundant width-six first-edge field retained",raw.includes("(W = 6 → z = 0)"));
 check("exactly three canonical earlier rows",[...raw.matchAll(/Canonical \(orbit 196 \(k-[123]\)\)/g)].length===3);
 check("exactly three full all-column joins",[...raw.matchAll(/∀ i : Nat, i < W →/g)].length===3);
 check("all24 returned row fields checked",I.returned_rows.length===3&&I.returned_rows.every(r=>r.fields.length===8));
 for(const row of I.returned_rows)for(const f of row.fields)check("returned "+row.row+" "+f.field,norm(raw).includes(norm(f.literal)));
 const providerInterfaces=[];
 for(const p of I.providers){
  pinned(p.id+" provider source",p.source);pinned(p.id+" provider audit",p.audit);pinned(p.id+" genuine report",p.review);pinned(p.id+" final receipt",p.final_receipt);
  const pd=parse(p.source.content).find(d=>d.name===p.name),pa=U.fullAudit(p.source.content,p.audit.content,p.module,parse).find(x=>x.endpoint===p.endpoint),review=JSON.parse(p.review.content);
  check(p.id+": selected complete provider declaration exists",!!pd&&!pd.private);
  check(p.id+": provider type agrees with literal standalone audit",pd.raw_type===pa.raw_audit_type);
  check(p.id+": complete supplied type is actual source type",pd.raw_type===p.raw_public_type);
  check(p.id+": selected provider has the same nine actual-row callers",same(pa.arguments,["k","W","d","hk","hcanon","hW","h0","h1","h2"]));
  check(p.id+": exact public application in new proof",source.includes(p.call));
  check(p.id+": genuine schema and pending-native status",review.schema==="p196-independent-source-api-review-v1"&&review.status==="SOURCE_API_PASS_NATIVE_PENDING");
  check(p.id+": genuine source origin and digest",review.reviewed_commit===p.source.commit&&review.source.commit===p.source.commit&&review.source.sha256===p.source.sha256&&(review.source.git_blob||review.source.git_blob_sha1)===p.source.git_blob);
  check(p.id+": genuine audit origin and digest",review.audit.commit===p.audit.commit&&review.audit.sha256===p.audit.sha256&&(review.audit.git_blob||review.audit.git_blob_sha1)===p.audit.git_blob);
  check(p.id+": genuine exact full public and expanded types",review.full_public_types[p.endpoint]===pd.raw_type.trim()&&review.full_expanded_types[p.endpoint]===pa.raw_audit_type.trim());
  check(p.id+": genuine full expanded equality flag",review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  check(p.id+": genuine caller count",review.explicit_argument_counts[p.endpoint]===9);
  check(p.id+": no current genuine blocker",review.checks_failed===0&&Array.isArray(review.blockers)&&review.blockers.length===0);
  check(p.id+": provider native and object readiness not inferred",p.native_accepted===false&&p.portable_objects_ready===false&&review.native_acceptance===false);
  const path=I.ancestry.provider_review_paths[p.id];
  check(p.id+": exact final-to-report lineage",path.at(-2)===p.genuine_final&&path.at(-1)===p.review.commit&&p.final_metadata.parents.includes(p.review.commit));
  check(p.id+": current final receipt origin",p.final_receipt.commit===p.genuine_final);
  for(const role of ["source","audit","peer"]){
   const bind=I.path_bindings[p.id+"_"+role],r=role==="peer"?p.review:p[role];
   check(p.id+" "+role+": actual immutable path metadata",bind.commit===r.commit&&bind.path===r.path&&bind.node.sha===r.git_blob&&bind.node.size===r.bytes);
  }
  for(const row of p.returned_rows)for(let n=0;n<row.fields.length;n++){
   const f=row.fields[n];check(p.id+" "+row.source_row+"→"+row.target_row+" "+f.field,norm(pd.raw_type).includes(norm(f.literal))&&source.includes(row.proofs[n]));
  }
  providerInterfaces.push({id:p.id,module:p.module,endpoint:p.endpoint,raw_public_type:pd.raw_type,raw_audit_type:pa.raw_audit_type,full_public_type:pd.raw_type.trim(),full_expanded_type:pa.raw_audit_type.trim(),arguments:pa.arguments,application:p.call,source:p.source.commit,genuine_report:p.review.commit,genuine_final:p.genuine_final});
 }
 check("all40 provider row-field transports covered",I.providers.reduce((n,p)=>n+p.returned_rows.reduce((m,r)=>m+r.fields.length,0),0)===40);
 check("three-nine-four current genuine no longer missing",I.providers.find(p=>p.id==="three_nine_four").review.commit==="f39b2b263f22aafc76ff2cc596e4325706a1702e");
 check("first-edge audit path gap closed",I.first_audit_origin_path.node.sha===I.providers[0].audit.git_blob&&I.first_audit_origin_path.node.size===1384);
 check("Foundation actual origin path retained",I.foundation_origin_path.node.sha===I.foundation.git_blob&&I.foundation_origin_path.node.size===I.foundation.bytes);
 const fd=parse(I.foundation.content);
 for(const f of I.foundation_interfaces){
  const d=fd.find(x=>x.name===f.name);
  check(f.fqn+": exact complete public type inspected",!!d&&!d.private&&d.raw_type===f.raw_public_type);
  check(f.fqn+": caller order",same(U.explicitArguments(d.raw_type),f.caller_order));
  check(f.fqn+": actual direct application retained",source.includes(f.fqn));
 }
 check("canonical width equality avoids row substitution",source.includes("(orbit 196 k) d W hcanon).symm.trans")&&source.includes("(orbit 196 k) e Q he)"));
 check("initialW6 precedes clock lower bound",source.indexOf("⟨hW6,r,L,z")<source.indexOf("have hclock : 5 ≤ k"));
 check("clock bound derived from existing public numeric bound",source.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&source.includes("have hWQ : W = Q :="));
 for(const n of [1,2,3])check("positive earlier clock k-"+n,source.includes("have hk"+n+" : 0 < k-"+n+" := by omega"));
 for(const [name,literal] of [["htime2","(k-1)-1 = k-2"],["htime3a","(k-1)-2 = k-3"],["htime3b","(k-2)-1 = k-3"]])check(name+": explicit natural subtraction normalization",source.includes("have "+name+" : "+literal+" := by omega"));
 check("same first row transported through width equality",source.includes("rw [hLW] at hr har hngR hstepR hcolsR hprefixR hlowR hhighR hcornerR"));
 check("same second row transported through width equality",source.includes("rw [hMW] at hs has hngS hstepS hcolsS hprefixS hlowS hhighS"));
 check("width binders are not deleted with subst",!/^\s*subst\b/m.test(source));
 check("both bit arms retained without scalar enumeration",source.includes("by_cases hz0 : z = 0")&&source.includes("have hz1 : z = 1 := by omega"));
 check("zero arm keeps exact nested provider clocks",source.includes("rw [htime2] at hs")&&source.includes("rw [htime3a] at ht"));
 check("one arm keeps exact nested provider clock",source.includes("rw [htime3b] at ht"));
 check("identical full correlated return tuple in both arms",[...source.matchAll(/refine ⟨hW7,hk1,hk2,hk3,z,r,s,t,hz,/g)].length===2);
 check("both first-row join and cuts survive both returns",[...source.matchAll(/hr,har,hngR,hstepR,hcolsR,hprefixR,hlowR,hhighR,hcornerR,/g)].length===2);
 check("both second-row join and low cuts survive both returns",[...source.matchAll(/hs,has,hngS,hstepS,hcolsS,\?_,hlowS,\?_,/g)].length===2);
 check("both third-row join and cuts survive both returns",[...source.matchAll(/ht,hat,hngT,hstepT,hcolsT,\?_,hlowT,hhighT⟩/g)].length===2);
 check("zero-arm prefix and wrap specialization retained",source.includes("simpa only [hz0, Nat.mul_zero, Nat.add_zero] using hprefixS")&&source.includes("simpa only [hz0] using hhighS")&&source.includes("simpa only [hz0, Nat.add_zero] using hprefixT"));
 check("one-arm prefix and wrap specialization retained",source.includes("simpa only [hz1, Nat.reduceMul, Nat.reduceAdd] using hprefixS")&&source.includes("simpa only [hz1] using hhighS")&&source.includes("simpa only [hz1, Nat.reduceAdd] using hprefixT"));
 check("394 width-five result is not strengthened in its own API",I.providers.find(p=>p.id==="three_nine_four").raw_public_type.includes("5 ≤ W ∧ W ≠ 6"));
 check("width seven supplied separately by both branch providers",I.providers.filter(p=>["residual","six_eighteen"].includes(p.id)).every(p=>p.raw_public_type.includes("7 ≤ W")));
 check("no new width-only or one-nine-twelve provider dependency",imports.length===5&&!imports.some(m=>/WidthSeven|OneNineTwelve/.test(m)));
 check("all existing source-final paths start at real planned ancestry",same(I.ancestry.planned_documentary_parents,[I.source.commit,"febf3cdc86e1cdf754eb44af58f2bdb551559f0b"]));
 check("historical26 remains separate",I.initial_checkpoint.historical_checks.checks_passed===26&&I.initial_checkpoint.historical_checks.checks_failed===0);
 check("shared Root outline and Incoming authorship disclosed",I.source_author==="Incoming"&&I.shared_mathematical_outline==="Root");
 check("no current genuine or native approval asserted",I.current_independent_approval===null&&I.native_accepted===false&&I.portable_provider_objects_ready===false);
 check("no scalar/proof/native/original/ref operations",Object.values(I.operations).every(v=>v===0));
 const failed=checks.filter(c=>!c.pass);
 return{schema:"p196-thirteen-sixteen-nine-three-predecessor-author-static-v1",status:failed.length?"AUTHOR_STATIC_BLOCKED":"AUTHOR_STATIC_PASS_GENUINE_NATIVE_PENDING",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,api,provider_interfaces:providerInterfaces,returned_row_fields:24,provider_field_transports:40,source_changed:false,audit_changed:false,lean_parse_verified:false,native_acceptance:false,independent_review:false};
}