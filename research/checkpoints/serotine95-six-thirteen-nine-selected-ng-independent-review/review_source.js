function reviewSixThirteenSelected(I,H,parse,U){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}),same=U.same;
 const docs=I.author_documents,api=JSON.parse(docs["API_BINDINGS.json"].content),m=JSON.parse(docs["AUTHOR_INPUTS_MANIFEST.json"].content);
 const whole=m.parts.map(p=>docs[p.path].content).join(""),a=JSON.parse(whole),s=I.source.content,t=I.audit.content,ds=parse(s),pub=ds.filter(x=>!x.private);
 const pins=(name,text,p)=>{const q=H(text);for(const k of ["bytes","sha256","git_blob"])C(name+" "+k,q[k]===p[k]);};
 pins("complete author input",whole,m.whole);
 C("exact ordered five author parts",m.parts.length===5&&m.parts.every((p,n)=>p.path==="inputs/AUTHOR_INPUTS.part-"+String(n).padStart(3,"0")+".json.txt"));
 for(const [name,r] of Object.entries(docs)){pins("whole author document "+name,r.content,r);C("actual author blob entry "+name,r.actual_entry.sha===r.git_blob&&r.actual_entry.size===r.bytes);}
 C("twenty-four published author documents and one prepared receipt",Object.keys(docs).length===25&&docs["PUBLICATION_READBACK.json"].commit===null&&Object.entries(docs).filter(([k])=>k!=="PUBLICATION_READBACK.json").every(([,r])=>r.commit===I.identity.binding));
 for(const key of ["source","audit"]){const r=I[key];pins("current "+key,r.content,r);C(key+" source pair",r.commit===I.identity.pair);C(key+" exact API path and origin",api[key].commit===r.commit&&api[key].path===r.path);pins(key+" author API claim",r.content,api[key]);C(key+" Git aliases",api[key].git_blob_sha1===r.git_blob&&r.api_git_blob===r.git_blob);}
 C("source and audit unchanged",I.source_or_audit_changed===false&&a.candidate.source===s&&a.candidate.audit===t);
 C("one complete public declaration and no private declarations",ds.length===1&&pub.length===1&&pub[0].name==="actual196_six_thirteen_nine_selected_nongrowth_profile");
 C("two exact direct imports",same(s.match(/^import .+$/gm),["import P196.Actual196NongrowthAdjacency.SixThirteenNineIncomingProfile","import P196.Actual196NongrowthAdjacency.ThreeSixFourteenIncomingObstruction"]));
 C("one source namespace and exact close",(s.match(/^namespace .+$/gm)||[]).join("\n")==="namespace "+api.module&&s.endsWith("end "+api.module+"\n"));
 for(const [name,txt] of [["source",s],["audit",t]]){C(name+" opens required namespaces",txt.includes("open DecimalDigits FoldedDecimal Lychrel196\n"));C(name+" strict autoImplicit and async options",txt.includes("set_option autoImplicit false\n")&&txt.includes("set_option Elab.async false\n"));C(name+" no escapes or lint relaxation",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx|set_option\s+linter\./.test(txt));}
 C("source fixed proof limits",s.includes("set_option maxRecDepth 100000\n")&&s.includes("set_option maxHeartbeats 4000000\n"));
 C("audit imports selected module only",(t.match(/^import .+$/gm)||[]).join("\n")==="import "+api.module);
 const pairs=U.fullAudit(s,t,api.module,parse),p=pairs[0],ep=api.module+"."+pub[0].name,raw=pub[0].raw_type,args=["k","W","d","hk","hcanon","hW","h0","h1","h2"];
 C("one full imported audit",pairs.length===1&&p.endpoint===ep);
 C("literal complete source and audit type equality",p.raw_public_type===raw&&p.raw_audit_type===raw);
 C("raw1428 and trimmed1422",H(raw).bytes===1428&&H(raw.trim()).bytes===1422&&api.raw_type_bytes===1428&&api.trimmed_type_bytes===1422);
 for(const field of ["raw_public_types","raw_expanded_types"])C("complete "+field,same(api[field],{[ep]:raw}));
 for(const field of ["full_public_types","full_expanded_types"])C("complete "+field,same(api[field],{[ep]:raw.trim()}));
 C("full count and exact endpoint map",api.full_type_count===1&&api.explicit_imported_types===1&&same(api.endpoints,[ep]));
 C("all nine callers in exact order",same(p.arguments,args)&&same(api.argument_order[ep],args)&&api.explicit_argument_counts[ep]===9&&same(a.candidate.explicit_arguments,args));
 C("literal full audit application",t.includes(ep+"\n    "+args.join(" ")));
 C("source axiom print under namespace",(s.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+pub[0].name&&s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+api.module));
 C("audit full FQN axiom print",(t.match(/^#print axioms .+$/gm)||[]).join("\n")==="#print axioms "+ep);
 C("no added caller guard",raw.slice(0,raw.indexOf("6 ≤ W")).includes("(hk : 0 < k)")&&!raw.slice(0,raw.indexOf("6 ≤ W")).includes("k-1")&&same(U.explicitArguments(raw),args));
 const reuse=JSON.parse(docs["REUSE_AND_DEPENDENCY_BINDINGS.json"].content);
 const route={six:"six_thirteen",three:"three_six"};
 for(const [k,stem] of Object.entries(route)){
  const o=a.providers[k],claim=reuse.providers[k],sr=I.current_provider_reads[stem+"_source"],ar=I.current_provider_reads[stem+"_audit"],pr=I.current_provider_reads[stem+"_peer"],rr=I.current_provider_reads[stem+"_receipt"],peer=JSON.parse(pr.content),pd=parse(sr.content).filter(x=>!x.private),pf=U.fullAudit(sr.content,ar.content,claim.module,parse),pe=claim.endpoints[0];
  for(const [kind,r,q] of [["source",sr,claim.source],["audit",ar,claim.audit],["peer",pr,claim.genuine_review],["receipt",rr,claim.genuine_final]]){pins(k+" whole "+kind,r.content,r);C(k+" "+kind+" origin",r.commit===q.commit&&r.path===q.path);pins(k+" "+kind+" documentary pin",r.content,q);}
  C(k+" current source equals complete author input",sr.content===o.text&&sr.commit===o.origin.commit&&sr.path===o.origin.path);
  C(k+" current audit equals complete author input",ar.content===o.audit.text&&ar.commit===o.audit.origin.commit&&ar.path===o.audit.origin.path);
  C(k+" current genuine report equals author input",pr.content===a.reviews[k].text&&pr.commit===a.reviews[k].origin.commit);
  C(k+" current genuine receipt equals author input",rr.content===a.review_receipts[k].text&&rr.commit===a.review_receipts[k].origin.commit);
  C(k+" actual complete public type",pd.length===1&&pf.length===1&&pf[0].endpoint===pe&&pd[0].raw_type===claim.raw_public_types[pe]);
  C(k+" provider full standalone audit matches",pf[0].raw_public_type===pf[0].raw_audit_type&&same(pf[0].arguments,args));
  C(k+" genuine reviewed source and audit origin",peer.reviewed_commit===sr.commit&&peer.source.commit===sr.commit&&peer.audit.commit===ar.commit);
  C(k+" genuine source/audit Git pins",peer.source.git_blob===sr.git_blob&&peer.audit.git_blob===ar.git_blob&&peer.source.sha256===sr.sha256&&peer.audit.sha256===ar.sha256);
  C(k+" genuine full raw and trimmed API",peer.raw_public_types[pe]===pd[0].raw_type&&peer.full_public_types[pe]===pd[0].raw_type.trim()&&peer.full_expanded_types[pe]===pd[0].raw_type.trim());
  C(k+" genuine source-only pass",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_failed===0&&peer.blockers.length===0&&peer.native_acceptance===false);
  C(k+" pending native and portable objects retained",claim.native_acceptance===false&&claim.portable_object==="PENDING"&&a.native_status["provider_"+k]===false);
  const fm=I.metadata[k+"_final"];
  C(k+" actual final metadata binds genuine report",fm.sha===rr.commit&&fm.parents.length===1&&fm.parents[0].sha===pr.commit);
 }

 C("private provider proof copies absent",reuse.private_body_copies===0&&ds.every(x=>!x.private));
 C("actual direct profile call occurs once",(s.match(/SixThirteenNineIncomingProfile\.actual196_six_thirteen_nine_incoming_profile/g)||[]).length===1&&s.includes("k W d hk hcanon hW h0 h1 h2"));
 C("actual direct obstruction call occurs once",(s.match(/ThreeSixFourteenIncomingObstruction\.actual196_three_six_fourteen_impossible/g)||[]).length===1&&s.includes("(k-1) L r htime hprev (by omega) hp0 hp1 hp14"));
 const fr=I.current_provider_reads.foundation;pins("actual Foundation source",fr.content,fr);pins("documented Foundation source",fr.content,a.foundation.pin);
 C("actual Foundation origin and complete source",fr.content===a.foundation.text&&fr.commit===a.foundation.origin.commit&&fr.path===a.foundation.origin.path);
 for(const x of a.foundation.public_declarations){const fd=parse(fr.content).find(q=>q.name===x.name);C("Foundation exact used public type "+x.name,!!fd&&fd.raw_type===x.raw_type);C("Foundation exact retained declaration slice "+x.name,fr.content.includes(x.whole));}
 C("Foundation numeric bound has no clock guard",a.foundation.public_declarations[0].raw_type===" (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7 ");
 C("Foundation length uniqueness type",a.foundation.public_declarations[1].raw_type===" (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L ");
 C("positive predecessor clock is derived inside NG arm",s.indexOf("have htime : 0 < k-1 := by")>s.indexOf("rcases hngCase")&&s.indexOf("have htime")<s.indexOf("have hz0"));
 C("Foundation numeric bound uses same predecessor clock",s.includes("DecimalWidthGrowth.numeric196_width_bounds (k-1)"));
 C("correct L=Q canonical width orientation",s.includes("have hLQ : L = Q :=")&&s.includes("(orbit 196 (k-1)) r L hprev).symm.trans")&&s.includes("(orbit 196 (k-1)) e Q he)"));
 C("upper width bound and predecessor width floor retained",s.includes("⟨e,Q,he,_hlower,hupper⟩")&&s.includes("⟨hW6,r,L,hprev,ha,hL5,hstep,hcols,hmode⟩"));
 for(const [i,v] of [[0,"3"],[1,"6"],[2,"9+5*z"]])C("typed SAME-row column projection "+i,s.includes("have hp"+i+" : columnSum r L "+i+" = "+v+" := by\n      simpa using congrArg (fun xs : List Nat => xs["+i+"]!) hprefix"));
 C("z bit and zero/nonzero split preserved",s.includes("⟨hng,hwidth,z,hz,hprefix,hlow,hhigh,hcorner⟩")&&s.includes("by_cases hzero : z = 0")&&s.includes("have hone : z = 1 := by omega"));
 C("third14 specialization is explicit and typed",s.includes("have hp14 : columnSum r L 2 = 14 := by\n          simpa only [hone, Nat.reduceMul, Nat.reduceAdd] using hp2"));
 C("obstruction yields exactly z0",s.includes("have hz0 : z = 0 := by")&&s.includes("hp0 hp1 hp14).elim"));
 C("L6 contradiction uses existing same-row corner",s.includes("have hnot6 : L ≠ 6 := by\n        intro hsix\n        have hz1 : z = 1 := hcorner hsix\n        omega"));
 C("L>=7 uses retained L=W and global W>=6",s.includes("have hL7 : 7 ≤ L := by")&&s.includes("⟨hng,hwidth,hL7,?_,?_,hhigh⟩")&&raw.includes("carry (columnSum r L) L = 0 ∧ L = W ∧ 7 ≤ L"));
 C("NG prefix and low cuts specialize only z0",s.includes("simpa only [hz0, Nat.mul_zero, Nat.add_zero] using hprefix")&&s.includes("simpa only [hz0] using hlow"));
 C("same reflected cuts retained",raw.includes("= [0,0,1,1]")&&s.includes("⟨hng,hwidth,hL7,?_,?_,hhigh⟩"));
 C("all common witnesses and joins retained in NG proof",s.includes("⟨hW6,r,L,hprev,ha,hL5,hstep,hcols,Or.inl ?_⟩"));
 C("all common witnesses and exact whole G proof retained",s.includes("exact ⟨hW6,r,L,hprev,ha,hL5,hstep,hcols,Or.inr hgCase⟩")&&!s.includes("rcases hgCase"));
 C("no width binder substitution",!/\bsubst\b/.test(s));
 const d=JSON.parse(docs["PUBLIC_INTERFACE_EXTENSION.json"].content),providerRaw=parse(I.current_provider_reads.six_thirteen_source.content).find(x=>!x.private).raw_type;
 C("type delta complete actual provider before",d.before===providerRaw&&d.before===a.type_delta.before);
 C("type delta complete actual wrapper after",d.after===raw&&d.after===a.type_delta.after);
 C("single before and after NG frames",d.before.split(d.before_frame).length===2&&d.after.split(d.after_frame).length===2);
 C("whole forward type frame",d.before.replace(d.before_frame,d.after_frame)===d.after);
 C("whole inverse type frame",d.after.replace(d.after_frame,d.before_frame)===d.before);
 C("common full type prefix preserved",d.before.slice(0,d.before.indexOf(d.before_frame))===d.after.slice(0,d.after.indexOf(d.after_frame)));
 C("complete growing type and corners preserved",d.before.endsWith(d.complete_growing_disjunct)&&d.after.endsWith(d.complete_growing_disjunct)&&d.complete_growing_disjunct.includes("(L = 5 → c = 0 ∧ t = b)")&&d.complete_growing_disjunct.includes("(L = 6 → t = c)"));
 const assembly=JSON.parse(docs["SOURCE_ASSEMBLY.json"].content);
 C("complete published source assembly",assembly.preamble+"theorem "+assembly.endpoint+assembly.public_type+":="+assembly.public_proof+assembly.postamble===s);
 C("complete input source assembly",a.assembly.preamble+"theorem "+a.candidate.endpoint+a.assembly.raw_type+":="+a.assembly.proof+a.assembly.postamble===s);
 C("assembly full public type",assembly.public_type===raw&&same(assembly.private_bodies,[]));
 const fields=JSON.parse(docs["SAME_HISTORY_DERIVATION.json"].content).field_mapping;
 C("fourteen explicit same-row field mappings",fields.length===14&&same(fields,a.field_mapping));
 C("complete G field mapping unchanged",fields[13].before===d.complete_growing_disjunct&&fields[13].after===d.complete_growing_disjunct);

 C("actual source core parents retain both genuine finals",same(I.metadata.source.parents.map(x=>x.sha),[I.current_provider_reads.six_thirteen_receipt.commit,I.current_provider_reads.three_six_receipt.commit]));
 C("actual source tree identity",I.metadata.source.sha===I.identity.pair&&I.metadata.source.tree.sha==="19a82dfbf623458b2e9e2e4dd014fe369c688fa9");
 C("actual binding is sole source child",I.metadata.binding.sha===I.identity.binding&&same(I.metadata.binding.parents.map(x=>x.sha),[I.identity.pair]));
 C("actual initial package is exactly23 additions",I.actual_deltas.source.files.length===23&&I.actual_deltas.source.files.every(x=>x.status==="added"&&(x.filename||x.path).startsWith(I.identity.source_prefix+"/")));
 C("actual binding exactly three documentary additions",I.actual_deltas.binding.files.length===3&&I.actual_deltas.binding.files.every(x=>x.status==="added")&&same(I.actual_deltas.binding.files.map(x=>(x.filename||x.path).split("/").pop()).sort(),["API_BINDINGS.json","CORE_READBACK.json","SOURCE_PAIR_BINDINGS.json"]));
 const pb=JSON.parse(docs["SOURCE_PAIR_BINDINGS.json"].content),cr=JSON.parse(docs["CORE_READBACK.json"].content),pr=JSON.parse(docs["PUBLICATION_READBACK.json"].content);
 C("current source-pair binding matches both origins",pb.source_origin===I.identity.pair&&pb.audit_origin===I.identity.pair&&pb.source_and_audit_unchanged_from_initial_tree===true);
 C("author core readback status",cr.core===I.identity.pair&&cr.complete_file_count===23&&cr.files.length===23&&cr.status==="PASS");
 C("prepared author receipt exact complete pin",docs["PUBLICATION_READBACK.json"].bytes===39736&&docs["PUBLICATION_READBACK.json"].git_blob==="84c853827b9988afe4f911cf14735bdef8cfd25f"&&docs["PUBLICATION_READBACK.json"].sha256==="70feaaad6b84d69b4465e1cbfd143a63e4b500e95c8516fb54729894554c4dd4");
 C("prepared author receipt retains actual26 original reads",pr.source_pair===I.identity.pair&&pr.current_document_binding===I.identity.binding&&pr.complete_file_version_reads===26&&pr.source_audit_changed_after_initial_tree===false);
 C("prepared receipt tree differs by one exact receipt",I.actual_deltas.prepared_receipt.length===1&&I.actual_deltas.prepared_receipt[0].status==="added"&&I.actual_deltas.prepared_receipt[0].after.sha===docs["PUBLICATION_READBACK.json"].git_blob);
 C("unpublished author final and three failures explicit",I.identity.author_final===null&&I.publication_qualification.standalone_author_final===null&&I.publication_qualification.wrapper_prepared_receipt.failed_submissions_attributed.length===3);
 C("Root shared outline disclosed",a.contributions.composition_outline==="Root95"&&a.contributions.author==="R134");
 C("reviewer prior provider review disclosed",I.reviewer_prior_role.includes("ThreeSixFourteen")&&I.reviewer_prior_role.includes("did not author"));
 C("both provider imports and consumer native pending",api.native_acceptance===false&&api.provider_native_acceptance===false&&api.portable_provider_objects==="PENDING"&&a.native_status.candidate===false&&I.native_acceptance===false);
 C("no scalar census or accepted proof execution",reuse.new_scalar_diagnostics===0&&a.operations.scalar_diagnostics===0&&a.operations.accepted_proof_execution===0&&Object.values(I.restricted_operations).every(x=>x===0));
 C("no current FIVE change",a.native_status.current_five_cohort_modified===false&&I.publication_qualification.scope.current_five_unchanged===true);
 C("P196 remains undecided",api.original196_status==="UNDECIDED"&&a.original196_status==="UNDECIDED");
 return{schema:"p196-six-thirteen-selected-independent-check-results-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,raw_public_types:{[ep]:raw},raw_expanded_types:{[ep]:p.raw_audit_type},full_public_types:{[ep]:raw.trim()},full_expanded_types:{[ep]:p.raw_audit_type.trim()},argument_order:{[ep]:args},explicit_argument_counts:{[ep]:9}};
}
