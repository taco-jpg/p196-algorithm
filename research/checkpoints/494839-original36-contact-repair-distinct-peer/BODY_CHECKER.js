function checkContact36Body(I,H){
 const rows=[],findings=[];const ok=(id,value,details)=>{const r={id,pass:!!value};if(details!==undefined)r.details=details;rows.push(r);if(!r.pass)findings.push(r);};
 const same=(a,b)=>!!a&&!!b&&["git_blob","bytes","sha256"].every(k=>a[k]===b[k]);
 const count=(s,t)=>s.split(t).length-1;
 const audits=(s,ns)=>s.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>{const n=l.slice(14).trim();return n.startsWith(ns+".")?n:ns+"."+n;});
 const expected=[
 {id:"phase_rank_transport",before:"    simpa only [hPhase] using hiRank",after:"    exact (congrArg\n      (fun d : Candidate => i<rank (markedPattern d.1.1 d.2))\n      hPhase).mp hiRank"},
 {id:"nat_quotient_nonnegative",before:"        (show (0 : Int)≤((t/p : Nat) : Int) by omega)",after:"        (Int.ofNat_nonneg (t/p))"}
 ];
 const derived=[];
 for(const s of I.sides){
  const p=s.side,A=s.prior_API.doc,V=s.inverse.doc,b=s.previous.raw,a=s.current.raw,D=s.driver.raw,subject=A.subject,peer=I.prior_peer.doc.subjects.find(x=>x.module===subject.module);
  for(const [name,w] of Object.entries({previous:s.previous,current:s.current,driver:s.driver,inverse:s.inverse,prior_API:s.prior_API}))ok(p+"."+name+".full_text_identity",same(H.textPin(w.raw),w.pin));
  ok(p+".prior_peer_source",same(peer.source,s.previous.pin));
  ok(p+".prior_peer_driver",same(peer.driver,s.driver.pin));
  ok(p+".prior_peer_API",same(peer.API,s.prior_API.pin));
  ok(p+".prior_API_source",same(subject.source,s.previous.pin));
  ok(p+".prior_API_driver",same(subject.driver,s.driver.pin));
  ok(p+".prior_API_whole_source",A.whole_source_utf8===b);
  ok(p+".inverse_module",V.module===subject.module);
  ok(p+".inverse_schema",V.schema==="P196_FIRST_CONTACT_ORIGINAL36_TWO_SITE_REPAIR_INVERSE_V1");
  ok(p+".inverse_status",V.status===(p==="original"?"MEASURED_ORIGINAL36_REJECTION_PROOF_ONLY_SUCCESSOR_SOURCE_ONLY":"PREVENTIVE_UNINVOKED_MIRROR_PROOF_ONLY_SUCCESSOR_SOURCE_ONLY"));
  ok(p+".inverse_before_source",same(V.before_source,s.previous.pin));
  ok(p+".inverse_after_source",same(V.after_source,s.current.pin));
  ok(p+".inverse_driver",same(V.unchanged_driver,s.driver.pin));
  ok(p+".inverse_whole_before",V.whole_before_utf8===b);
  ok(p+".inverse_whole_after",V.whole_after_utf8===a);
  ok(p+".exact_two_regions",V.regions.length===2);
  let forward=b,totalShift=0;const baseRegions=[];
  for(let j=0;j<V.regions.length;j++){
   const r=V.regions[j],e=expected[j],id=p+".region"+j;
   ok(id+".literal_edit",r.id===e.id&&r.before===e.before&&r.after===e.after);
   ok(id+".before_identity",same(H.textPin(r.before),r.before_identity));
   ok(id+".after_identity",same(H.textPin(r.after),r.after_identity));
   ok(id+".sequential_offset",forward.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);
   ok(id+".single_before_occurrence",count(forward,r.before)===1);
   baseRegions.push({...r,original_start:r.start_utf16-totalShift});
   forward=forward.slice(0,r.start_utf16)+r.after+forward.slice(r.start_utf16+r.before.length);
   totalShift+=r.after.length-r.before.length;
  }
  ok(p+".whole_forward",forward===a);
  let reverse=a;for(let j=V.regions.length-1;j>=0;j--){const r=V.regions[j];ok(p+".region"+j+".reverse_offset",reverse.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);reverse=reverse.slice(0,r.start_utf16)+r.before+reverse.slice(r.start_utf16+r.after.length);}
  ok(p+".whole_reverse",reverse===b);
  ok(p+".byte_delta46",s.current.pin.bytes-s.previous.pin.bytes===46);
  ok(p+".UTF16_delta48",a.length-b.length===48&&totalShift===48);
  const shift=x=>baseRegions.reduce((z,r)=>z+(x>=r.original_start+r.before.length?r.after.length-r.before.length:0),0);
  const changedName=p==="original"?"original_first_contact_negative_timer":"actual_first_contact_negative_timer";
  const decls=A.own_declarations.map((d,j)=>{
   const start=d.source_start_utf16+shift(d.source_start_utf16),end=d.source_end_utf16+shift(d.source_end_utf16);
   const hs=d.source_header_start_utf16+shift(d.source_header_start_utf16),he=d.source_header_end_utf16+shift(d.source_header_end_utf16);
   const fresh=a.slice(start,end),header=a.slice(hs,he);
   ok(p+".decl"+j+".old_complete_slice",b.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
   ok(p+".decl"+j+".old_header_slice",b.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
   ok(p+".decl"+j+".public_or_private_header_unchanged",header===d.full_header);
   const inside=baseRegions.filter(r=>r.original_start>=d.source_start_utf16&&r.original_start<d.source_end_utf16);
   if(d.name===changedName){ok(p+".decl"+j+".only_target_contains_both_edits",inside.length===2);let expectedBody=d.full_declaration;for(const r of expected)expectedBody=expectedBody.replace(r.before,r.after);ok(p+".decl"+j+".complete_expected_body",fresh===expectedBody);}
   else{ok(p+".decl"+j+".complete_body_unchanged",inside.length===0&&fresh===d.full_declaration);}
   return {index:j,name:d.name,qualified_name:d.qualified_name,visibility:d.visibility,source:s.current.pin,source_start_utf16:start,source_end_utf16:end,source_header_start_utf16:hs,source_header_end_utf16:he,full_header:header,header_identity:H.textPin(header),full_declaration:fresh,declaration_identity:H.textPin(fresh),full_type:d.full_type};
  });
  ok(p+".lexical_prefix_unchanged",a.slice(0,decls[0].source_start_utf16)===b.slice(0,A.own_declarations[0].source_start_utf16));
  ok(p+".all_named_declarations_count",A.own_declarations.length===(p==="original"?10:8));
  ok(p+".all_imports_unchanged",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(b.match(/^import .+$/gm)));
  ok(p+".driver_whole_text_unchanged",D===A.complete_public_type_driver.whole_utf8&&same(s.driver.pin,A.complete_public_type_driver.source));
  ok(p+".three_public_types",A.public_types.length===3);
  for(let j=0;j<A.public_types.length;j++){
   const t=A.public_types[j],d=decls.find(x=>x.name===t.name);
   ok(p+".type"+j+".full_header",d.full_header===t.full_header);
   ok(p+".type"+j+".full_type",d.full_type===t.full_type);
   ok(p+".type"+j+".complete_imported_example",D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.full_imported_example);
   ok(p+".type"+j+".header_identity",same(H.textPin(t.full_header),t.header_identity));
   ok(p+".type"+j+".example_identity",same(H.textPin(t.full_imported_example),t.example_identity));
  }
  ok(p+".source_ordered_audits_unchanged",JSON.stringify(audits(a,subject.namespace))===JSON.stringify(A.ordered_audits));
  ok(p+".driver_ordered_audits_unchanged",JSON.stringify(audits(D,subject.namespace))===JSON.stringify(A.ordered_audits));
  ok(p+".same_full_phase_orientation",a.includes("have hPhase : iterate profileSuccessor t c=\n      iterate profileSuccessor (t%p) c"));
  ok(p+".same_nat_quotient_argument",a.includes("(Int.ofNat_nonneg (t/p))")&&!a.includes(expected[1].before));
  ok(p+".existing_explicit_endpoint_casts_literal",a.includes("exact ⟨Int.ofNat_le.mpr hPositive,Int.ofNat_le.mpr hSmall⟩")&&a.includes("exact Int.ofNat_le.mpr hPhaseLower"));
  ok(p+".same_strict_prefix_binder",decls.find(d=>d.name===changedName).full_header.includes("(hBefore : ∀ r, r<t →"));
  ok(p+".same_starting_n_and_contact_time",decls.find(d=>d.name===changedName).full_header.includes("(n t : Nat)")&&decls.find(d=>d.name===changedName).full_header.includes("actualStock q L c n t i"));
  ok(p+".diagnostic_pin",same(V.diagnostic.stdout,I.stdout.pin)&&same(V.diagnostic.receipt,I.receipt.pin));
  ok(p+".diagnostic_actual_mirror_uninvoked_qualification",V.diagnostic.actual_mirror_was_not_invoked===true);
  derived.push({side:p,module:subject.module,source:s.current.pin,driver:s.driver.pin,old_source:s.previous.pin,old_API:s.prior_API.pin,namespace:subject.namespace,own_declarations:decls,public_types:A.public_types.map(t=>{const d=decls.find(x=>x.name===t.name);return {...t,source:s.current.pin,source_start_utf16:d.source_start_utf16,source_end_utf16:d.source_end_utf16,source_header_start_utf16:d.source_header_start_utf16,source_header_end_utf16:d.source_header_end_utf16};}),ordered_audits:A.ordered_audits});
 }
 ok("prior_peer.closed_static_boundary",I.prior_peer.doc.status==="CLOSED_CURRENT_SOURCE_DRIVER_API_AND_CLOSURE_NATIVE_PENDING"&&I.prior_peer.doc.findings.length===0);
 ok("diagnostic.stdout_identity",same(H.textPin(I.stdout.raw),I.stdout.pin));
 ok("diagnostic.receipt_identity",same(H.textPin(I.receipt.raw),I.receipt.pin));
 const R=I.receipt.doc;ok("diagnostic.exact_rejected_module",R.module==="P196.CarrySwitchOriginalFirstContact"&&R.index===1);
 ok("diagnostic.original_source_identity",same(R.source,I.sides[0].previous.pin)&&same(R.original.source,R.source));
 ok("diagnostic.failure_not_admission",R.status==="REJECTED"&&R.original.status==="REJECTED"&&R.original.exit_code===1&&R.usable_fresh_object===false&&R.original.adoptable_object===false);
 ok("diagnostic.exact_one_original_entry",R.original.original_invocations===1&&R.original.new_guard_source_compiler_invocations===1);
 ok("diagnostic.stdout_binding",R.original.stdout.bytes===I.stdout.pin.bytes&&R.original.stdout.sha256===I.stdout.pin.sha256);
 ok("diagnostic.phase_failure_exact",I.stdout.raw.includes(":328:4: error: type mismatch, term")&&I.stdout.raw.includes("iterate profileSuccessor t c")&&I.stdout.raw.includes("iterate profileSuccessor (t % p) c"));
 ok("diagnostic.nonnegative_failure_exact",I.stdout.raw.includes(":354:47: error: omega could not prove")&&I.stdout.raw.includes("o := ↑t / ↑p"));
 ok("diagnostic.failed_axiom_audits_retained",count(I.stdout.raw,"sorryAx")===2);
 ok("standard.IntOrder.full_identity",same(H.textPin(I.IntOrder.raw),I.IntOrder.pin));
 const std="theorem ofNat_nonneg (n : Nat) : 0 ≤ (n : Int) := ⟨_⟩";
 ok("standard.Int.ofNat_nonneg.exact_contract",I.IntOrder.raw.includes(std));
 ok("standard.Int.ofNat_nonneg.qualified_namespace",I.IntOrder.raw.slice(0,I.IntOrder.raw.indexOf(std)).includes("namespace Int"));
 const standard={module:"Init.Data.Int.Order",namespace:"Int",qualified_name:"Int.ofNat_nonneg",source:I.IntOrder.pin,source_start_utf16:I.IntOrder.raw.indexOf(std),source_end_utf16:I.IntOrder.raw.indexOf(std)+std.length,full_declaration:std,declaration_identity:H.textPin(std),official_version:"leanprover/lean4:v4.19.0"};
 return {schema:"P196_CONTACT36_DISTINCT_BODY_CHECKS_V1",comparisons:rows.length,findings,rows,derived,standard_contract:standard,execution:{lean:0,source:0,driver:0,controller:0,original_endpoints:0}};
}
