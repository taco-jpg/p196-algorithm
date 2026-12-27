"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const end="\nend "+input.module+"\n";
 if(!input.parent.source.raw.endsWith(end))throw Error("exact parent ending");
 const extension="\n/-! The earlier two public endpoints remain literal. This extension removes only their eleven/ten corner using the actual ninth guard. -/\n\n"+
  input.generic_header+" := "+input.generic_proof+"\n\n"+
  input.point_header+" := "+input.point_proof+"\n\n"+
  input.header+" := "+input.proof+"\n\n#print axioms seven_ten_eleven_three_guard_restriction\n";
 const source=input.parent.source.raw.slice(0,-end.length)+extension+end;
 const d=P.decl(source,"theorem seven_ten_eleven_three_guard_restriction");
 const extraAudit="\nexample : ∀ "+d.domain+", "+d.result+" := @"+input.module+".seven_ten_eleven_three_guard_restriction\n\n#print axioms "+input.module+".seven_ten_eleven_three_guard_restriction\n";
 const audit=input.parent.audit.raw+extraAudit;
 const names=["eleven_following_guard_restriction","seven_ten_eleven_future_guard_restriction","seven_ten_eleven_three_guard_restriction"];
 const endpoints=names.map(n=>{const x=P.decl(source,"theorem "+n);return{name:input.module+"."+n,arguments:x.names.length,argument_names:x.names,header:x.header,complete_type:"∀ "+x.domain+", "+x.result};});
 const metadata={schema:"p196-eleven-ten-ninth-guard-endpoints-v1",status:input.status,module:input.module,
  full_endpoints:3,arguments:endpoints.map(x=>x.arguments),endpoints,source:pin(source),audit:pin(audit),
  exact_parent_source:input.parent.source.pin,exact_parent_audit:input.parent.audit.pin,
  old_source_inverse:"Remove only the extension immediately before the final namespace end.",
  old_audit_inverse:"Remove only the final literal full5 example and its axiom line.",
  scope:input.scope,native_stages:0};
 const ledger={schema:"p196-eleven-ten-ninth-guard-ledger-v1",
  retained_corner:{F7:11,Q7:10,F8:[7,16],A8:9,E8:10,D8:9,U8:9,R8:18,D_back9:0,U_back9:0},
  derived_room:{minimum_L:10,reason:"L=9 contradicts F0=18 and the actual symmetric F8=7 or16."},
  actual_column_chain:[
   {index:9,A_lower:6,A_upper:9,E_formula:"A9+9",D_formula:"E9-8",D_lower:7},
   {index:9,D:9,U:9,R:18,D_back10:0,U_back10:0,E:17,A:8},
   {index:10,D_lower:7,D:9,U:9,R:18,D_back11:0,U_back11:0},
   {index:8,Q:17},{index:9,Q:18,S:17},
   {index:10,Q:"17+backR11",Q_range:[17,18],S:"Q10",S_back10:1}],
  exact_guard_indices:[6,7,9],guard8_not_used:true,
  reduced_F10_pairs:[[4,9],[5,10],[6,11]],reduced_F11_pairs:[[13,9],[14,10],[15,11]],
  helper_origin:{parent_private:"zero_eight_pair_forces_nines",new_private:"zero_pair_at_forces_nines",
   change:"Replace fixed index8 and successor9 by arbitrary i and i+1, with i<N. The original helper remains unchanged."},
  preserved_source_only_parent:true,no_actual196_occurrence_claim:true,no_old_census_run:true};
 const note=["# Actual ninth-guard obstruction for the eleven/ten corner","",
  "The whole earlier full2 source and audit remain literal. The new full5 theorem retains its five caller inputs, actual iterates, widths, three nongrowth clocks and every remaining ten/eleven branch.",
  "Only the F7=11,Q7=10 corner is removed when the SAME S guards at6,7,9 hold. No guard at8, chosen tail, selected-index assumption or new domain premise is used.",
  "Actual symmetry first supplies L>=10. Two applications of the arbitrary-index zero-pair helper force D9/U9 and D10/U10 to9, hence R9=R10=18. The correlated growing successor then has S9=17 and backS10=1. This contradicts the exact ninth DoubleLowGuard for every later carry inlet.",
  "The generalized helper transparently adapts the already-frozen private index8 proof. The earlier fixed helper and all old public proof bodies remain unchanged.",
  "The saved 32 local column8 windows were read once. Their independent reflected9 bits are restricted here by actual later-column equations; the windows are not theorem premises. No old producer or graph search was rerun.",
  "Status: SOURCE_ONLY_UNCOMPILED. The author report is reproducible DATA, not Lean acceptance.",""].join("\n");
 const out={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},
  endpoints:{raw:JSON.stringify(metadata,null,2)+"\n"},ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(out))if(!x.pin)x.pin=pin(x.raw);
 return out;
}