"use strict";
function build(input){
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")(),P=new Function(input.parser+";return {decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const end="\nend "+input.module+"\n";if(!input.parent.source.raw.endsWith(end))throw Error("parent end");
 const extension="\n/-! The earlier full3 source remains literal. This same-row extension narrows the eleven/fourteen pair using its actual eighth guard. -/\n\n"+
  input.header+" := "+input.proof+"\n\n#print axioms eleven_q_fourteen_eighth_guard_restriction\n";
 const source=input.parent.source.raw.slice(0,-end.length)+extension+end;
 const names=["eleven_following_guard_restriction","seven_ten_eleven_future_guard_restriction","seven_ten_eleven_three_guard_restriction","eleven_q_fourteen_eighth_guard_restriction"];
 const endpoints=names.map(n=>{const d=P.decl(source,"theorem "+n);return{name:input.module+"."+n,arguments:d.names.length,argument_names:d.names,header:d.header,complete_type:"∀ "+d.domain+", "+d.result};});
 const last=endpoints[3],audit=input.parent.audit.raw+"\nexample : "+last.complete_type+" := @"+last.name+"\n\n#print axioms "+last.name+"\n";
 const metadata={schema:"p196-eleven-fourteen-eighth-endpoints-v1",status:input.status,module:input.module,full_endpoints:4,arguments:endpoints.map(x=>x.arguments),endpoints,
 source:pin(source),audit:pin(audit),parent_source:input.parent.source.pin,parent_audit:input.parent.audit.pin,inherited_peer:input.inherited_peer,
 inverse:"Remove only the new declaration/comment/axiom line and final audit example. All old declarations and options remain literal.",native_stages:0};
 const ledger={schema:"p196-eleven-fourteen-eighth-ledger-v1",given:{F7:11,Q7:14},
  derived:{D_back8:1,U_back8:0,R_back8:1,S7:10,S_low8:1,U8_range:[4,9],D8_range:[11,14],E8_range:[3,6]},
  E8_three:{D8:11,U8:4,D_back9:1,U_back9:1,D9_upper:13,U9_upper:8,U9_lower:9,contradiction:"Actual reflected U carry9 requires U9>=9."},
  E8_six:{D8:14,U8:9,U_back9:0,R8:18,Q8:[16,17],S8:[12,13],S_low8:1,contradiction:"The exact eighth DoubleLowGuard fails."},
  remaining:[{F8:[1,10],A8:3,E8:4,D8:12},{F8:[2,11],A8:4,E8:5,D8:13}],
  retained_actual_relations:["U8+19=2*D8+backD9","R8=2*U8+backU9"],
  no_guard9_needed:true,no_older_context_added:true,no_added_domain_premise:true};
 const note=["# Eighth-column refinement for F7=11 and Q7=14","",
  "The whole previous full3 source/audit remains literal. The new full5 endpoint keeps admissible F,room9 and the fixed first8 ending11; Q7=14 and the SAME eighth guard are conclusion-side conditions.",
  "Actual outgoing reflected bits are D/U/R-back8=1/0/1. This forces U8 between4 and9,D8 between11 and14,and E8 between3 and6.",
  "E8=3 is impossible from actual column9 alone: D8=11 forces D/U-back9=1, but the growing E equation bounds D9 by13, giving U9<=8, contrary to its reflected carry1.",
  "E8=6 forces D8=14,U8=9,R8=18,Q8=16 or17,and S8=12 or13 with lowS8=1; the eighth guard excludes both.",
  "The two surviving profiles are F8=1or10/A8=3/E8=4/D8=12,and F8=2or11/A8=4/E8=5/D8=13. Both carry wraps and the exact D/U/R relations remain.",
  "The existing actual full8 adapter8936 already retains every SAME S guard; its Q7=14 branch can supply this endpoint without a new caller premise. Root owns that joint composition.",
  "The separate one-column DATA extension is diagnostic. No old producer, graph search, finite symmetric realization or actual occurrence is used.",
  "Status: SOURCE_ONLY_UNCOMPILED.",""].join("\n");
 const out={source:{raw:source,pin:pin(source)},audit:{raw:audit,pin:pin(audit)},endpoints:{raw:JSON.stringify(metadata,null,2)+"\n"},ledger:{raw:JSON.stringify(ledger,null,2)+"\n"},note:{raw:note}};
 for(const x of Object.values(out))if(!x.pin)x.pin=pin(x.raw);return out;
}